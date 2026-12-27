module

public import Curvature.Dominance

/-!
Variational argument for truncated SVD. A projection P selects a leading
eigenspace of a symmetric matrix S if the spectrum on its range is at least
a and the spectrum on the complement is at most b, where b ≤ a. Both
conditions are stated as concrete positive semidefinite matrix inequalities.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Frobenius
namespace Curvature

variable {ι κ : Type} [Fintype ι] [Fintype κ]

structure Projector (P : Matrix ι ι ℝ) : Prop where
  symm : Pᵀ = P
  idem : P * P = P

theorem trace_projection_nonneg {A Q : Matrix ι ι ℝ}
    (ha : A.PosSemidef) (hq : Projector Q) : 0 ≤ (A * Q).trace := by
  have h := (ha.mul_mul_conjTranspose_same Q).trace_nonneg
  rwa [conjTranspose_eq_transpose_of_trivial, hq.symm, trace_mul_cycle,
    hq.idem, trace_mul_comm] at h

theorem norm_sq_trace (A : Matrix ι κ ℝ) : ‖A‖ ^ 2 = (A * Aᵀ).trace := by
  rw [← frobInner_self, frobInner_eq_trace]

theorem norm_sub_sq_trace (A B : Matrix ι κ ℝ) :
    ‖A - B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 - 2 * (A * Bᵀ).trace := by
  simpa only [zero_add, sub_zero, frobInner_eq_trace] using loss_identity A 0 B

theorem projected_energy {P : Matrix ι ι ℝ} (hp : Projector P) (A : Matrix ι κ ℝ) :
    ‖P * A‖ ^ 2 = (A * Aᵀ * P).trace := by
  rw [norm_sq_trace, transpose_mul, hp.symm, ← Matrix.mul_assoc, trace_mul_cycle,
    ← Matrix.mul_assoc, hp.idem, Matrix.mul_assoc P, trace_mul_comm]

theorem projection_error {P : Matrix ι ι ℝ} (hp : Projector P) (A : Matrix ι κ ℝ) :
    ‖A - P * A‖ ^ 2 = ‖A‖ ^ 2 - (A * Aᵀ * P).trace := by
  rw [norm_sub_sq_trace, projected_energy hp, transpose_mul, hp.symm, ← Matrix.mul_assoc]
  ring

theorem comparison_error {Q : Matrix ι ι ℝ} (hq : Projector Q)
    (A B : Matrix ι κ ℝ) (hB : Q * B = B) :
    ‖A - B‖ ^ 2 = ‖A‖ ^ 2 - (A * Aᵀ * Q).trace + ‖Q * A - B‖ ^ 2 := by
  have hb : Bᵀ * Q = Bᵀ := by
    simpa only [transpose_mul, hq.symm] using congrArg Matrix.transpose hB
  have ht : (Q * A * Bᵀ).trace = (A * Bᵀ).trace := by
    rw [trace_mul_cycle, hb, trace_mul_comm]
  rw [norm_sub_sq_trace, norm_sub_sq_trace, projected_energy hq, ht]
  ring

theorem projector_distance {P Q : Matrix ι ι ℝ} (hp : Projector P) (hq : Projector Q) :
    ‖P - Q‖ ^ 2 = P.trace + Q.trace - 2 * (P * Q).trace := by
  rw [norm_sub_sq_trace, norm_sq_trace, norm_sq_trace, hp.symm, hq.symm, hp.idem, hq.idem]

variable [DecidableEq ι]

theorem Projector.complement {P : Matrix ι ι ℝ} (hp : Projector P) :
    Projector (1 - P) := by
  constructor
  · rw [transpose_sub, transpose_one, hp.symm]
  · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hp.idem, sub_self,
      sub_zero]

/-- The two PSD tests are the spectral cutoff conditions. No optimality is assumed. -/
structure Leading (S P : Matrix ι ι ℝ) (a b : ℝ) : Prop extends Projector P where
  order : b ≤ a
  lower : ((S - a • (1 : Matrix ι ι ℝ)) * P).PosSemidef
  upper : ((b • (1 : Matrix ι ι ℝ) - S) * (1 - P)).PosSemidef

theorem variational_gap {S P Q : Matrix ι ι ℝ} {a b : ℝ}
    (hp : Leading S P a b) (hq : Projector Q) :
    (a - b) * (P.trace - (P * Q).trace) + b * (P.trace - Q.trace) ≤
      (S * P).trace - (S * Q).trace := by
  have hl := trace_projection_nonneg hp.lower hq.complement
  have hu := trace_projection_nonneg hp.upper hq
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one,
    trace_sub, trace_smul, smul_eq_mul] at hl hu
  linarith only [hl, hu]

theorem projector_overlap {P Q : Matrix ι ι ℝ} (hp : Projector P) (hq : Projector Q) :
    (P * Q).trace ≤ P.trace := by
  have h : P.PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, hp.symm, hp.idem] using
      Matrix.posSemidef_self_mul_conjTranspose P
  have h' := trace_projection_nonneg h hq.complement
  rwa [Matrix.mul_sub, Matrix.mul_one, trace_sub, sub_nonneg] at h'

theorem leading_max {S P Q : Matrix ι ι ℝ} {a b : ℝ}
    (hp : Leading S P a b) (hq : Projector Q) (hb : 0 ≤ b) (htr : Q.trace ≤ P.trace) :
    (S * Q).trace ≤ (S * P).trace := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hp.order)
    (sub_nonneg.mpr (projector_overlap hp.toProjector hq))
  have h₂ := mul_nonneg hb (sub_nonneg.mpr htr)
  linarith only [h₁, h₂, variational_gap hp hq]

theorem projected_optimal {A B : Matrix ι κ ℝ} {P Q : Matrix ι ι ℝ} {a b : ℝ}
    (hp : Leading (A * Aᵀ) P a b) (hb : 0 ≤ b)
    (hq : Projector Q) (htr : Q.trace ≤ P.trace) (hB : Q * B = B) :
    ‖A - P * A‖ ≤ ‖A - B‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), projection_error hp.toProjector,
    comparison_error hq A B hB]
  linarith only [leading_max hp hq hb htr, sq_nonneg ‖Q * A - B‖]

end Curvature
