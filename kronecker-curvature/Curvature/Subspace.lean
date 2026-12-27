module

public import Curvature.Estimator

/-!
A change of the leading eigenspace is measured by the Frobenius distance
between its orthogonal projectors. A nonzero gap is needed only at the
reference spectrum. There is no separation requirement at the estimate.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Frobenius
namespace Curvature

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]

theorem eigenspace_perturbation {S T P Q : Matrix ι ι ℝ} {a b c d : ℝ}
    (hp : Leading S P a b) (hq : Leading T Q c d) (htr : P.trace = Q.trace)
    (hg : b < a) : ‖P - Q‖ ≤ 2 * ‖S - T‖ / (a - b) := by
  have ht : (T * P).trace ≤ (T * Q).trace := by
    have h₁ := variational_gap hq hp.toProjector
    have h₂ := mul_nonneg (sub_nonneg.mpr hq.order)
      (sub_nonneg.mpr (projector_overlap hq.toProjector hp.toProjector))
    rw [htr, sub_self, mul_zero] at h₁
    linarith only [h₁, h₂]
  have hv : (a - b) * ‖P - Q‖ ^ 2 ≤ 2 * frobInner (S - T) (P - Q) := by
    have h := variational_gap hp hq.toProjector
    rw [projector_distance hp.toProjector hq.toProjector, frobInner_eq_trace, transpose_sub,
      hp.symm, hq.symm, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
    rw [htr] at h ⊢
    linarith only [h, ht]
  have hu := (abs_le.mp (abs_frobInner_le (S - T) (P - Q))).2
  rw [le_div_iff₀ (sub_pos.mpr hg)]
  rcases (norm_nonneg (P - Q)).eq_or_lt with hzero | hpos
  · rw [← hzero, zero_mul]
    positivity
  apply le_of_mul_le_mul_right _ hpos
  linarith only [hv, hu]

theorem gram_difference (X Y : Matrix ι κ ℝ) :
    ‖X * Xᵀ - Y * Yᵀ‖ ≤ (‖X‖ + ‖Y‖) * ‖X - Y‖ := by
  have he : X * Xᵀ - Y * Yᵀ = (X - Y) * Xᵀ + Y * (X - Y)ᵀ := by
    rw [Matrix.sub_mul, transpose_sub, Matrix.mul_sub]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  apply (add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _)).trans
  rw [Matrix.frobenius_norm_transpose, Matrix.frobenius_norm_transpose]
  exact le_of_eq (by ring)

/-- Applied to X and Y this compares the left singular subspaces.
Applied to their transposes it compares the right singular subspaces. -/
theorem singular_subspace_bound {X Y : Matrix ι κ ℝ} {P Q : Matrix ι ι ℝ} {a b c d : ℝ}
    (hp : Leading (X * Xᵀ) P a b) (hq : Leading (Y * Yᵀ) Q c d)
    (htr : P.trace = Q.trace) (hg : b < a) :
    ‖P - Q‖ ≤ 2 * ((‖X‖ + ‖Y‖) * ‖X - Y‖) / (a - b) := by
  apply (eigenspace_perturbation hp hq htr hg).trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (gram_difference X Y)
    (by norm_num)) (sub_nonneg.mpr hg.le)

end Curvature
