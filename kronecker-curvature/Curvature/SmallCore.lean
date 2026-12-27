module

public import Curvature.Estimator

/-!
If the rearranged moment factors as L C Rᵀ with orthonormal columns in
L and R, only the small matrix C has to be truncated. The proof also applies
to a rank-deficient C and does not assume distinct singular values.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Frobenius
namespace Curvature

variable {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β] {q : ℕ}

theorem thin_projector {L : Matrix ι α ℝ} (hl : Lᵀ * L = 1) :
    Projector (L * Lᵀ) := by
  constructor
  · rw [transpose_mul, transpose_transpose]
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc L Lᵀ L, hl, Matrix.mul_one]

omit [DecidableEq β] in
theorem thin_norm {L : Matrix ι α ℝ} (hl : Lᵀ * L = 1) (C : Matrix α β ℝ) :
    ‖L * C‖ = ‖C‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_trace, norm_sq_trace, transpose_mul, ← Matrix.mul_assoc, trace_mul_cycle,
    ← Matrix.mul_assoc, hl, Matrix.one_mul]

theorem lift_norm {L : Matrix ι α ℝ} {R : Matrix κ β ℝ}
    (hl : Lᵀ * L = 1) (hr : Rᵀ * R = 1) (C : Matrix α β ℝ) :
    ‖L * C * Rᵀ‖ = ‖C‖ := by
  rw [← Matrix.frobenius_norm_transpose, transpose_mul, transpose_transpose, thin_norm hr,
    Matrix.frobenius_norm_transpose, thin_norm hl]

theorem thin_contract {L : Matrix ι α ℝ} (hl : Lᵀ * L = 1) (A : Matrix ι κ ℝ) :
    ‖Lᵀ * A‖ ≤ ‖A‖ := by
  have hp := thin_projector hl
  have he := projection_error hp A
  rw [← projected_energy hp, Matrix.mul_assoc L Lᵀ A, thin_norm hl] at he
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply sub_nonneg.mp
  rw [← he]
  exact sq_nonneg _

theorem compress_contract {L : Matrix ι α ℝ} {R : Matrix κ β ℝ}
    (hl : Lᵀ * L = 1) (hr : Rᵀ * R = 1) (A : Matrix ι κ ℝ) :
    ‖Lᵀ * A * R‖ ≤ ‖A‖ := by
  rw [← Matrix.frobenius_norm_transpose, transpose_mul]
  exact (thin_contract hr _).trans (by
    rw [Matrix.frobenius_norm_transpose]
    exact thin_contract hl A)

theorem compress_lift {L : Matrix ι α ℝ} {R : Matrix κ β ℝ}
    (hl : Lᵀ * L = 1) (hr : Rᵀ * R = 1) (C : Matrix α β ℝ) :
    Lᵀ * (L * C * Rᵀ) * R = C := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hl, Matrix.one_mul, Matrix.mul_assoc,
    hr, Matrix.mul_one]

theorem lift_error {L : Matrix ι α ℝ} {R : Matrix κ β ℝ}
    (hl : Lᵀ * L = 1) (hr : Rᵀ * R = 1) (C D : Matrix α β ℝ) :
    ‖L * C * Rᵀ - L * D * Rᵀ‖ = ‖C - D‖ := by
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, lift_norm hl hr]

theorem small_core_optimal {L : Matrix ι α ℝ} {R : Matrix κ β ℝ}
    (hl : Lᵀ * L = 1) (hr : Rᵀ * R = 1) (C : Matrix α β ℝ) (hq : q < Fintype.card α)
    (B : Matrix ι κ ℝ) (hb : B.rank ≤ q) :
    ‖L * C * Rᵀ - L * truncate C hq * Rᵀ‖ ≤ ‖L * C * Rᵀ - B‖ := by
  rw [lift_error hl hr]
  have ht : (Lᵀ * B * R).rank ≤ q :=
    (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hb)
  apply (truncation_optimal C _ hq ht).trans
  have he := compress_contract hl hr (L * C * Rᵀ - B)
  rwa [Matrix.mul_sub, Matrix.sub_mul, compress_lift hl hr] at he

omit [Fintype ι] [Fintype κ] [DecidableEq α] [DecidableEq β] in
/-- From thin QR factors of X and Y to the small core of X Yᵀ. -/
theorem qr_core {σ : Type} [Fintype σ] {X : Matrix ι σ ℝ} {Y : Matrix κ σ ℝ}
    {L : Matrix ι α ℝ} {R : Matrix κ β ℝ} {F : Matrix α σ ℝ} {J : Matrix β σ ℝ}
    (hx : X = L * F) (hy : Y = R * J) :
    X * Yᵀ = L * (F * Jᵀ) * Rᵀ := by
  rw [hx, hy, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

end Curvature
