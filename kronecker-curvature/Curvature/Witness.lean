module

public import Curvature.Regularization
public import Curvature.Dominance

/-!
Two nonorthogonal projectors make the example stronger. Even after an arbitrary
isotropic shift, the estimate cannot be a single Kronecker product.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped Kronecker Matrix.Norms.Frobenius
namespace Curvature.Witness

abbrev I₂ := Fin 2
abbrev Small := Matrix I₂ I₂ ℝ
abbrev Op := Matrix (I₂ × I₂) (I₂ × I₂) ℝ

def P : Small := diagonal ![1, 0]
def Q : Small := Matrix.of fun _ _ => 1 / 2
def data : Fin 2 → Small := ![P, Q]
def M : Op := empirical data data
def S : Op := separate data data
def plus : Small := (1 / 2 : ℝ) • (P + Q)
def minus : Small := (1 / 2 : ℝ) • (P - Q)
def D : Op := Matrix.kronecker minus minus
def factors : Fin 2 → Small := ![plus, minus]
def E : Op := estimate data data factors factors (1 / 4) 9

theorem p_psd : P.PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i <;> norm_num

theorem q_psd : Q.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp [Q]
  · intro x
    simp [Matrix.mulVec, dotProduct, Q, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0 + x 1)]

theorem samples_psd (i : Fin 2) : (data i).PosSemidef := by
  fin_cases i
  · exact p_psd
  · exact q_psd

theorem m_psd : M.PosSemidef := empirical_psd samples_psd samples_psd

theorem mean_eq : average data = plus := by
  norm_num [average, data, plus, Fin.sum_univ_two]

theorem sep_eq : S = Matrix.kronecker plus plus := by
  rw [S, separate, mean_eq]

theorem paired_eq : M = (1 / 2 : ℝ) •
    (Matrix.kronecker P P + Matrix.kronecker Q Q) := by
  norm_num [M, empirical, terms, data, Fin.sum_univ_two]

theorem decompose : M = S + D := by
  rw [paired_eq, sep_eq]
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [D, plus, minus, Matrix.kronecker, Matrix.kronecker_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem two_terms : terms factors factors = M := by
  rw [decompose, sep_eq]
  simp [terms, factors, D, Fin.sum_univ_two]

theorem centered_nonzero : centered data data = D ∧ D ≠ 0 := by
  constructor
  · rw [centered_eq (by decide : 0 < 2)]
    change M - S = D
    rw [decompose, add_sub_cancel_left]
  · intro h
    have he := congrArg (fun Z : Op => Z (0,0) (0,0)) h
    norm_num [D, minus, P, Q, Matrix.kronecker_apply, Matrix.diagonal_apply] at he

/-- Norms squared of the mutually orthogonal factors are the singular values. -/
theorem orthogonal_factors :
    frobInner plus minus = 0 ∧ ‖plus‖ ^ 2 = 3 / 4 ∧ ‖minus‖ ^ 2 = 1 / 4 := by
  norm_num [norm_sq_entries, frobInner_eq_sum, plus, minus, P, Q, Fin.sum_univ_two,
    Matrix.diagonal_apply]

theorem m_norm_sq : ‖M‖ ^ 2 = 5 / 8 := by
  rw [norm_sq_entries, paired_eq]
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kronecker_apply,
    P, Q, Matrix.diagonal_apply]

theorem shift_exact : shift 2 (1 / 4) 9 M M = 1 / 12 := by
  have hm : ‖M‖ ≤ 1 := by nlinarith [m_norm_sq]
  unfold shift margin weight
  rw [max_eq_left]
  · norm_num
  · norm_num
    linarith

theorem estimate_exact : E = (2 / 3 : ℝ) • M + (1 / 12 : ℝ) • (1 : Op) := by
  change regularize 2 (1 / 4) 9 M (terms factors factors) = _
  rw [two_terms, regularize, shift_exact]
  norm_num [weight]

theorem estimate_pos : E.PosDef := by
  change (regularize 2 (1 / 4) 9 M (terms factors factors)).PosDef
  rw [two_terms]
  exact regularize_posDef 2 (by norm_num) (by norm_num) m_psd m_psd.isHermitian

def nullVec : I₂ × I₂ → ℝ := fun p =>
  if p = (0,1) then 1 else if p = (1,0) then -1 else 0

theorem nullVec_nonzero : nullVec ≠ 0 := by
  intro h
  have he := congrFun h (0,1)
  norm_num [nullVec] at he

theorem nullVec_kernel : M *ᵥ nullVec = 0 := by
  rw [paired_eq]
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, nullVec,
      Matrix.kronecker_apply, P, Q, Matrix.diagonal_apply]

theorem empirical_not_pos : ¬ M.PosDef := by
  intro h
  exact nullVec_nonzero (h.mulVec_injective (by rw [nullVec_kernel, Matrix.mulVec_zero]))

theorem empirical_singular : M.det = 0 := by
  by_contra h
  exact empirical_not_pos (m_psd.posDef_iff_det_ne_zero.mpr h)

/-- A two-by-two minor after taking two linear combinations of the rows and
columns of the rearrangement. Both combinations annihilate the identity. -/
def minor (H : Op) : ℝ :=
  (H (0,0) (0,0) - H (0,1) (0,1) - H (1,0) (1,0) + H (1,1) (1,1)) * H (0,0) (1,1)
  - (H (0,0) (0,1) - H (1,0) (1,1)) * (H (0,0) (1,0) - H (0,1) (1,1))

theorem minor_one_term (U V : Small) (a : ℝ) :
    minor (Matrix.kronecker U V + a • (1 : Op)) = 0 := by
  norm_num [minor, Matrix.kronecker_apply, Matrix.one_apply]
  ring

theorem needs_two_terms : ∀ (U V : Small) (a : ℝ),
    E ≠ Matrix.kronecker U V + a • (1 : Op) := by
  have he : minor E = 1 / 36 := by
    rw [estimate_exact, paired_eq]
    norm_num [minor, Matrix.kronecker_apply, Matrix.one_apply, P, Q, Matrix.diagonal_apply]
  intro U V a h
  rw [h, minor_one_term] at he
  norm_num at he

theorem exact_errors : ‖M - E‖ ^ 2 = 1 / 24 ∧ ‖M - S‖ ^ 2 = 1 / 16 := by
  rw [estimate_exact, sep_eq, paired_eq]
  norm_num [norm_sq_entries, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kronecker_apply,
    Matrix.one_apply, plus, P, Q, Matrix.diagonal_apply]

theorem strict_witness : ‖M - E‖ < ‖M - S‖ := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), exact_errors.1, exact_errors.2]
  norm_num

end Curvature.Witness
