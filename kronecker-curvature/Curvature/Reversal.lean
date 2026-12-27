module

public import Curvature.Sharpness

/-!
A different two-atom law. A smaller curvature error can coexist with a worse
singular subspace. Both top singular values in each comparison are separated.
-/

@[expose] public section
noncomputable section
open Matrix Curvature.Witness
open scoped Matrix.Norms.Frobenius MatrixOrder
namespace Curvature.Reversal

def first : Small := diagonal ![1, 0]
def second : Small := diagonal ![0, 1]
def G : Fin 2 → Small := ![(3/2 : ℝ) • first, (1/2 : ℝ) • second]
def A : Fin 2 → Small := ![first, second]
def truth : Op := empirical G A
def sep : Op := separate G A
def est : Op := (fit G A budget2 (1/4) 9).matrix
def W : Small := diagonal ![1, 8/5]

def four (a b c d : ℝ) : I₂ × I₂ → ℝ :=
  fun p => (![![a,b], ![c,d]] : I₂ → I₂ → ℝ) p.1 p.2

theorem samples : (∀ i, (G i).PosSemidef) ∧ (∀ i, (A i).PosSemidef) := by
  have h₁ : first.PosSemidef := p_psd
  have h₂ : second.PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num
  constructor
  · intro i
    fin_cases i
    · exact h₁.smul (by norm_num : (0:ℝ) ≤ 3/2)
    · exact h₂.smul (by norm_num : (0:ℝ) ≤ 1/2)
  · intro i
    fin_cases i
    · exact h₁
    · exact h₂

theorem truth_diag : truth = diagonal (four (3/4) 0 0 (1/4)) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [truth, empirical, terms, Fin.sum_univ_two, G, A, first, second, four,
      Matrix.diagonal_apply, Matrix.kronecker_apply]

theorem sep_diag : sep = diagonal (four (3/8) (3/8) (1/8) (1/8)) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [sep, separate, average, Fin.sum_univ_two, G, A, first, second, four,
      Matrix.diagonal_apply, Matrix.kronecker_apply]

theorem est_diag : est = diagonal (four (7/12) (1/12) (1/12) (1/4)) := by
  have he : truth = terms (fun i => (2 : ℝ)⁻¹ • G i) A := by
    simp [truth, empirical, terms, Matrix.smul_kronecker]
  have hr : (rearrange truth).rank ≤ 2 := by
    rw [he]
    exact rank_rearrange_terms _ _
  have hn : ‖truth‖ ^ 2 = 5/8 := by
    rw [truth_diag, norm_sq_entries]
    norm_num [four, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.diagonal_apply]
  have hs : shift 2 (1/4) 9 truth truth = 1/12 := by
    unfold shift margin weight
    rw [max_eq_left]
    · norm_num
    · norm_num
      nlinarith [hn]
  rw [est, fit_spec]
  change regularize 2 (1/4) 9 truth (raw truth budget2) = _
  rw [exact_if_rank_le truth budget2 hr, regularize, hs, truth_diag]
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [weight, Matrix.one_apply, four, Matrix.diagonal_apply]

theorem closer : ‖truth - est‖ ^ 2 = 1 / 24 ∧ ‖truth - sep‖ ^ 2 = 5 / 16 := by
  rw [truth_diag, est_diag, sep_diag]
  rw [norm_sq_entries, norm_sq_entries]
  norm_num [four, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.diagonal_apply]

def leftGram (B : Op) := weighted B W * (weighted B W)ᵀ

theorem diag_weight (v : I₂ × I₂ → ℝ) (hv : ∀ i, 0 ≤ v i) :
    leftGram (diagonal v) = diagonal (fun i => v (i,i) * (![1, 8/5] i : ℝ) ^ 2) := by
  have hs : CFC.sqrt (diagonal v) = diagonal (fun i => Real.sqrt (v i)) := by
    apply CFC.sqrt_unique
    · rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      exact Real.mul_self_sqrt (hv i)
    · exact Matrix.PosSemidef.nonneg (Matrix.posSemidef_diagonal_iff.mpr
        (fun i => Real.sqrt_nonneg _))
  have he : weighted (diagonal v) W =
      diagonal (fun i => Real.sqrt (v (i,i)) * (![1, 8/5] i : ℝ)) := by
    ext i j
    by_cases hij : i = j <;>
      simp [weighted, hs, Matrix.mulVec_diagonal, flat, W, Matrix.diagonal_apply, hij]
  rw [leftGram, he, diagonal_transpose, diagonal_mul_diagonal]
  congr 1
  funext i
  rw [← sq, mul_pow, Real.sq_sqrt (hv _)]

theorem grams :
    leftGram truth = diagonal ![(3/4 : ℝ), 16/25] ∧
    leftGram sep = diagonal ![(3/8 : ℝ), 8/25] ∧
    leftGram est = diagonal ![(7/12 : ℝ), 16/25] := by
  rw [truth_diag, sep_diag, est_diag]
  have hp (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
      ∀ p, 0 ≤ four a b c d p := by
    rintro ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> simp [four, ha, hb, hc, hd]
  rw [diag_weight _ (hp _ _ _ _ (by norm_num) le_rfl le_rfl (by norm_num)),
    diag_weight _ (hp _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
    diag_weight _ (hp _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num))]
  refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> funext i <;> fin_cases i <;> norm_num [four]

theorem leading_first (a b : ℝ) (hab : b ≤ a) :
    Leading (diagonal ![a,b]) first a b := by
  refine ⟨⟨by rw [first, diagonal_transpose], ?_⟩, hab, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [first, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
  · have he : (diagonal ![a,b] - a • (1 : Small)) * first = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [first, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [he]
    exact Matrix.PosSemidef.zero
  · have he : (b • (1 : Small) - diagonal ![a,b]) * (1 - first) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [first, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [he]
    exact Matrix.PosSemidef.zero

theorem leading_second (a b : ℝ) (hab : a ≤ b) :
    Leading (diagonal ![a,b]) second b a := by
  refine ⟨⟨by rw [second, diagonal_transpose], ?_⟩, hab, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [second, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
  · have he : (diagonal ![a,b] - b • (1 : Small)) * second = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [second, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [he]
    exact Matrix.PosSemidef.zero
  · have he : (a • (1 : Small) - diagonal ![a,b]) * (1 - second) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [second, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [he]
    exact Matrix.PosSemidef.zero

theorem subspace_reversal :
    truth ≠ sep ∧ est.PosDef ∧ ‖truth - est‖ < ‖truth - sep‖ ∧
    Leading (leftGram truth) first (3/4) (16/25) ∧
    Leading (leftGram sep) first (3/8) (8/25) ∧
    Leading (leftGram est) second (16/25) (7/12) ∧
    first.trace = 1 ∧ second.trace = 1 ∧ ‖first - second‖ ^ 2 = 2 := by
  refine ⟨?_, fit_posDef budget2 (by norm_num) (by norm_num) samples.1 samples.2, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro he
    have ht := closer.2
    rw [he, sub_self, norm_zero] at ht
    norm_num at ht
  · rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), closer.1, closer.2]
    norm_num
  · rw [grams.1]
    exact leading_first _ _ (by norm_num)
  · rw [grams.2.1]
    exact leading_first _ _ (by norm_num)
  · rw [grams.2.2]
    exact leading_second _ _ (by norm_num)
  · norm_num [first, trace_diagonal, Fin.sum_univ_two]
  · norm_num [second, trace_diagonal, Fin.sum_univ_two]
  · rw [norm_sq_entries]
    norm_num [first, second, Fin.sum_univ_two, Matrix.diagonal_apply]

end Curvature.Reversal
