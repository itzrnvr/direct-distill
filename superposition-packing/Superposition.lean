import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-!
# Superposition packing with exact iterative interference cancellation

The decoder is `peel Φ y T`: correlate the residual with every column, keep the strongest responses, refit
by least squares on what has been found, cancel, repeat. It reads only `Φ` (or `S`) and `y`.

* Part A : `welch_bound`, `orthogonal_ceiling`; `oneStep_iff`, `oneStep_drowned`; `Coherent.peel_exact`,
           `Coherent.round`, `peel_ordered`; `iht_never_exact`, `silu_leaks`.
* Part B : `rademacher_unbiased`, `rademacher_variance`, `snr_exact`; `operator_escape`, `column_escape`;
           `capacity_welch`, `capacity_necessary`, `explicit_packing`, `exponential_packing`, `hundredfold_*`.
* Part C : `witness_mercedes`, `witness_icosahedron`, `witness_drowned_tail`, `witness_operator`.
* Corrections to the problem statement : `stated_dominance_insufficient`, `largest_first_false`,
           `drowning_not_universal`, `snr_pointwise_false`, `uniform_condition_sharp`.

* Limits : noise and finite precision `Impl.stable`, `Impl.grid_exact`, `noise_lower_bound`;
           dense operators `dense_no_decoder`, `dense_average_limit`, `scaled_readout_optimal`, `dense_remainder`;
           capacity `bent_packing`, `hundredfold_exact`, `capacity_any_decoder`, `noise_confusion`.

The combined statements are `superposition_main` (Parts A-C) and `superposition_limits` (limits).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
open Finset Matrix

namespace Superposition


/-! ## 1. Frames, Gram entries, coherence -/
section Frames
variable {δ ι : Type*} [Fintype δ] [Fintype ι]

/-- Gram entry `⟨φ_i, φ_j⟩` of the columns of `Φ`. -/
def gram (Φ : Matrix δ ι ℝ) (i j : ι) : ℝ := ∑ a, Φ a i * Φ a j

/-- Every column of `Φ` is a unit vector. -/
def UnitCols (Φ : Matrix δ ι ℝ) : Prop := ∀ i, ∑ a, Φ a i ^ 2 = 1

/-- Mutual coherence `max_{i ≠ j} |⟨φ_i, φ_j⟩|`, a finite supremum over pairs of distinct columns. -/
noncomputable def coherence (Φ : Matrix δ ι ℝ) : ℝ :=
  ⨆ p : {p : ι × ι // p.1 ≠ p.2}, |gram Φ p.1.1 p.1.2|

lemma gram_comm (Φ : Matrix δ ι ℝ) (i j : ι) : gram Φ i j = gram Φ j i :=
  sum_congr rfl fun _ _ => mul_comm _ _

lemma gram_self {Φ : Matrix δ ι ℝ} (h : UnitCols Φ) (i : ι) : gram Φ i i = 1 := by
  rw [← h i]; exact sum_congr rfl fun _ _ => (sq _).symm

lemma coherence_nonneg (Φ : Matrix δ ι ℝ) : 0 ≤ coherence Φ :=
  Real.iSup_nonneg fun _ => abs_nonneg _

lemma abs_gram_le (Φ : Matrix δ ι ℝ) {i j : ι} (h : i ≠ j) : |gram Φ i j| ≤ coherence Φ :=
  le_ciSup (f := fun p : {p : ι × ι // p.1 ≠ p.2} => |gram Φ p.1.1 p.1.2|)
    (Set.finite_range _).bddAbove ⟨(i, j), h⟩

lemma coherence_le {Φ : Matrix δ ι ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i j, i ≠ j → |gram Φ i j| ≤ b) : coherence Φ ≤ b :=
  Real.iSup_le (fun p => h _ _ p.2) hb

/-- `coherence` is a genuine maximum: some pair of distinct columns attains it. -/
lemma coherence_attained [Nontrivial ι] (Φ : Matrix δ ι ℝ) :
    ∃ i j, i ≠ j ∧ |gram Φ i j| = coherence Φ := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne ι
  have : Nonempty {p : ι × ι // p.1 ≠ p.2} := ⟨⟨(a, b), hab⟩⟩
  obtain ⟨p, hp⟩ := exists_eq_ciSup_of_finite
    (f := fun p : {p : ι × ι // p.1 ≠ p.2} => |gram Φ p.1.1 p.1.2|)
  exact ⟨p.1.1, p.1.2, p.2, hp⟩

lemma proxy_eq (Φ : Matrix δ ι ℝ) (w : ι → ℝ) (i : ι) :
    (Φᵀ *ᵥ (Φ *ᵥ w)) i = ∑ j, gram Φ i j * w j := by
  simp only [mulVec, dotProduct, transpose_apply, gram, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable [DecidableEq ι]

/-- `Φᵀ Φ w` differs from `w` at `i` by at most `μ` times the ℓ¹ mass of the other entries. -/
lemma proxy_bound {Φ : Matrix δ ι ℝ} (h : UnitCols Φ) (w : ι → ℝ) (i : ι) :
    |(Φᵀ *ᵥ (Φ *ᵥ w)) i - w i| ≤ coherence Φ * ((∑ j, |w j|) - |w i|) := by
  rw [proxy_eq, ← add_sum_erase _ _ (mem_univ i), gram_self h, one_mul, add_sub_cancel_left,
    ← add_sum_erase _ (fun j => |w j|) (mem_univ i), add_sub_cancel_left, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_gram_le Φ (ne_of_mem_erase hj).symm) (abs_nonneg _)

/-! ## 2. Welch bound -/

/-- **Welch bound**, squared and cleared of denominators:
`N² ≤ d (N + N (N-1) μ²)`. -/
theorem welch_mul {Φ : Matrix δ ι ℝ} (h : UnitCols Φ) :
    (Fintype.card ι : ℝ) ^ 2 ≤ Fintype.card δ *
      (Fintype.card ι + Fintype.card ι * (Fintype.card ι - 1) * coherence Φ ^ 2) := by
  set F : δ → δ → ℝ := fun a b => ∑ i, Φ a i * Φ b i with hF
  -- trace of `Φ Φᵀ`
  have htr : ∑ a, F a a = Fintype.card ι := by
    simp only [hF]
    rw [sum_comm]
    simp [← sq, h _]
  -- `‖ΦΦᵀ‖_F² = ‖ΦᵀΦ‖_F²`
  have hsw : ∑ i, ∑ j, gram Φ i j ^ 2 = ∑ a, ∑ b, F a b ^ 2 := by
    have e1 : ∀ i j, gram Φ i j ^ 2 = ∑ a, ∑ b, (Φ a i * Φ b i) * (Φ a j * Φ b j) := by
      intro i j
      rw [sq, gram, sum_mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have e2 : ∀ a b, F a b ^ 2 = ∑ i, ∑ j, (Φ a i * Φ b i) * (Φ a j * Φ b j) := by
      intro a b; rw [sq, hF, sum_mul_sum]
    simp only [e1, e2]
    calc ∑ i, ∑ j, ∑ a, ∑ b, (Φ a i * Φ b i) * (Φ a j * Φ b j)
        = ∑ i, ∑ a, ∑ j, ∑ b, (Φ a i * Φ b i) * (Φ a j * Φ b j) :=
          sum_congr rfl fun _ _ => sum_comm
      _ = ∑ a, ∑ i, ∑ j, ∑ b, (Φ a i * Φ b i) * (Φ a j * Φ b j) := sum_comm
      _ = ∑ a, ∑ i, ∑ b, ∑ j, (Φ a i * Φ b i) * (Φ a j * Φ b j) :=
          sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
      _ = _ := sum_congr rfl fun _ _ => sum_comm
  -- Cauchy–Schwarz on the diagonal
  have hcs : (∑ a, F a a) ^ 2 ≤ Fintype.card δ * ∑ a, F a a ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq univ (fun _ : δ => (1 : ℝ)) (fun a => F a a)
    simpa using this
  have hdiag : ∑ a, F a a ^ 2 ≤ ∑ a, ∑ b, F a b ^ 2 :=
    sum_le_sum fun a _ => single_le_sum (f := fun b => F a b ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)
  -- off-diagonal Gram entries are at most `μ`
  have hup : ∑ i, ∑ j, gram Φ i j ^ 2 ≤
      Fintype.card ι + Fintype.card ι * (Fintype.card ι - 1) * coherence Φ ^ 2 := by
    have : ∀ i, ∑ j, gram Φ i j ^ 2 ≤ 1 + (Fintype.card ι - 1) * coherence Φ ^ 2 := by
      intro i
      rw [← add_sum_erase _ _ (mem_univ i), gram_self h, one_pow]
      gcongr
      calc ∑ j ∈ univ.erase i, gram Φ i j ^ 2 ≤ ∑ _j ∈ univ.erase i, coherence Φ ^ 2 :=
            sum_le_sum fun j hj => by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (abs_gram_le Φ (ne_of_mem_erase hj).symm) 2
        _ = _ := by
            rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul,
              Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one]
    calc _ ≤ ∑ _i : ι, (1 + (Fintype.card ι - 1) * coherence Φ ^ 2) := sum_le_sum fun i _ => this i
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
  rw [← htr]
  calc _ ≤ _ := hcs
    _ ≤ Fintype.card δ * ∑ a, ∑ b, F a b ^ 2 := by gcongr
    _ ≤ _ := by rw [← hsw, htr]; gcongr

/-- A frame with `N > d` unit vectors has `d ≥ 1` and `N ≥ 2`. -/
lemma card_facts {Φ : Matrix δ ι ℝ} (h : UnitCols Φ) (hN : Fintype.card δ < Fintype.card ι) :
    0 < Fintype.card δ ∧ 1 < Fintype.card ι := by
  have hd : 0 < Fintype.card δ := by
    obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    by_contra h0
    have := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0)
    simpa using h i
  exact ⟨hd, by omega⟩

/-- Welch bound in squared form. -/
theorem welch_sq {Φ : Matrix δ ι ℝ} (h : UnitCols Φ) (hN : Fintype.card δ < Fintype.card ι) :
    ((Fintype.card ι : ℝ) - Fintype.card δ) / (Fintype.card δ * (Fintype.card ι - 1))
      ≤ coherence Φ ^ 2 := by
  obtain ⟨hd, h1⟩ := card_facts h hN
  have hd' : (0 : ℝ) < Fintype.card δ := by exact_mod_cast hd
  have h1' : (1 : ℝ) < Fintype.card ι := by exact_mod_cast h1
  have hw := welch_mul h
  rw [div_le_iff₀ (mul_pos hd' (by linarith))]
  have : (Fintype.card ι : ℝ) * (Fintype.card ι - Fintype.card δ) ≤
      Fintype.card ι * (coherence Φ ^ 2 * (Fintype.card δ * (Fintype.card ι - 1))) := by
    nlinarith
  exact le_of_mul_le_mul_left this (by linarith)

/-- **Welch bound.** `μ(Φ) ≥ √((N-d)/(d(N-1)))` for `N > d` unit vectors in `ℝ^d`. -/
theorem welch_bound {Φ : Matrix δ ι ℝ} (h : UnitCols Φ) (hN : Fintype.card δ < Fintype.card ι) :
    √(((Fintype.card ι : ℝ) - Fintype.card δ) / (Fintype.card δ * (Fintype.card ι - 1)))
      ≤ coherence Φ :=
  Real.sqrt_le_iff.mpr ⟨coherence_nonneg Φ, welch_sq h hN⟩

/-- **Orthogonal ceiling.** Unit vectors with zero coherence number at most `d`. -/
theorem orthogonal_ceiling {Φ : Matrix δ ι ℝ} (h : UnitCols Φ) (h0 : coherence Φ = 0) :
    Fintype.card ι ≤ Fintype.card δ := by
  by_contra hN
  push Not at hN
  obtain ⟨hd, h1⟩ := card_facts h hN
  have := welch_sq h hN
  have hd' : (0 : ℝ) < Fintype.card δ := by exact_mod_cast hd
  have h1' : (1 : ℝ) < Fintype.card ι := by exact_mod_cast h1
  have hN' : (Fintype.card δ : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have : (0 : ℝ) < ((Fintype.card ι : ℝ) - Fintype.card δ) / (Fintype.card δ * (Fintype.card ι - 1)) :=
    div_pos (by linarith) (mul_pos hd' (by linarith))
  rw [h0] at *
  linarith

end Frames

/-! ## 3. The decoder: threshold, refit, cancel. It sees only `Φ` and `y`. -/
section Decoder
variable {δ ι : Type*} [Fintype δ] [Fintype ι] [DecidableEq ι]

/-- Hard threshold with dead zone `[-τ, τ]`. -/
noncomputable def hard (τ t : ℝ) : ℝ := if τ < |t| then t else 0

/-- Columns of `Φ` indexed by `S`. -/
def sub (Φ : Matrix δ ι ℝ) (S : Finset ι) : Matrix δ S ℝ := Φ.submatrix id Subtype.val

/-- Coefficients on `S` fitted to `y` through the normal equations `(Φ_SᵀΦ_S)⁻¹Φ_Sᵀ y`, zero off `S`. -/
noncomputable def refit (Φ : Matrix δ ι ℝ) (S : Finset ι) (y : δ → ℝ) : ι → ℝ := fun i =>
  if h : i ∈ S then (((sub Φ S)ᵀ * sub Φ S)⁻¹ *ᵥ ((sub Φ S)ᵀ *ᵥ y)) ⟨i, h⟩ else 0

/-- What is left of `y` after cancelling the fitted contribution of `S`. -/
noncomputable def residual (Φ : Matrix δ ι ℝ) (S : Finset ι) (y : δ → ℝ) : δ → ℝ :=
  y - Φ *ᵥ refit Φ S y

open Classical in
/-- Coordinates with the strongest nonzero response, i.e. those surviving the data-driven threshold
`max_j |v_j|`. -/
noncomputable def strongest (v : ι → ℝ) : Finset ι := {i | v i ≠ 0 ∧ ∀ j, |v j| ≤ |v i|}

/-- Support found after `t` rounds of "correlate the residual, threshold, refit, cancel". -/
noncomputable def peelSupport (Φ : Matrix δ ι ℝ) (y : δ → ℝ) : ℕ → Finset ι
  | 0 => ∅
  | t + 1 => peelSupport Φ y t ∪ strongest (Φᵀ *ᵥ residual Φ (peelSupport Φ y t) y)

/-- Iterative interference cancellation, `T` rounds. -/
noncomputable def peel (Φ : Matrix δ ι ℝ) (y : δ → ℝ) (T : ℕ) : ι → ℝ :=
  refit Φ (peelSupport Φ y T) y

lemma mem_strongest {v : ι → ℝ} {i : ι} : i ∈ strongest v ↔ v i ≠ 0 ∧ ∀ j, |v j| ≤ |v i| := by
  simp [strongest]

lemma strongest_nonempty {v : ι → ℝ} (h : v ≠ 0) : (strongest v).Nonempty := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp h
  have : Nonempty ι := ⟨k⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun j => |v j|
  refine ⟨i, mem_strongest.mpr ⟨fun h0 => hk ?_, hi⟩⟩
  have := hi k
  rw [h0, abs_zero] at this
  exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))

lemma refit_off {Φ : Matrix δ ι ℝ} {S : Finset ι} {y : δ → ℝ} {i : ι} (h : i ∉ S) :
    refit Φ S y i = 0 := by simp [refit, h]

lemma mulVec_eq_sub {Φ : Matrix δ ι ℝ} {S : Finset ι} {w : ι → ℝ} (h : ∀ i ∉ S, w i = 0) :
    Φ *ᵥ w = sub Φ S *ᵥ fun i : S => w i := by
  funext a
  simp only [mulVec, dotProduct, sub, submatrix_apply, id]
  rw [sum_coe_sort S (fun i => Φ a i * w i)]
  exact (sum_subset (subset_univ S) fun i _ hi => by rw [h i hi, mul_zero]).symm

/-- The Gram matrix of `S` is invertible as soon as `(|S| - 1) μ < 1`. -/
lemma gram_isUnit {Φ : Matrix δ ι ℝ} (h : UnitCols Φ) {S : Finset ι}
    (hS : ((S.card : ℝ) - 1) * coherence Φ < 1) : IsUnit ((sub Φ S)ᵀ * sub Φ S).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.mpr h0
  -- extend `v` by zero
  set w : ι → ℝ := fun i => if hi : i ∈ S then v ⟨i, hi⟩ else 0 with hw
  have hwS : ∀ i ∉ S, w i = 0 := fun i hi => by simp [hw, hi]
  have hwv : (fun i : S => w i) = v := by funext i; simp [hw]
  have hp : ∀ i ∈ S, (Φᵀ *ᵥ (Φ *ᵥ w)) i = 0 := by
    intro i hi
    have := congrFun hv0 ⟨i, hi⟩
    rw [← mulVec_mulVec, ← hwv, ← mulVec_eq_sub hwS] at this
    simpa [mulVec, dotProduct, sub] using this
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  have : Nonempty ι := ⟨k.1⟩
  obtain ⟨m, hm⟩ := Finite.exists_max fun j => |w j|
  have hkw : 0 < |w k| := by
    rw [abs_pos]; simpa [hw] using hk
  have hmpos : 0 < |w m| := lt_of_lt_of_le hkw (hm k)
  have hmS : m ∈ S := by
    by_contra hmS; rw [hwS m hmS, abs_zero] at hmpos; exact lt_irrefl _ hmpos
  have hb := proxy_bound h w m
  rw [hp m hmS, zero_sub, abs_neg] at hb
  have hsum : ∑ j, |w j| ≤ S.card * |w m| := by
    rw [← sum_subset (subset_univ S) fun i _ hi => by rw [hwS i hi, abs_zero]]
    simpa using sum_le_card_nsmul S (fun j => |w j|) _ fun j _ => hm j
  have : |w m| ≤ ((S.card : ℝ) - 1) * coherence Φ * |w m| := by
    calc |w m| ≤ _ := hb
      _ ≤ coherence Φ * (S.card * |w m| - |w m|) := by
          gcongr; exact coherence_nonneg Φ
      _ = _ := by ring
  nlinarith

/-- Refitting is exact when the true coefficients live on `S`. -/
lemma refit_exact {Φ : Matrix δ ι ℝ} {S : Finset ι} (hu : IsUnit ((sub Φ S)ᵀ * sub Φ S).det)
    {z : ι → ℝ} (hz : ∀ i ∉ S, z i = 0) : refit Φ S (Φ *ᵥ z) = z := by
  funext i
  by_cases hi : i ∈ S
  · simp only [refit, hi, dite_true]
    rw [mulVec_eq_sub hz, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hu, one_mulVec]
  · rw [refit_off hi, hz i hi]

/-- After refitting on `S` the residual is orthogonal to every column in `S`. -/
lemma residual_orth {Φ : Matrix δ ι ℝ} {S : Finset ι} (hu : IsUnit ((sub Φ S)ᵀ * sub Φ S).det)
    (y : δ → ℝ) {i : ι} (hi : i ∈ S) : (Φᵀ *ᵥ residual Φ S y) i = 0 := by
  have hr : Φ *ᵥ refit Φ S y =
      sub Φ S *ᵥ (((sub Φ S)ᵀ * sub Φ S)⁻¹ *ᵥ ((sub Φ S)ᵀ *ᵥ y)) := by
    rw [mulVec_eq_sub (S := S) fun i hi => refit_off hi]
    congr 1; funext j; simp [refit]
  have h0 : (sub Φ S)ᵀ *ᵥ residual Φ S y = 0 := by
    rw [residual, hr, mulVec_sub, mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec,
      sub_self]
  have := congrFun h0 ⟨i, hi⟩
  simpa [mulVec, dotProduct, sub] using this

lemma residual_eq (Φ : Matrix δ ι ℝ) (S : Finset ι) (z : ι → ℝ) :
    residual Φ S (Φ *ᵥ z) = Φ *ᵥ (z - refit Φ S (Φ *ᵥ z)) := by
  rw [residual, mulVec_sub]

end Decoder


/-! ## 4. Exact recovery in at most `s` rounds -/
section Recovery
variable {δ ι : Type*} [Fintype δ] [Fintype ι] [DecidableEq ι]

/-- Indices of the nonzero entries. Used in statements only; the decoder never sees it. -/
noncomputable def supp (z : ι → ℝ) : Finset ι := {i | z i ≠ 0}

lemma mem_supp {z : ι → ℝ} {i : ι} : i ∈ supp z ↔ z i ≠ 0 := by simp [supp]
lemma not_mem_supp {z : ι → ℝ} {i : ι} : i ∉ supp z ↔ z i = 0 := by simp [supp]

/-- ℓ¹ mass of a vector supported on `P`, against its largest entry. -/
lemma l1_le {P : Finset ι} {w : ι → ℝ} (hw : ∀ i ∉ P, w i = 0) {M : ℝ} (hM : ∀ i, |w i| ≤ M) :
    ∑ j, |w j| ≤ P.card * M := by
  rw [← sum_subset (subset_univ P) fun i _ hi => by rw [hw i hi, abs_zero]]
  simpa using sum_le_card_nsmul P (fun j => |w j|) _ fun j _ => hM j

/-- Standing hypotheses of the uniform theorem: unit columns, at most `s` active entries,
`(2s-1) μ < 1`. -/
structure Coherent (Φ : Matrix δ ι ℝ) (s : ℕ) : Prop where
  unit : UnitCols Φ
  coh : (2 * (s : ℝ) - 1) * coherence Φ < 1

variable {Φ : Matrix δ ι ℝ} {s : ℕ} {z : ι → ℝ}

lemma Coherent.gram_unit (h : Coherent Φ s) {S : Finset ι} (hS : S.card ≤ s) :
    IsUnit ((sub Φ S)ᵀ * sub Φ S).det := by
  apply gram_isUnit h.unit
  have h1 : (S.card : ℝ) ≤ s := by exact_mod_cast hS
  have h2 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have := h.coh
  nlinarith [coherence_nonneg Φ]

/-- Error left after refitting on a subset of the support: supported on the support. -/
lemma err_off {S : Finset ι} (hS : S ⊆ supp z) {y : δ → ℝ} {i : ι} (hi : i ∉ supp z) :
    (z - refit Φ S y) i = 0 := by
  rw [Pi.sub_apply, not_mem_supp.mp hi, refit_off fun h => hi (hS h), sub_zero]

/-- The heart of the argument. Let `w` be supported on at most `s` entries and `v = Φᵀ Φ w`.
If `v` vanishes then `w` vanishes; every strongest coordinate of `v` is an active coordinate of `w`,
and `|w i| ≥ (1 - 2(s-1)μ) max |w|` there. -/
lemma Coherent.strongest_facts (h : Coherent Φ s) {P : Finset ι} (hP : P.card ≤ s)
    {w : ι → ℝ} (hw : ∀ i ∉ P, w i = 0) :
    (Φᵀ *ᵥ (Φ *ᵥ w) = 0 → w = 0) ∧
    ∀ i ∈ strongest (Φᵀ *ᵥ (Φ *ᵥ w)), i ∈ P ∧
      ∀ k, (1 - 2 * ((s : ℝ) - 1) * coherence Φ) * |w k| ≤ |w i| := by
  set v := Φᵀ *ᵥ (Φ *ᵥ w) with hv
  have hμ := coherence_nonneg Φ
  have hs : (P.card : ℝ) ≤ s := by exact_mod_cast hP
  by_cases hι : Nonempty ι
  swap
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    exact ⟨fun _ => Subsingleton.elim _ _, fun i => (this.false i).elim⟩
  obtain ⟨m, hm⟩ := Finite.exists_max fun j => |w j|
  have hl1 : ∑ j, |w j| ≤ s * |w m| :=
    (l1_le hw hm).trans (by gcongr)
  -- response at the largest coordinate
  have hvm : |w m| - coherence Φ * ((s - 1) * |w m|) ≤ |v m| := by
    have h1 := proxy_bound h.unit w m
    have h2 : coherence Φ * ((∑ j, |w j|) - |w m|) ≤ coherence Φ * ((s - 1) * |w m|) := by
      apply mul_le_mul_of_nonneg_left _ hμ; linarith
    have h3 := abs_sub_abs_le_abs_sub (w m) (v m)
    rw [abs_sub_comm] at h3
    linarith
  have hcoh := h.coh
  have hwm := abs_nonneg (w m)
  have hzero : w m = 0 → w = 0 := fun h0 => funext fun j => by
    have := hm j; rw [h0, abs_zero] at this
    exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
  have hsμ : 0 ≤ (s : ℝ) * coherence Φ := mul_nonneg (Nat.cast_nonneg s) hμ
  constructor
  · intro h0
    apply hzero
    rw [h0, Pi.zero_apply, abs_zero] at hvm
    by_contra hne
    have : 0 < |w m| := abs_pos.mpr hne
    nlinarith
  · intro i hi
    obtain ⟨hi0, hi1⟩ := mem_strongest.mp hi
    have hwne : 0 < |w m| := by
      rw [abs_pos]; intro h0
      apply hi0; rw [hv, hzero h0]; simp
    have h1 := proxy_bound h.unit w i
    have h4 := (hvm.trans (hi1 m))
    have hiP : i ∈ P := by
      by_contra hiP
      rw [← hv, hw i hiP, sub_zero, abs_zero, sub_zero] at h1
      have h5 := mul_le_mul_of_nonneg_left hl1 hμ
      nlinarith
    refine ⟨hiP, fun k => ?_⟩
    have h3 := abs_sub_abs_le_abs_sub (v i) (w i)
    have hs1 : (1 : ℝ) ≤ s := by
      have : 0 < P.card := card_pos.mpr ⟨i, hiP⟩
      exact_mod_cast (by omega : 1 ≤ s)
    have h5 : (∑ j, |w j|) - |w i| ≤ (s - 1) * |w m| := by
      rw [← sum_subset (subset_univ P) fun i _ hi => by rw [hw i hi, abs_zero],
        ← add_sum_erase _ _ hiP, add_sub_cancel_left]
      calc _ ≤ ∑ _j ∈ P.erase i, |w m| := sum_le_sum fun j _ => hm j
        _ = ((P.card : ℝ) - 1) * |w m| := by
            rw [sum_const, card_erase_of_mem hiP, nsmul_eq_mul,
              Nat.cast_sub (card_pos.mpr ⟨i, hiP⟩), Nat.cast_one]
        _ ≤ _ := by gcongr
    have h6 := mul_le_mul_of_nonneg_left h5 hμ
    have h7 : (1 - 2 * ((s : ℝ) - 1) * coherence Φ) * |w m| ≤ |w i| := by
      rw [← hv] at h1; nlinarith
    have h9 : 0 ≤ 1 - 2 * ((s : ℝ) - 1) * coherence Φ := by nlinarith [coherence_nonneg Φ]
    exact (mul_le_mul_of_nonneg_left (hm k) h9).trans h7

/-- **One round.** From a correct partial support `S ⊆ supp z`, every newly selected coordinate is
active, was not selected before, and carries at least the fraction `1 - 2(s-1)μ` of the largest
entry still to be found. -/
theorem Coherent.round (h : Coherent Φ s) (hz : (supp z).card ≤ s) {S : Finset ι}
    (hS : S ⊆ supp z) {i : ι} (hi : i ∈ strongest (Φᵀ *ᵥ residual Φ S (Φ *ᵥ z))) :
    i ∈ supp z ∧ i ∉ S ∧
      ∀ k ∉ S, (1 - 2 * ((s : ℝ) - 1) * coherence Φ) * |z k| ≤ |z i| := by
  have hu := h.gram_unit ((card_le_card hS).trans hz)
  have hiS : i ∉ S := fun hiS => (mem_strongest.mp hi).1 (residual_orth hu _ hiS)
  rw [residual_eq] at hi
  obtain ⟨h1, h2⟩ := (h.strongest_facts hz fun i hi => err_off hS hi).2 i hi
  refine ⟨h1, hiS, fun k hk => ?_⟩
  have := h2 k
  rwa [Pi.sub_apply, Pi.sub_apply, refit_off hk, refit_off hiS, sub_zero, sub_zero] at this

/-- Invariant: the support found so far is correct, and it grows by at least one entry per round until
the residual is exhausted. -/
lemma Coherent.invariant (h : Coherent Φ s) (hz : (supp z).card ≤ s) (t : ℕ) :
    peelSupport Φ (Φ *ᵥ z) t ⊆ supp z ∧
      (t ≤ (peelSupport Φ (Φ *ᵥ z) t).card ∨ peel Φ (Φ *ᵥ z) t = z) := by
  induction t with
  | zero => exact ⟨by simp [peelSupport], Or.inl (Nat.zero_le _)⟩
  | succ t ih =>
    obtain ⟨hS, hprog⟩ := ih
    set S := peelSupport Φ (Φ *ᵥ z) t with hSdef
    have hnew : peelSupport Φ (Φ *ᵥ z) (t + 1) =
        S ∪ strongest (Φᵀ *ᵥ residual Φ S (Φ *ᵥ z)) := rfl
    have hsub : peelSupport Φ (Φ *ᵥ z) (t + 1) ⊆ supp z := by
      rw [hnew]
      exact union_subset hS fun i hi => (h.round hz hS hi).1
    refine ⟨hsub, ?_⟩
    by_cases hv : Φᵀ *ᵥ residual Φ S (Φ *ᵥ z) = 0
    · right
      have hw : z - refit Φ S (Φ *ᵥ z) = 0 := by
        rw [residual_eq] at hv
        exact (h.strongest_facts hz fun i hi => err_off hS hi).1 hv
      have hzS : ∀ i ∉ S, z i = 0 := fun i hi => by
        have := congrFun hw i
        rwa [Pi.sub_apply, refit_off hi, sub_zero] at this
      have hu := h.gram_unit ((card_le_card hsub).trans hz)
      exact refit_exact hu fun i hi => hzS i fun hi' => hi (by rw [hnew]; exact mem_union_left _ hi')
    · left
      rcases hprog with hc | hc
      · obtain ⟨i, hi⟩ := strongest_nonempty hv
        have hiS := (h.round hz hS hi).2.1
        have : S.card < (peelSupport Φ (Φ *ᵥ z) (t + 1)).card := by
          rw [hnew]
          exact card_lt_card ⟨subset_union_left, fun hc => hiS (hc (mem_union_right _ hi))⟩
        omega
      · exfalso
        apply hv
        rw [residual_eq]
        have : refit Φ S (Φ *ᵥ z) = z := hc
        rw [this, sub_self]; simp

/-- **Exact `s`-step peeling theorem.** If `(2s-1) μ(Φ) < 1`, then every `z` with at most `s` nonzero
entries, whatever their sizes, is returned exactly from `y = Φ z` after `s` rounds (and stays put). -/
theorem Coherent.peel_exact (h : Coherent Φ s) (hz : (supp z).card ≤ s) {T : ℕ}
    (hT : (supp z).card ≤ T) : peel Φ (Φ *ᵥ z) T = z := by
  obtain ⟨hS, hc | hc⟩ := h.invariant hz T
  · have heq : peelSupport Φ (Φ *ᵥ z) T = supp z := eq_of_subset_of_card_le hS (hT.trans hc)
    have hu := h.gram_unit hz
    rw [peel, heq]
    exact refit_exact hu fun i hi => not_mem_supp.mp hi
  · exact hc

/-- Two `s`-sparse vectors with the same encoding coincide. -/
theorem Coherent.injective (h : Coherent Φ s) {z' : ι → ℝ} (hz : (supp z).card ≤ s)
    (hz' : (supp z').card ≤ s) (he : Φ *ᵥ z = Φ *ᵥ z') : z = z' := by
  rw [← h.peel_exact hz hz, he, h.peel_exact hz' hz']

end Recovery

/-! ## 5. Ordered peeling: when each round finds exactly the largest remaining entry -/
section Ordered
variable {δ ι : Type*} [Fintype δ] [Fintype ι] [DecidableEq ι]

/-- ℓ¹ mass still to be found after `t` rounds, in the order `σ`. -/
def tail {s : ℕ} (z : ι → ℝ) (σ : Fin s → ι) (t : ℕ) : ℝ := ∑ r : Fin s with t ≤ r.val, |z (σ r)|

/-- Corrected dominance condition for the enumeration `σ` of the support. -/
def Dominant {s : ℕ} (μ : ℝ) (z : ι → ℝ) (σ : Fin s → ι) : Prop :=
  ∀ t : Fin s,
    2 * μ * (1 + μ) / (1 + μ - t.val * μ) * tail z σ t.val < (1 + μ) * |z (σ t)| ∧
    ∀ r : Fin s, t < r → (1 - μ) * |z (σ r)| +
      2 * μ * (1 + μ) / (1 + μ - t.val * μ) * tail z σ t.val < (1 + μ) * |z (σ t)|

/-- **Ordered peeling.** Under `s μ < 1` (weaker than `(2s-1)μ < 1`) and corrected dominance, round
`t+1` selects exactly the `t`-th entry of the ordering, and `s` rounds return `z` exactly. -/
theorem peel_ordered {Φ : Matrix δ ι ℝ} (h : UnitCols Φ) {s : ℕ} (hsμ : (s : ℝ) * coherence Φ < 1)
    {z : ι → ℝ} (σ : Fin s → ι) (hσ : Function.Injective σ) (hr : ∀ i, z i ≠ 0 ↔ ∃ t, σ t = i)
    (hd : Dominant (coherence Φ) z σ) :
    (∀ t ≤ s, peelSupport Φ (Φ *ᵥ z) t = ({r : Fin s | r.val < t} : Finset (Fin s)).image σ) ∧
      peel Φ (Φ *ᵥ z) s = z := by
  set μ := coherence Φ with hμdef
  have hμ : 0 ≤ μ := coherence_nonneg Φ
  set S : ℕ → Finset ι := fun t => ({r : Fin s | r.val < t} : Finset (Fin s)).image σ with hSdef
  have hcardS : ∀ t ≤ s, (S t).card = t := by
    intro t ht
    rw [hSdef]
    simp only
    rw [card_image_of_injective _ hσ, Fin.card_filter_val_lt, min_eq_right ht]
  have hmem : ∀ t (r : Fin s), σ r ∈ S t ↔ r.val < t := by
    intro t r
    simp only [hSdef, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨a, ha, hae⟩ => hσ hae ▸ ha, fun h => ⟨r, h, rfl⟩⟩
  have hunit : ∀ t ≤ s, IsUnit ((sub Φ (S t))ᵀ * sub Φ (S t)).det := by
    intro t ht
    apply gram_isUnit h
    rw [hcardS t ht]
    have : (t : ℝ) ≤ s := by exact_mod_cast ht
    nlinarith
  have key : ∀ t (ht : t < s), strongest (Φᵀ *ᵥ residual Φ (S t) (Φ *ᵥ z)) = {σ ⟨t, ht⟩} := by
    intro t ht
    have hu := hunit t ht.le
    set w := z - refit Φ (S t) (Φ *ᵥ z) with hw
    set v := Φᵀ *ᵥ residual Φ (S t) (Φ *ᵥ z) with hv
    have hvw : v = Φᵀ *ᵥ (Φ *ᵥ w) := by rw [hv, residual_eq]
    have hv0 : ∀ i ∈ S t, v i = 0 := fun i hi => residual_orth hu _ hi
    have hwz : ∀ i ∉ S t, w i = z i := fun i hi => by rw [hw, Pi.sub_apply, refit_off hi, sub_zero]
    set A := ∑ j, |w j| with hA
    set W := ∑ j ∈ S t, |w j| with hW
    have hpb := fun i => proxy_bound h w i
    rw [← hvw] at hpb
    have htR : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hts : (t : ℝ) + 1 ≤ s := by exact_mod_cast ht
    have hden : 0 < 1 + μ - t * μ := by nlinarith
    -- mass on the already fitted coordinates
    have hWle : (1 + μ) * W ≤ t * (μ * A) := by
      have : ∀ j ∈ S t, (1 + μ) * |w j| ≤ μ * A := by
        intro j hj
        have := hpb j
        rw [hv0 j hj, zero_sub, abs_neg] at this
        linarith
      calc (1 + μ) * W = ∑ j ∈ S t, (1 + μ) * |w j| := by rw [hW, mul_sum]
        _ ≤ ∑ _j ∈ S t, μ * A := sum_le_sum this
        _ = _ := by rw [sum_const, hcardS t ht.le, nsmul_eq_mul]
    -- mass on the remaining coordinates
    have hrest : A = W + tail z σ t := by
      rw [hA, hW, ← sum_add_sum_compl (S t)]
      congr 1
      have h1 : ∑ j ∈ (S t)ᶜ, |w j| = ∑ j ∈ (S t)ᶜ, |z j| :=
        sum_congr rfl fun j hj => by rw [hwz j (mem_compl.mp hj)]
      rw [h1, tail]
      symm
      rw [← sum_image (f := fun j => |z j|) (s := {r : Fin s | t ≤ r.val}) (g := σ)
        (fun a _ b _ hab => hσ hab)]
      apply sum_subset
      · intro j hj
        obtain ⟨r, hr1, rfl⟩ := mem_image.mp hj
        rw [mem_compl, hmem]
        simpa using hr1
      · intro j hj hj'
        rw [abs_eq_zero]
        by_contra hne
        obtain ⟨r, rfl⟩ := (hr j).mp hne
        rw [mem_compl, hmem] at hj
        exact hj' (mem_image_of_mem _ (by simpa using hj))
    have hAle : μ * A ≤ μ * (1 + μ) / (1 + μ - t * μ) * tail z σ t := by
      have : A * (1 + μ - t * μ) ≤ tail z σ t * (1 + μ) := by nlinarith
      have h2 : A ≤ tail z σ t * (1 + μ) / (1 + μ - t * μ) := (le_div_iff₀ hden).mpr this
      calc μ * A ≤ μ * (tail z σ t * (1 + μ) / (1 + μ - t * μ)) := by gcongr
        _ = _ := by ring
    set B := 2 * μ * (1 + μ) / (1 + μ - t * μ) * tail z σ t with hB
    have hAB : 2 * (μ * A) ≤ B := by
      calc 2 * (μ * A) ≤ 2 * (μ * (1 + μ) / (1 + μ - t * μ) * tail z σ t) := by linarith
        _ = B := by rw [hB]; ring
    obtain ⟨hd1, hd2⟩ := hd ⟨t, ht⟩
    simp only at hd1 hd2
    have hnt : σ ⟨t, ht⟩ ∉ S t := by rw [hmem]; exact lt_irrefl _
    -- response of the target
    have htarget : (1 + μ) * |z (σ ⟨t, ht⟩)| - μ * A ≤ |v (σ ⟨t, ht⟩)| := by
      have h1 := hpb (σ ⟨t, ht⟩)
      rw [hwz _ hnt] at h1
      have h3 := abs_sub_abs_le_abs_sub (z (σ ⟨t, ht⟩)) (v (σ ⟨t, ht⟩))
      rw [abs_sub_comm] at h3
      linarith
    have hμ1 : μ < 1 := by nlinarith
    have hA0 : 0 ≤ A := sum_nonneg fun _ _ => abs_nonneg _
    -- everybody else is weaker
    have hother : ∀ j, j ≠ σ ⟨t, ht⟩ → |v j| < |v (σ ⟨t, ht⟩)| := by
      intro j hj
      by_cases hjS : j ∈ S t
      · rw [hv0 j hjS, abs_zero]
        have := mul_nonneg hμ hA0
        linarith
      · have h1 := hpb j
        rw [hwz j hjS] at h1
        have h3 := abs_sub_abs_le_abs_sub (v j) (z j)
        have h4 : |v j| ≤ (1 - μ) * |z j| + μ * A := by linarith
        by_cases hz0 : z j = 0
        · rw [hz0, abs_zero, mul_zero] at h4
          linarith
        · obtain ⟨r, rfl⟩ := (hr j).mp hz0
          rw [hmem, not_lt] at hjS
          have hlt : (⟨t, ht⟩ : Fin s) < r :=
            lt_of_le_of_ne hjS fun he => hj (by rw [he])
          have := hd2 r hlt
          linarith
    have hpos : v (σ ⟨t, ht⟩) ≠ 0 := by
      rw [← abs_pos]
      have := mul_nonneg hμ hA0
      linarith
    ext j
    rw [mem_strongest, mem_singleton]
    constructor
    · rintro ⟨_, hj⟩
      by_contra hne
      exact absurd (hj (σ ⟨t, ht⟩)) (not_le.mpr (hother j hne))
    · rintro rfl
      exact ⟨hpos, fun k => (eq_or_ne k (σ ⟨t, ht⟩)).elim (fun h => h ▸ le_rfl) fun h => (hother k h).le⟩
  have hall : ∀ t ≤ s, peelSupport Φ (Φ *ᵥ z) t = S t := by
    intro t
    induction t with
    | zero => intro _; simp [peelSupport, hSdef]
    | succ t ih =>
      intro ht
      rw [peelSupport, ih (by omega), key t (by omega)]
      ext j
      simp only [hSdef, mem_union, mem_image, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro (⟨r, hr1, rfl⟩ | rfl)
        · exact ⟨r, by omega, rfl⟩
        · exact ⟨⟨t, by omega⟩, by simp, rfl⟩
      · rintro ⟨r, hr1, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr1 with h1 | h1
        · exact Or.inl ⟨r, h1, rfl⟩
        · right; congr 1; exact Fin.ext h1
  refine ⟨hall, ?_⟩
  rw [peel, hall s le_rfl]
  apply refit_exact (hunit s le_rfl)
  intro i hi
  by_contra hne
  obtain ⟨r, rfl⟩ := (hr i).mp hne
  exact hi ((hmem s r).mpr r.2)

end Ordered


/-! ## 6. One-step thresholding: the exact worst-case limit -/
section OneStep
variable {δ ι : Type*} [Fintype δ] [Fintype ι] [DecidableEq ι]

lemma hard_zero {τ t : ℝ} (h : |t| ≤ τ) : hard τ t = 0 := by simp [hard, not_lt.mpr h]
lemma hard_self {τ t : ℝ} (h : τ < |t|) : hard τ t = t := by simp [hard, h]

/-- One linear projection followed by one threshold. -/
noncomputable def oneStep (Φ : Matrix δ ι ℝ) (τ : ℝ) (y : δ → ℝ) : ι → ℝ :=
  fun i => hard τ ((Φᵀ *ᵥ y) i)

/-- Threshold `τ` finds the support of `z` in one step. -/
def Isolates (Φ : Matrix δ ι ℝ) (τ : ℝ) (z : ι → ℝ) : Prop :=
  ∀ i, oneStep Φ τ (Φ *ᵥ z) i ≠ 0 ↔ z i ≠ 0

variable {Φ : Matrix δ ι ℝ} {z : ι → ℝ} {m : ι}

/-- ℓ¹ mass of everything except the tail entry `m`. -/
def loud (z : ι → ℝ) (m : ι) : ℝ := ∑ i ∈ univ.erase m, |z i|

lemma l1_split (z : ι → ℝ) (m : ι) : ∑ i, |z i| = |z m| + loud z m :=
  (add_sum_erase _ (fun i => |z i|) (mem_univ m)).symm

/-- **One step suffices** beyond the limit: if the smallest active entry satisfies
`2 μ L < (1-μ) |z_m|`, the threshold `τ = μ ‖z‖₁` isolates the support, for every frame. -/
theorem oneStep_success (h : UnitCols Φ) (hmin : ∀ i, z i ≠ 0 → |z m| ≤ |z i|)
    (hgap : 2 * coherence Φ * loud z m < (1 - coherence Φ) * |z m|) :
    Isolates Φ (coherence Φ * ∑ i, |z i|) z := by
  have hμ := coherence_nonneg Φ
  intro i
  have hb := proxy_bound h z i
  have hs := l1_split z m
  constructor
  · intro hne h0
    apply hne
    apply hard_zero
    rwa [h0, sub_zero, abs_zero, sub_zero] at hb
  · intro hi
    have h1 := hmin i hi
    have h3 := abs_sub_abs_le_abs_sub (z i) ((Φᵀ *ᵥ (Φ *ᵥ z)) i)
    rw [abs_sub_comm] at h3
    have hlt : coherence Φ * ∑ i, |z i| < |(Φᵀ *ᵥ (Φ *ᵥ z)) i| := by
      have : (1 + coherence Φ) * |z m| ≤ (1 + coherence Φ) * |z i| := by gcongr
      rw [hs] at hb ⊢
      nlinarith
    rw [oneStep, hard_self hlt]
    intro h0
    rw [h0, abs_zero] at hlt
    exact absurd hlt (not_lt.mpr (mul_nonneg hμ (sum_nonneg fun _ _ => abs_nonneg _)))

/-- Fully aligned cross-talk: all of it opposes the tail entry `m`, and all of it adds up at the
inactive coordinate `j`. -/
structure Aligned (Φ : Matrix δ ι ℝ) (z : ι → ℝ) (m j : ι) : Prop where
  tail_ne : z m ≠ 0
  inactive : z j = 0
  oppose : z m * ∑ i ∈ univ.erase m, gram Φ m i * z i = -(coherence Φ * |z m| * loud z m)
  pile : |∑ i, gram Φ j i * z i| = coherence Φ * ∑ i, |z i|

/-- Exact response of the tail coordinate under aligned cross-talk. -/
theorem aligned_tail (h : UnitCols Φ) {j : ι} (ha : Aligned Φ z m j) :
    z m * (Φᵀ *ᵥ (Φ *ᵥ z)) m = |z m| * (|z m| - coherence Φ * loud z m) := by
  rw [proxy_eq, ← add_sum_erase _ _ (mem_univ m), gram_self h, one_mul, mul_add, ha.oppose,
    ← abs_mul_abs_self (z m)]
  ring

/-- **One step fails when the tail is drowned.** With aligned cross-talk and `|z_m| ≤ μ L`, the tail's
response is zero or has the wrong sign, an inactive coordinate answers at least as loudly, and no
threshold isolates the support. -/
theorem oneStep_drowned (h : UnitCols Φ) {j : ι} (ha : Aligned Φ z m j)
    (hd : |z m| ≤ coherence Φ * loud z m) :
    z m * (Φᵀ *ᵥ (Φ *ᵥ z)) m ≤ 0 ∧
      |(Φᵀ *ᵥ (Φ *ᵥ z)) m| ≤ |(Φᵀ *ᵥ (Φ *ᵥ z)) j| ∧ ∀ τ, ¬ Isolates Φ τ z := by
  have hzm : 0 < |z m| := abs_pos.mpr ha.tail_ne
  have ht := aligned_tail h ha
  have hμ := coherence_nonneg Φ
  have habs : |(Φᵀ *ᵥ (Φ *ᵥ z)) m| = coherence Φ * loud z m - |z m| := by
    have h1 := congrArg abs ht
    rw [abs_mul, abs_mul, abs_abs, abs_of_nonpos (sub_nonpos.mpr hd)] at h1
    have := mul_left_cancel₀ hzm.ne' h1
    linarith
  have hle : |(Φᵀ *ᵥ (Φ *ᵥ z)) m| ≤ |(Φᵀ *ᵥ (Φ *ᵥ z)) j| := by
    rw [habs, proxy_eq Φ z j, ha.pile, l1_split z m]
    nlinarith [mul_nonneg hμ hzm.le]
  refine ⟨?_, hle, fun τ hτ => ?_⟩
  · rw [ht]; exact mul_nonpos_of_nonneg_of_nonpos hzm.le (sub_nonpos.mpr hd)
  · have h1 := (hτ m).mpr ha.tail_ne
    have h2 : ¬ oneStep Φ τ (Φ *ᵥ z) j ≠ 0 := fun h => (hτ j).mp h ha.inactive
    rw [not_ne_iff] at h2
    have h3 : τ < |(Φᵀ *ᵥ (Φ *ᵥ z)) m| := by
      by_contra hc; exact h1 (hard_zero (not_lt.mp hc))
    have h4 := h3.trans_le hle
    rw [oneStep, hard_self h4] at h2
    rw [h2, abs_zero] at h4 hle
    have : |(Φᵀ *ᵥ (Φ *ᵥ z)) m| = 0 := le_antisymm hle (abs_nonneg _)
    apply h1
    rw [oneStep, abs_eq_zero.mp this]
    simp [hard]

/-- **Exact one-step limit** for the smallest active entry under aligned cross-talk: some threshold
isolates the support iff `2 μ L < (1-μ) |z_m|`. The drowned range `|z_m| ≤ μ L` lies strictly inside
the failing range. -/
theorem oneStep_iff (h : UnitCols Φ) {j : ι} (ha : Aligned Φ z m j)
    (hmin : ∀ i, z i ≠ 0 → |z m| ≤ |z i|) :
    (∃ τ, Isolates Φ τ z) ↔ 2 * coherence Φ * loud z m < (1 - coherence Φ) * |z m| := by
  refine ⟨fun ⟨τ, hτ⟩ => ?_, fun hg => ⟨_, oneStep_success h hmin hg⟩⟩
  have hzm : 0 < |z m| := abs_pos.mpr ha.tail_ne
  by_cases hd : |z m| ≤ coherence Φ * loud z m
  · exact absurd hτ ((oneStep_drowned h ha hd).2.2 τ)
  push Not at hd
  have h1 := (hτ m).mpr ha.tail_ne
  have h2 : ¬ oneStep Φ τ (Φ *ᵥ z) j ≠ 0 := fun h => (hτ j).mp h ha.inactive
  rw [not_ne_iff] at h2
  have h3 : τ < |(Φᵀ *ᵥ (Φ *ᵥ z)) m| := by
    by_contra hc; exact h1 (hard_zero (not_lt.mp hc))
  have habs : |(Φᵀ *ᵥ (Φ *ᵥ z)) m| = |z m| - coherence Φ * loud z m := by
    have h1 := congrArg abs (aligned_tail h ha)
    rw [abs_mul, abs_mul, abs_abs, abs_of_pos (sub_pos.mpr hd)] at h1
    exact mul_left_cancel₀ hzm.ne' h1
  have hpile : |(Φᵀ *ᵥ (Φ *ᵥ z)) j| = coherence Φ * (|z m| + loud z m) := by
    rw [proxy_eq Φ z j, ha.pile, l1_split z m]
  by_cases hj : τ < |(Φᵀ *ᵥ (Φ *ᵥ z)) j|
  · rw [oneStep, hard_self hj] at h2
    rw [h2, abs_zero] at hpile
    nlinarith
  · rw [habs] at h3; rw [hpile] at hj; nlinarith

/-! ### The literal recursion `z ← T_τ(z + Φᵀ(y - Φ z))` -/

/-- One step of thresholded residual cancellation as written in the problem. -/
noncomputable def ihtStep (Φ : Matrix δ ι ℝ) (τ : ℝ) (y : δ → ℝ) (u : ι → ℝ) : ι → ℝ :=
  fun i => hard τ (u i + (Φᵀ *ᵥ (y - Φ *ᵥ u)) i)

/-- Iterates from `z^(0) = 0` with an arbitrary threshold schedule. -/
noncomputable def iht (Φ : Matrix δ ι ℝ) (τ : ℕ → ℝ) (y : δ → ℝ) : ℕ → ι → ℝ
  | 0 => 0
  | t + 1 => ihtStep Φ (τ t) y (iht Φ τ y t)

/-- Without a refit the recursion is never exact in finitely many steps: for two active entries with
overlapping atoms, as long as the iterates make no false detection, `z^(t) ≠ z` for every `t` and every
threshold schedule. -/
theorem iht_never_exact (h : UnitCols Φ) {a b : ι} (hab : a ≠ b) (hg : gram Φ a b ≠ 0)
    (ha : z a ≠ 0) (hb : z b ≠ 0) (hz : ∀ i, i ≠ a → i ≠ b → z i = 0) (τ : ℕ → ℝ)
    (hclean : ∀ t i, i ≠ a → i ≠ b → iht Φ τ (Φ *ᵥ z) t i = 0) (t : ℕ) :
    iht Φ τ (Φ *ᵥ z) t ≠ z := by
  induction t with
  | zero => intro h0; exact ha (by rw [← h0]; rfl)
  | succ t ih =>
    intro heq
    apply ih
    set u := iht Φ τ (Φ *ᵥ z) t with hu
    set e := z - u with he
    have hcu : ∀ i, i ≠ a → i ≠ b → u i = 0 := hclean t
    have hsum : ∀ i, ∑ j, gram Φ i j * e j = gram Φ i a * e a + gram Φ i b * e b := by
      intro i
      rw [← sum_subset (subset_univ {a, b}), sum_pair hab]
      intro j _ hj
      simp only [mem_insert, mem_singleton, not_or] at hj
      rw [he, Pi.sub_apply, hz j hj.1 hj.2, hcu j hj.1 hj.2, sub_zero, mul_zero]
    have hval : ∀ i, z i ≠ 0 → u i + ∑ j, gram Φ i j * e j = z i := by
      intro i hi
      have h1 := congrFun heq i
      rw [iht, ihtStep, ← hu, ← mulVec_sub, proxy_eq] at h1
      rw [← he] at h1
      unfold hard at h1
      split_ifs at h1 with h2
      · exact h1
      · exact absurd h1.symm hi
    have h1 := hval a ha
    have h2 := hval b hb
    rw [hsum, gram_self h, one_mul] at h1 h2
    have e1 : gram Φ a b * e b = 0 := by
      have : e a = z a - u a := rfl
      linarith
    have e2 : gram Φ b a * e a = 0 := by
      have : e b = z b - u b := rfl
      linarith
    rw [gram_comm] at e2
    have hb0 := (mul_eq_zero.mp e1).resolve_left hg
    have ha0 := (mul_eq_zero.mp e2).resolve_left hg
    funext i
    by_cases hia : i = a
    · rw [hia]; exact (sub_eq_zero.mp ha0).symm
    by_cases hib : i = b
    · rw [hib]; exact (sub_eq_zero.mp hb0).symm
    rw [hz i hia hib, hcu i hia hib]

/-! ### Smooth activations leak -/

/-- `t ↦ t / (1 + e^{-t})`. -/
noncomputable def silu (t : ℝ) : ℝ := t / (1 + Real.exp (-t))

/-- The smooth gate has no dead zone: it kills nothing but exact zeros. -/
theorem silu_eq_zero {t : ℝ} : silu t = 0 ↔ t = 0 := by
  have : 1 + Real.exp (-t) ≠ 0 := by positivity
  simp [silu, this]

/-- A smooth readout leaves a nonzero value at every inactive coordinate that receives cross-talk,
while the hard threshold returns exactly zero there. -/
theorem silu_leaks {η τ : ℝ} (h0 : η ≠ 0) (hτ : |η| ≤ τ) : silu η ≠ 0 ∧ hard τ η = 0 :=
  ⟨silu_eq_zero.not.mpr h0, hard_zero hτ⟩

end OneStep


/-! ## 7. Operator superposition: exact Rademacher law -/
section Rademacher
variable {K m n : ℕ}

/-- A sign `±1` as a real number. -/
def sgn (u : ℤˣ) : ℝ := ((u : ℤ) : ℝ)

/-- One sign vector `c_k ∈ {±1}^n` per operator. -/
abbrev Signs (K n : ℕ) := Fin K → Fin n → ℤˣ

/-- `S = ∑_k W_k C_k` with `C_k = diag(c_k)`. -/
def superpose (W : Fin K → Matrix (Fin m) (Fin n) ℝ) (c : Signs K n) : Matrix (Fin m) (Fin n) ℝ :=
  ∑ k, W k * diagonal fun j => sgn (c k j)

/-- `C_l x`. -/
def bindVec (c : Fin n → ℤˣ) (x : Fin n → ℝ) : Fin n → ℝ := (diagonal fun j => sgn (c j)) *ᵥ x

/-- Average over all `2^(K n)` sign assignments. -/
noncomputable def avg (f : Signs K n → ℝ) : ℝ := (∑ c, f c) / 2 ^ (K * n)

lemma card_signs : Fintype.card (Signs K n) = 2 ^ (K * n) := by
  have : Fintype.card ℤˣ = 2 := rfl
  simp [Signs, this, ← pow_mul, mul_comm]

lemma sgn_neg (u : ℤˣ) : sgn (-u) = -sgn u := by simp [sgn]
lemma sgn_mul_self (u : ℤˣ) : sgn u * sgn u = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [sgn, h]
lemma sgn_sq (u : ℤˣ) : sgn u ^ 2 = 1 := by rw [sq, sgn_mul_self]

/-- Flip one sign. -/
def flip (k : Fin K) (j : Fin n) (c : Signs K n) : Signs K n :=
  fun a b => if a = k ∧ b = j then -c a b else c a b

lemma flip_invol (k : Fin K) (j : Fin n) : Function.Involutive (flip (K := K) k j) := by
  intro c; funext a b; unfold flip; split_ifs <;> simp

lemma sum_flip {k : Fin K} {j : Fin n} (f : Signs K n → ℝ) : ∑ c, f (flip k j c) = ∑ c, f c :=
  Equiv.sum_comp (flip_invol k j).toPerm f

lemma sum_odd {k : Fin K} {j : Fin n} {f : Signs K n → ℝ} (h : ∀ c, f (flip k j c) = -f c) :
    ∑ c, f c = 0 := by
  have := sum_flip (k := k) (j := j) f
  simp only [h, sum_neg_distrib] at this
  linarith

/-- Interference sign of column `p.2` of operator `p.1` when reading operator `l`. -/
def chi (l : Fin K) (c : Signs K n) (p : Fin K × Fin n) : ℝ := sgn (c p.1 p.2) * sgn (c l p.2)

lemma chi_flip {l : Fin K} {p q : Fin K × Fin n} (hp : p.1 ≠ l) (c : Signs K n) :
    chi l (flip p.1 p.2 c) q = if q = p then -chi l c q else chi l c q := by
  have h1 : flip p.1 p.2 c l q.2 = c l q.2 := by
    unfold flip; rw [ite_eq_right]; exact fun h => hp h.1.symm
  unfold chi
  rw [h1]
  by_cases h : q = p
  · subst h; simp [flip, sgn_neg]
  · rw [ite_eq_right h]
    congr 2
    unfold flip; rw [ite_eq_right]; exact fun h' => h (Prod.ext h'.1 h'.2)

lemma sum_chi {l : Fin K} {p : Fin K × Fin n} (hp : p.1 ≠ l) : ∑ c, chi l c p = 0 :=
  sum_odd (k := p.1) (j := p.2) fun c => by rw [chi_flip hp, ite_eq_left rfl]

lemma sum_chi_mul {l : Fin K} {p q : Fin K × Fin n} (hp : p.1 ≠ l) :
    ∑ c, chi l c p * chi l c q = if p = q then (2 : ℝ) ^ (K * n) else 0 := by
  split_ifs with h
  · subst h
    have : ∀ c : Signs K n, chi l c p * chi l c p = 1 := fun c => by
      unfold chi
      calc _ = (sgn (c p.1 p.2) * sgn (c p.1 p.2)) * (sgn (c l p.2) * sgn (c l p.2)) := by ring
        _ = 1 := by rw [sgn_mul_self, sgn_mul_self, one_mul]
    simp only [this, sum_const, card_univ, card_signs]
    simp
  · exact sum_odd (k := p.1) (j := p.2) fun c => by
      rw [chi_flip hp, chi_flip hp, ite_eq_left rfl, ite_eq_right (Ne.symm h), neg_mul]

variable (W : Fin K → Matrix (Fin m) (Fin n) ℝ) (l : Fin K) (x : Fin n → ℝ)

/-- Cross-talk part of the readout. -/
def cross (c : Signs K n) (i : Fin m) : ℝ :=
  ∑ p ∈ (univ.erase l) ×ˢ univ, W p.1 i p.2 * x p.2 * chi l c p

/-- `S (C_l x) = W_l x + cross-talk`, for every sign assignment. -/
theorem readout_eq (c : Signs K n) (i : Fin m) :
    (superpose W c *ᵥ bindVec (c l) x) i = (W l *ᵥ x) i + cross W l x c i := by
  have h1 : (superpose W c *ᵥ bindVec (c l) x) i =
      ∑ k, ∑ j, W k i j * x j * chi l c (k, j) := by
    unfold superpose bindVec
    rw [sum_mulVec, Finset.sum_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [mulVec_mulVec, Matrix.mul_assoc, diagonal_mul_diagonal]
    simp only [mulVec, dotProduct, mul_diagonal, chi]
    exact sum_congr rfl fun j _ => by ring
  rw [h1, ← add_sum_erase _ _ (mem_univ l), cross, sum_product]
  congr 1
  simp only [mulVec, dotProduct, chi, sgn_mul_self, mul_one]

/-- **Exact unbiasedness.** -/
theorem rademacher_unbiased :
    (fun i => avg fun c : Signs K n => (superpose W c *ᵥ bindVec (c l) x) i) = W l *ᵥ x := by
  funext i
  have h0 : ∑ c : Signs K n, cross W l x c i = 0 := by
    unfold cross
    rw [sum_comm]
    refine sum_eq_zero fun p hp => ?_
    rw [← mul_sum, sum_chi (ne_of_mem_erase (mem_product.mp hp).1), mul_zero]
  simp only [avg, readout_eq, sum_add_distrib, h0, sum_const, card_univ, card_signs]
  simp

/-- Squared readout error `‖S C_l x - W_l x‖²`. -/
def sqErr (c : Signs K n) : ℝ :=
  ∑ i, ((superpose W c *ᵥ bindVec (c l) x) i - (W l *ᵥ x) i) ^ 2

/-- Cross-talk energy `∑_{k≠l} ∑_j ‖(W_k)_{·,j}‖² x_j²`. -/
def noise : ℝ := ∑ k ∈ univ.erase l, ∑ j, (∑ i, W k i j ^ 2) * x j ^ 2

/-- **Exact variance law.** -/
theorem rademacher_variance : avg (sqErr W l x) = noise W l x := by
  have h1 : ∀ i, ∑ c : Signs K n, cross W l x c i ^ 2 =
      ∑ p ∈ (univ.erase l) ×ˢ univ, (W p.1 i p.2 * x p.2) ^ 2 * 2 ^ (K * n) := by
    intro i
    simp only [cross, sq, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    rw [sum_comm]
    have hpl := ne_of_mem_erase (mem_product.mp hp).1
    have : ∀ q ∈ (univ.erase l) ×ˢ (univ : Finset (Fin n)),
        ∑ c : Signs K n, W p.1 i p.2 * x p.2 * chi l c p * (W q.1 i q.2 * x q.2 * chi l c q) =
          if p = q then W p.1 i p.2 * x p.2 * (W q.1 i q.2 * x q.2) * 2 ^ (K * n) else 0 := by
      intro q _
      rw [← mul_ite_zero, ← sum_chi_mul hpl, mul_sum]
      exact sum_congr rfl fun c _ => by ring
    rw [sum_congr rfl this, sum_ite_eq, ite_eq_left hp]
  have h2 : ∑ c : Signs K n, sqErr W l x c = noise W l x * 2 ^ (K * n) := by
    simp only [sqErr, readout_eq, add_sub_cancel_left]
    rw [sum_comm]
    simp only [h1]
    rw [sum_comm, sum_product, noise, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  rw [avg, h2, mul_div_assoc, div_self (by positivity), mul_one]

/-- Squared Frobenius norm. -/
def frobSq (A : Matrix (Fin m) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

/-- **Exact SNR.** For operators of equal Frobenius energy `E` and any finite input ensemble with
isotropic second moment `X Xᵀ = α I`, signal energy over mean cross-talk energy is `1/(K-1)`. -/
theorem snr_exact {M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) {α E : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hX : X * Xᵀ = α • (1 : Matrix (Fin n) (Fin n) ℝ)) (hW : ∀ k, frobSq (W k) = E) (hK : 2 ≤ K) :
    (∑ t, ∑ i, (W l *ᵥ fun j => X j t) i ^ 2) / (∑ t, avg (sqErr W l fun j => X j t))
      = 1 / ((K : ℝ) - 1) := by
  have hXe : ∀ j j', ∑ t, X j t * X j' t = if j = j' then α else 0 := by
    intro j j'
    have := congrFun (congrFun hX j) j'
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hsig : ∑ t, ∑ i, (W l *ᵥ fun j => X j t) i ^ 2 = α * E := by
    rw [sum_comm, ← hW l, frobSq, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [mulVec, dotProduct, sq, sum_mul_sum]
    rw [sum_comm]
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    have : ∀ j', ∑ t, W l i j * X j t * (W l i j' * X j' t) =
        if j = j' then W l i j * W l i j' * α else 0 := by
      intro j'
      rw [← mul_ite_zero, ← hXe, mul_sum]
      exact sum_congr rfl fun t _ => by ring
    simp only [this, sum_ite_eq, mem_univ, ite_true]
    ring
  have hnoise : ∑ t, avg (sqErr W l fun j => X j t) = ((K : ℝ) - 1) * (α * E) := by
    simp only [rademacher_variance, noise]
    rw [sum_comm]
    have : ∀ k ∈ univ.erase l, ∑ t, ∑ j, (∑ i, W k i j ^ 2) * X j t ^ 2 = α * E := by
      intro k _
      rw [sum_comm, ← hW k, frobSq, sum_comm (s := univ) (t := univ) (f := fun i j => W k i j ^ 2),
        mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have h := hXe j j
      rw [ite_eq_left rfl] at h
      rw [← mul_sum, ← h, mul_comm]
      congr 1
      exact sum_congr rfl fun t _ => sq _
    rw [sum_congr rfl this, sum_const, card_erase_of_mem (mem_univ l), card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have hK' : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  rw [hsig, hnoise]
  have := mul_pos hα hE
  field_simp

/-! ## 8. Sparse escape: exact readout of one operator from the superposed matrix -/

/-- **Dictionary form.** Operators `W_k = Φ Z_k` share one incoherent dictionary, atom `i` belongs to
operator `own i`, and at most `s` atoms are active for the input `x`. Then peeling the single vector
`S C_l x` and keeping the atoms of operator `l` gives `W_l x` exactly, for every sign assignment. -/
theorem operator_escape {ι : Type*} [Fintype ι] [DecidableEq ι] {Φ : Matrix (Fin m) ι ℝ} {s : ℕ}
    (h : Coherent Φ s) (own : ι → Fin K) (Z : Fin K → Matrix ι (Fin n) ℝ)
    (hZ : ∀ k i j, own i ≠ k → Z k i j = 0)
    (hs : (supp fun i => ∑ j, |Z (own i) i j * x j|).card ≤ s) (c : Signs K n) :
    (Φ *ᵥ fun i => if own i = l then
      peel Φ (superpose (fun k => Φ * Z k) c *ᵥ bindVec (c l) x) s i else 0) = (Φ * Z l) *ᵥ x := by
  set ζ : ι → ℝ := fun i => ∑ j, Z (own i) i j * (chi l c (own i, j) * x j) with hζ
  have hy : superpose (fun k => Φ * Z k) c *ᵥ bindVec (c l) x = Φ *ᵥ ζ := by
    have : superpose (fun k => Φ * Z k) c *ᵥ bindVec (c l) x =
        Φ *ᵥ ∑ k, (Z k *ᵥ fun j => chi l c (k, j) * x j) := by
      unfold superpose bindVec
      rw [sum_mulVec, mulVec_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [mulVec_mulVec, Matrix.mul_assoc, diagonal_mul_diagonal, Matrix.mul_assoc, ← mulVec_mulVec,
        ← mulVec_mulVec]
      congr 2
      funext j
      simp [mulVec_diagonal, chi]
    rw [this]
    congr 1
    funext i
    rw [Finset.sum_apply, sum_eq_single (own i)]
    · rfl
    · intro k _ hk
      simp [mulVec, dotProduct, hZ k i _ hk.symm]
    · simp
  have hsupp : (supp ζ).card ≤ s := by
    refine (card_le_card fun i hi => ?_).trans hs
    rw [mem_supp] at hi ⊢
    intro h0
    apply hi
    have h1 := (sum_eq_zero_iff_of_nonneg fun j _ => abs_nonneg _).mp h0
    refine sum_eq_zero fun j hj => ?_
    have h2 := abs_eq_zero.mp (h1 j hj)
    calc _ = chi l c (own i, j) * (Z (own i) i j * x j) := by ring
      _ = 0 := by rw [h2, mul_zero]
  rw [hy, h.peel_exact hsupp hsupp, ← mulVec_mulVec]
  congr 1
  funext i
  split_ifs with hi
  · simp only [hζ, hi, chi, sgn_mul_self, one_mul]; rfl
  · simp [mulVec, dotProduct, hZ l i _ hi]

/-- Columns of `S` rescaled to unit length. Computed from `S` alone. -/
noncomputable def normCols (S : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => S i j / √(∑ a, S a j ^ 2)

/-- Decoder for operator `l`: peel `y` on the normalised columns of `S`, keep the columns that belong
to `l`, re-encode. It uses only `S`, `y` and the column ownership map. -/
noncomputable def opDecode (S : Matrix (Fin m) (Fin n) ℝ) (own : Fin n → Fin K) (l : Fin K)
    (y : Fin m → ℝ) (T : ℕ) : Fin m → ℝ :=
  normCols S *ᵥ fun j => if own j = l then peel (normCols S) y T j else 0

variable {W}

lemma superpose_owned {own : Fin n → Fin K} (hW : ∀ k i j, own j ≠ k → W k i j = 0)
    (c : Signs K n) (i : Fin m) (j : Fin n) :
    superpose W c i j = W (own j) i j * sgn (c (own j) j) := by
  unfold superpose
  rw [Matrix.sum_apply, sum_eq_single (own j)]
  · simp [mul_diagonal]
  · intro k _ hk; simp [mul_diagonal, hW k i j hk.symm]
  · simp

/-- **Self-dictionary form.** Operators with disjoint column supports: the normalised columns of the
superposed matrix `S` are themselves the dictionary, so nothing except `S` is needed. If they satisfy
`(2s-1) μ < 1` and `x` has at most `s` nonzero entries, `W_l x` is recovered exactly from `S C_l x`. -/
theorem column_escape {own : Fin n → Fin K} (hW : ∀ k i j, own j ≠ k → W k i j = 0)
    (hne : ∀ j, ∃ i, W (own j) i j ≠ 0) (c : Signs K n) {s : ℕ}
    (hcoh : (2 * (s : ℝ) - 1) * coherence (normCols (superpose W c)) < 1)
    (hx : (supp x).card ≤ s) :
    opDecode (superpose W c) own l (superpose W c *ᵥ bindVec (c l) x) s = W l *ᵥ x := by
  set S := superpose W c with hS
  set ρ : Fin n → ℝ := fun j => √(∑ a, S a j ^ 2) with hρ
  have hpos : ∀ j, 0 < ∑ a, S a j ^ 2 := by
    intro j
    obtain ⟨i, hi⟩ := hne j
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun a => S a j ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ i))
    have : S i j ≠ 0 := by
      rw [hS, superpose_owned hW]
      refine mul_ne_zero hi fun h0 => ?_
      have := sgn_mul_self (c (own j) j)
      rw [h0, mul_zero] at this
      exact zero_ne_one this
    positivity
  have hρpos : ∀ j, 0 < ρ j := fun j => Real.sqrt_pos.mpr (hpos j)
  have hunit : UnitCols (normCols S) := by
    intro j
    simp only [normCols, div_pow]
    rw [← sum_div, Real.sq_sqrt (hpos j).le, div_self (hpos j).ne']
  have hmul : ∀ i j (t : ℝ), normCols S i j * (ρ j * t) = S i j * t := by
    intro i j t
    have := (hρpos j).ne'
    simp only [normCols]
    change S i j / ρ j * (ρ j * t) = _
    field_simp
  set ζ : Fin n → ℝ := fun j => ρ j * (sgn (c l j) * x j) with hζ
  have hy : S *ᵥ bindVec (c l) x = normCols S *ᵥ ζ := by
    funext i
    simp only [mulVec, dotProduct, hζ, hmul, bindVec, diagonal_apply, ite_mul, zero_mul,
      sum_ite_eq, mem_univ, ite_true]
  have hsupp : (supp ζ).card ≤ s := by
    refine (card_le_card fun j hj => ?_).trans hx
    rw [mem_supp] at hj ⊢
    intro h0; apply hj; simp [hζ, h0]
  have hc : Coherent (normCols S) s := ⟨hunit, hcoh⟩
  rw [opDecode, hy, hc.peel_exact hsupp hsupp]
  funext i
  simp only [mulVec, dotProduct]
  refine sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · rw [hζ, hmul, hS, superpose_owned hW, hj]
    calc _ = W l i j * x j * (sgn (c l j) * sgn (c l j)) := by ring
      _ = _ := by rw [sgn_mul_self, mul_one]
  · rw [mul_zero, hW l i j hj, zero_mul]

end Rademacher


/-! ## 9. Capacity: how far `N/d` can go with zero error -/
section Capacity
open Polynomial

/-- **Necessary (Welch + `(2s-1)μ < 1`).** `N ((2s-1)² - d) < d ((2s-1)² - 1)`. When `d < (2s-1)²` this
reads `N/d < ((2s-1)² - 1)/((2s-1)² - d)`; when `d ≥ (2s-1)²` Welch puts no limit on `N`. -/
theorem capacity_welch {δ ι : Type*} [Fintype δ] [Fintype ι] [DecidableEq ι] {Φ : Matrix δ ι ℝ}
    {s : ℕ} (h : Coherent Φ s) (hs : 1 ≤ s) (hN : Fintype.card δ < Fintype.card ι) :
    (Fintype.card ι : ℝ) * ((2 * (s : ℝ) - 1) ^ 2 - Fintype.card δ) <
      Fintype.card δ * ((2 * (s : ℝ) - 1) ^ 2 - 1) := by
  obtain ⟨hd, h1⟩ := card_facts h.unit hN
  have hd' : (0 : ℝ) < Fintype.card δ := by exact_mod_cast hd
  have h1' : (1 : ℝ) < Fintype.card ι := by exact_mod_cast h1
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hμ := coherence_nonneg Φ
  have hw := welch_sq h.unit hN
  rw [div_le_iff₀ (mul_pos hd' (by linarith))] at hw
  set A := 2 * (s : ℝ) - 1 with hA
  have hA1 : 1 ≤ A := by linarith
  have hsq : A ^ 2 * coherence Φ ^ 2 < 1 := by
    rw [← mul_pow]; exact pow_lt_one₀ (by positivity) h.coh two_ne_zero
  have h3 : A ^ 2 * ((Fintype.card ι : ℝ) - Fintype.card δ) <
      Fintype.card δ * (Fintype.card ι - 1) := by
    have hp : 0 < (Fintype.card δ : ℝ) * (Fintype.card ι - 1) := mul_pos hd' (by linarith)
    calc _ ≤ A ^ 2 * (coherence Φ ^ 2 * (Fintype.card δ * (Fintype.card ι - 1))) := by gcongr
      _ = (A ^ 2 * coherence Φ ^ 2) * (Fintype.card δ * (Fintype.card ι - 1)) := by ring
      _ < 1 * (Fintype.card δ * (Fintype.card ι - 1)) := by gcongr
      _ = _ := one_mul _
  linarith

/-- **Necessary for a `ρ`-fold packing**: `(ρ-1)(2s-1)² + 1 < ρ d`. -/
theorem capacity_necessary {δ ι : Type*} [Fintype δ] [Fintype ι] [DecidableEq ι] {Φ : Matrix δ ι ℝ}
    {s : ℕ} (h : Coherent Φ s) (hs : 1 ≤ s) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (hN : Fintype.card δ < Fintype.card ι) (hr : ρ * Fintype.card δ ≤ Fintype.card ι) :
    (ρ - 1) * (2 * (s : ℝ) - 1) ^ 2 + 1 < ρ * Fintype.card δ := by
  have hc := capacity_welch h hs hN
  obtain ⟨hd, h1⟩ := card_facts h.unit hN
  have hd' : (0 : ℝ) < Fintype.card δ := by exact_mod_cast hd
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  set a := (2 * (s : ℝ) - 1) ^ 2 with ha
  have ha1 : 1 ≤ a := by rw [ha]; nlinarith
  set D : ℝ := (Fintype.card δ : ℝ)
  rcases lt_trichotomy a D with hlt | heq | hgt
  · nlinarith
  · rw [heq, sub_self, mul_zero] at hc
    have : 0 < D - 1 := (mul_pos_iff_of_pos_left hd').mp hc
    rw [heq]; linarith
  · have h2 : ρ * D * (a - D) ≤ Fintype.card ι * (a - D) :=
      mul_le_mul_of_nonneg_right hr (by linarith)
    have h3 : D * (ρ * (a - D)) < D * (a - 1) := by nlinarith
    have := lt_of_mul_lt_mul_left h3 hd'.le
    linarith

/-- Value at `x` of the polynomial with coefficients `f 0, …, f r`. -/
def ev {p r : ℕ} (f : Fin (r + 1) → ZMod p) (x : ZMod p) : ZMod p := ∑ k, f k * x ^ (k : ℕ)

/-- Explicit frame: `d = p²` coordinates `(x, y)`, one column per polynomial of degree `≤ r`, equal to
`1/√p` on the graph of the polynomial and `0` elsewhere. -/
noncomputable def polyFrame (p r : ℕ) : Matrix (ZMod p × ZMod p) (Fin (r + 1) → ZMod p) ℝ :=
  fun a f => if ev f a.1 = a.2 then 1 / √(p : ℝ) else 0

variable {p : ℕ} [hp : Fact p.Prime]

/-- Two different polynomials of degree `≤ r` agree in at most `r` points. -/
lemma agree_le {r : ℕ} {f g : Fin (r + 1) → ZMod p} (hfg : f ≠ g) :
    (univ.filter fun x => ev f x = ev g x).card ≤ r := by
  set P : (ZMod p)[X] := ∑ k : Fin (r + 1), C (f k - g k) * X ^ (k : ℕ) with hP
  have hcoeff : ∀ k : Fin (r + 1), P.coeff k = f k - g k := by
    intro k
    rw [hP, finsetSum_coeff, sum_eq_single k]
    · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro j _ hj
      rw [coeff_C_mul_X_pow, ite_eq_right]
      exact fun h => hj (Fin.ext h.symm)
    · simp
  have hP0 : P ≠ 0 := by
    intro h0
    apply hfg
    funext k
    have := hcoeff k
    rw [h0, coeff_zero] at this
    exact (sub_eq_zero.mp this.symm)
  have hdeg : P.natDegree ≤ r := by
    refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp k.2)
  have heval : ∀ x, P.eval x = ev f x - ev g x := by
    intro x
    rw [hP, eval_finsetSum, ev, ev, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by simp [sub_mul]
  calc _ ≤ P.roots.toFinset.card := by
        refine card_le_card fun x hx => ?_
        rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot, heval, sub_eq_zero]
        exact (mem_filter.mp hx).2
    _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := card_roots' P
    _ ≤ r := hdeg

lemma polyFrame_gram {r : ℕ} (f g : Fin (r + 1) → ZMod p) :
    gram (polyFrame p r) f g = (univ.filter fun x => ev f x = ev g x).card / (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have h1 : ∀ x : ZMod p, ∑ y, polyFrame p r (x, y) f * polyFrame p r (x, y) g =
      if ev f x = ev g x then 1 / (p : ℝ) else 0 := by
    intro x
    simp only [polyFrame, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    by_cases h : ev f x = ev g x
    · rw [ite_eq_left h.symm, ite_eq_left h, div_mul_div_comm, one_mul, Real.mul_self_sqrt hp0.le]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
  rw [gram, Fintype.sum_prod_type]
  simp only [h1]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  ring

/-- **Explicit packing.** For a prime `p`, `p^(r+1)` unit vectors in dimension `p²` with coherence at
most `r/p`. -/
theorem polyFrame_spec (r : ℕ) :
    UnitCols (polyFrame p r) ∧ coherence (polyFrame p r) ≤ (r : ℝ) / p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  constructor
  · intro f
    have := polyFrame_gram (p := p) f f
    simp only [filter_true, card_univ, ZMod.card, div_self hp0.ne'] at this
    rw [← this, gram]
    exact sum_congr rfl fun _ _ => sq _
  · refine coherence_le (by positivity) fun f g hfg => ?_
    rw [polyFrame_gram, abs_of_nonneg (by positivity)]
    gcongr
    exact_mod_cast agree_le hfg

/-- Relabelling rows and columns changes neither norms nor coherence bounds. -/
lemma reindex_frame {δ ι δ' ι' : Type*} [Fintype δ] [Fintype ι] [Fintype δ'] [Fintype ι']
    {Φ : Matrix δ ι ℝ} (e : δ' ≃ δ) (e' : ι' ≃ ι) (h : UnitCols Φ) {b : ℝ} (hb : 0 ≤ b)
    (hc : coherence Φ ≤ b) :
    UnitCols (Φ.submatrix e e') ∧ coherence (Φ.submatrix e e') ≤ b := by
  have hg : ∀ i j, gram (Φ.submatrix e e') i j = gram Φ (e' i) (e' j) := fun i j =>
    e.sum_comp fun a => Φ a (e' i) * Φ a (e' j)
  refine ⟨fun i => ?_, coherence_le hb fun i j hij => ?_⟩
  · rw [← h (e' i)]; exact e.sum_comp fun a => Φ a (e' i) ^ 2
  · rw [hg]; exact (abs_gram_le Φ fun h => hij (e'.injective h)).trans hc

/-- **Sufficient, explicit.** If `p` is prime and `(2s-1) r < p`, then `p^(r+1)` directions fit in
dimension `p²` (superposition factor `p^(r-1)`) and every `s`-sparse vector is recovered exactly in at
most `s` rounds. -/
theorem explicit_packing (r s : ℕ) (h : (2 * (s : ℝ) - 1) * r < p) :
    ∃ Φ : Matrix (Fin (p ^ 2)) (Fin (p ^ (r + 1))) ℝ, Coherent Φ s ∧
      ∀ z, (supp z).card ≤ s → ∀ T, s ≤ T → peel Φ (Φ *ᵥ z) T = z := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have c1 : Fintype.card (ZMod p × ZMod p) = p ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, sq]
  have c2 : Fintype.card (Fin (r + 1) → ZMod p) = p ^ (r + 1) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  obtain ⟨hu, hc⟩ := reindex_frame (Fintype.equivFinOfCardEq c1).symm
    (Fintype.equivFinOfCardEq c2).symm (polyFrame_spec (p := p) r).1 (by positivity)
    (polyFrame_spec (p := p) r).2
  set Φ := (polyFrame p r).submatrix (Fintype.equivFinOfCardEq c1).symm
    (Fintype.equivFinOfCardEq c2).symm
  have hcoh : Coherent Φ s := by
    refine ⟨hu, ?_⟩
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · have := coherence_nonneg Φ
      simp; linarith
    · have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
      calc (2 * (s : ℝ) - 1) * coherence Φ ≤ (2 * (s : ℝ) - 1) * (r / p) :=
            mul_le_mul_of_nonneg_left hc (by linarith)
        _ = (2 * (s : ℝ) - 1) * r / p := by ring
        _ < 1 := (div_lt_one hp0).mpr h
  exact ⟨Φ, hcoh, fun z hz T hT => hcoh.peel_exact hz (hz.trans hT)⟩

end Capacity


/-! ## 10. Exponential packing by averaging over sign matrices -/
section SignFrames
variable {d N : ℕ}

/-- The `d × N` frame with entries `±1/√d`. -/
noncomputable def signFrame (c : Signs d N) : Matrix (Fin d) (Fin N) ℝ :=
  fun a i => sgn (c a i) / √(d : ℝ)

/-- Unnormalised inner product of columns `i` and `j`. -/
def corr (c : Signs d N) (i j : Fin N) : ℝ := ∑ a, sgn (c a i) * sgn (c a j)

lemma signFrame_gram (c : Signs d N) (i j : Fin N) :
    gram (signFrame c) i j = corr c i j / d := by
  have hd' : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [gram, corr, sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [signFrame, signFrame, div_mul_div_comm, Real.mul_self_sqrt hd']

lemma signFrame_unit (hd : 0 < d) (c : Signs d N) : UnitCols (signFrame c) := by
  intro i
  have h := signFrame_gram c i i
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [corr, sgn_mul_self, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    div_self hd'] at h
  rw [← h, gram]
  exact sum_congr rfl fun _ _ => sq _

/-- Exponential moment of one row. -/
lemma row_moment {i j : Fin N} (hij : i ≠ j) (t : ℝ) :
    ∑ r : Fin N → ℤˣ, Real.exp (t * (sgn (r i) * sgn (r j))) = 2 ^ N * Real.cosh t := by
  set f : (Fin N → ℤˣ) → ℝ := fun r => Real.exp (t * (sgn (r i) * sgn (r j))) with hf
  have hinv : Function.Involutive fun r : Fin N → ℤˣ => Function.update r i (-r i) := by
    intro r; simp
  have hflip : ∑ r, f (Function.update r i (-r i)) = ∑ r, f r := Equiv.sum_comp hinv.toPerm f
  have hpt : ∀ r, f r + f (Function.update r i (-r i)) = 2 * Real.cosh t := by
    intro r
    simp only [hf, Function.update_self, Function.update_of_ne hij.symm, sgn_neg]
    rw [Real.cosh_eq]
    rcases Int.units_eq_one_or (r i) with h1 | h1 <;> rcases Int.units_eq_one_or (r j) with h2 | h2 <;>
      simp [h1, h2, sgn] <;> ring
  have h2 : 2 * ∑ r, f r = ∑ _r : Fin N → ℤˣ, 2 * Real.cosh t := by
    rw [two_mul]
    nth_rewrite 2 [← hflip]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun r _ => hpt r
  have hcard : Fintype.card (Fin N → ℤˣ) = 2 ^ N := by
    have : Fintype.card ℤˣ = 2 := rfl
    simp [this]
  rw [sum_const, card_univ, hcard, nsmul_eq_mul] at h2
  push_cast at h2
  linarith

/-- Exponential moment of a column correlation: rows are independent. -/
lemma corr_moment {i j : Fin N} (hij : i ≠ j) (t : ℝ) :
    ∑ c : Signs d N, Real.exp (t * corr c i j) = (2 ^ N * Real.cosh t) ^ d := by
  have h1 : ∀ c : Signs d N, Real.exp (t * corr c i j) =
      ∏ a, Real.exp (t * (sgn (c a i) * sgn (c a j))) := by
    intro c; rw [corr, mul_sum, Real.exp_sum]
  simp only [h1]
  have h2 := (prod_univ_sum (fun _ : Fin d => (univ : Finset (Fin N → ℤˣ)))
    (fun _ r => Real.exp (t * (sgn (r i) * sgn (r j))))).symm
  rw [Fintype.piFinset_univ] at h2
  rw [h2]
  simp only [row_moment hij, prod_const, card_univ, Fintype.card_fin]

/-- **Exponential packing.** If `N(N-1) < exp(d μ²/2)`, some `±1/√d` matrix has `N` columns of
pairwise coherence below `μ`. -/
theorem exists_sign_frame (hd : 0 < d) {μ : ℝ} (hμ : 0 < μ)
    (hN : (N : ℝ) * (N - 1) < Real.exp (d * μ ^ 2 / 2)) :
    ∃ c : Signs d N, UnitCols (signFrame c) ∧ coherence (signFrame c) < μ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  by_contra hcon
  push Not at hcon
  have hcoh : ∀ c : Signs d N, μ ≤ coherence (signFrame c) := fun c => hcon c (signFrame_unit hd c)
  -- a sign matrix exists, so `N ≥ 2`
  have hN2 : 2 ≤ N := by
    by_contra h
    have hle : coherence (signFrame (fun _ _ => 1 : Signs d N)) ≤ 0 :=
      coherence_le le_rfl fun i j hij => (hij (Fin.ext (by omega))).elim
    linarith [hcoh fun _ _ => 1]
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN2
  -- every sign matrix has a pair with large `cosh`
  have hbig : ∀ c : Signs d N, Real.exp (d * μ ^ 2) ≤
      ∑ p ∈ univ.offDiag, Real.cosh (μ * corr c p.1 p.2) := by
    intro c
    obtain ⟨i, j, hij, hg⟩ := coherence_attained (signFrame c)
    rw [signFrame_gram, abs_div, abs_of_pos hd'] at hg
    have h1 : d * μ ≤ |corr c i j| := by
      have := hcoh c
      rw [← hg, le_div_iff₀ hd'] at this
      linarith
    have h2 : Real.exp (d * μ ^ 2) ≤ 2 * Real.cosh (μ * corr c i j) := by
      rw [← Real.cosh_abs, abs_mul, abs_of_pos hμ, Real.cosh_eq]
      have h3 : Real.exp (d * μ ^ 2) ≤ Real.exp (μ * |corr c i j|) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have := (Real.exp_pos (-(μ * |corr c i j|))).le
      linarith
    have hsymm : corr c j i = corr c i j := sum_congr rfl fun _ _ => mul_comm _ _
    have hsub : ({(i, j), (j, i)} : Finset (Fin N × Fin N)) ⊆ univ.offDiag := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · simpa using hij
      · simpa using hij.symm
    calc _ ≤ _ := h2
      _ = ∑ p ∈ ({(i, j), (j, i)} : Finset (Fin N × Fin N)), Real.cosh (μ * corr c p.1 p.2) := by
          rw [sum_pair fun h => hij (Prod.ext_iff.mp h).1, hsymm]; ring
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.cosh_pos _).le
  -- the average is small
  have hsum : ∑ c : Signs d N, ∑ p ∈ univ.offDiag, Real.cosh (μ * corr c p.1 p.2) =
      (N : ℝ) * (N - 1) * (2 ^ N * Real.cosh μ) ^ d := by
    rw [sum_comm]
    have : ∀ p ∈ (univ : Finset (Fin N)).offDiag,
        ∑ c : Signs d N, Real.cosh (μ * corr c p.1 p.2) = (2 ^ N * Real.cosh μ) ^ d := by
      intro p hp
      have hp' : p.1 ≠ p.2 := (mem_offDiag.mp hp).2.2
      have e1 := corr_moment (d := d) hp' μ
      have e2 := corr_moment (d := d) hp' (-μ)
      rw [Real.cosh_neg] at e2
      simp only [Real.cosh_eq (μ * _), ← sum_div, sum_add_distrib, ← neg_mul, e1, e2]
      ring
    rw [sum_congr rfl this, sum_const, offDiag_card, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (Nat.le_mul_self N)]
    push_cast; ring
  have hcard : (Fintype.card (Signs d N) : ℝ) = (2 ^ N) ^ d := by
    rw [card_signs]; push_cast; rw [← pow_mul, mul_comm]
  have hlow : (2 ^ N) ^ d * Real.exp (d * μ ^ 2) ≤
      (N : ℝ) * (N - 1) * (2 ^ N * Real.cosh μ) ^ d := by
    rw [← hsum, ← hcard, ← nsmul_eq_mul, ← card_univ, ← sum_const]
    exact sum_le_sum fun c _ => hbig c
  have hcosh : Real.cosh μ ^ d ≤ Real.exp (d * μ ^ 2 / 2) := by
    calc _ ≤ Real.exp (μ ^ 2 / 2) ^ d := by
          gcongr
          exact Real.cosh_le_exp_half_sq μ
      _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring
  have hNN : 0 ≤ (N : ℝ) * (N - 1) := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    nlinarith
  have hpow : (0 : ℝ) < (2 ^ N) ^ d := by positivity
  rw [mul_pow] at hlow
  have h5 : Real.exp (d * μ ^ 2) ≤ (N : ℝ) * (N - 1) * Real.cosh μ ^ d := by
    refine le_of_mul_le_mul_left ?_ hpow
    linarith
  have h6 : Real.exp (d * μ ^ 2) = Real.exp (d * μ ^ 2 / 2) * Real.exp (d * μ ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h7 := h5.trans (mul_le_mul_of_nonneg_left hcosh hNN)
  rw [h6] at h7
  have := le_of_mul_le_mul_right h7 (Real.exp_pos _)
  linarith

/-- **Sufficient, exponential.** If `N(N-1) < exp(d / (2(2s-1)²))`, some `d × N` sign frame lets every
`s`-sparse vector be recovered exactly in at most `s` rounds. -/
theorem exponential_packing (hd : 0 < d) {s : ℕ} (hs : 1 ≤ s)
    (hN : (N : ℝ) * (N - 1) < Real.exp (d / (2 * (2 * (s : ℝ) - 1) ^ 2))) :
    ∃ Φ : Matrix (Fin d) (Fin N) ℝ, Coherent Φ s ∧
      ∀ z, (supp z).card ≤ s → ∀ T, s ≤ T → peel Φ (Φ *ᵥ z) T = z := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hA : 0 < 2 * (s : ℝ) - 1 := by linarith
  obtain ⟨c, hu, hc⟩ := exists_sign_frame (N := N) hd (μ := 1 / (2 * (s : ℝ) - 1)) (by positivity)
    (by convert hN using 2; field_simp)
  have hcoh : Coherent (signFrame c) s := ⟨hu, by rwa [lt_div_iff₀ hA, mul_comm] at hc⟩
  exact ⟨_, hcoh, fun z hz T hT => hcoh.peel_exact hz (hz.trans hT)⟩

end SignFrames

/-! ## 11. A hundredfold packing -/

/-- **100×, necessary**: `99 (2s-1)² + 1 < 100 d`. -/
theorem hundredfold_necessary {d N s : ℕ} {Φ : Matrix (Fin d) (Fin N) ℝ} (h : Coherent Φ s)
    (hs : 1 ≤ s) (hN : 0 < N) (h100 : 100 * d ≤ N) :
    99 * (2 * (s : ℝ) - 1) ^ 2 + 1 < 100 * d := by
  have hd : 0 < d := by
    by_contra h0
    obtain rfl : d = 0 := by omega
    simpa using h.unit ⟨0, hN⟩
  have h1 : (100 : ℝ) * d ≤ N := by exact_mod_cast h100
  have := capacity_necessary h hs (ρ := 100) (by norm_num) (by simp; omega) (by simpa using h1)
  simp only [Fintype.card_fin] at this
  linarith

/-- **100×, sufficient**: `d = p²` for any prime `p ≥ 100` with `2(2s-1) < p`. -/
theorem hundredfold_sufficient {p : ℕ} (hp : p.Prime) (h100 : 100 ≤ p) {s : ℕ}
    (hs : 2 * (2 * (s : ℝ) - 1) < p) :
    100 * p ^ 2 ≤ p ^ 3 ∧ ∃ Φ : Matrix (Fin (p ^ 2)) (Fin (p ^ 3)) ℝ, Coherent Φ s ∧
      ∀ z, (supp z).card ≤ s → ∀ T, s ≤ T → peel Φ (Φ *ᵥ z) T = z := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, explicit_packing 2 s (by push_cast; linarith)⟩
  calc 100 * p ^ 2 ≤ p * p ^ 2 := by gcongr
    _ = p ^ 3 := by ring

/-- **100×, concrete**: 1 030 301 directions in dimension 10 201, exact for every 25-sparse vector. -/
theorem hundredfold_concrete :
    ∃ Φ : Matrix (Fin 10201) (Fin 1030301) ℝ, Coherent Φ 25 ∧
      ∀ z, (supp z).card ≤ 25 → ∀ T, 25 ≤ T → peel Φ (Φ *ᵥ z) T = z :=
  (hundredfold_sufficient (p := 101) (by norm_num) (by norm_num) (s := 25) (by norm_num)).2


/-! ## 12. Concrete frames -/
section Frames'

lemma coherence_eq {δ ι : Type*} [Fintype δ] [Fintype ι] {Φ : Matrix δ ι ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i j, i ≠ j → |gram Φ i j| = b) {i j : ι} (hij : i ≠ j) : coherence Φ = b :=
  le_antisymm (coherence_le hb fun i j hij => (h i j hij).le) (h i j hij ▸ abs_gram_le Φ hij)

/-- Three unit vectors in the plane at 120°. -/
noncomputable def merc : Matrix (Fin 2) (Fin 3) ℝ :=
  !![1, -1/2, -1/2; 0, √3/2, -(√3/2)]

lemma merc_gram (i j : Fin 3) : gram merc i j = if i = j then 1 else -1/2 := by
  have h3 : √(3:ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;> simp [gram, merc, Fin.sum_univ_two] <;> nlinarith [h3]

lemma unit_of_gram {δ ι : Type*} [Fintype δ] [Fintype ι] {Φ : Matrix δ ι ℝ}
    (h : ∀ i, gram Φ i i = 1) : UnitCols Φ := fun i => by
  rw [← h i, gram]; exact sum_congr rfl fun _ _ => sq _

lemma merc_unit : UnitCols merc := unit_of_gram fun i => by rw [merc_gram]; simp

lemma merc_coh : coherence merc = 1/2 :=
  coherence_eq (by norm_num) (fun i j hij => by rw [merc_gram]; simp only [hij, ite_false]; norm_num [abs_of_neg])
    (show (0 : Fin 3) ≠ 1 by decide)

/-- **Witness 1a.** `N = 3 > d = 2`, coherence `1/2`, equality in the Welch bound, and every 1-sparse
vector of `ℝ³` is recovered exactly from its image in `ℝ²` in one round. -/
theorem witness_mercedes :
    UnitCols merc ∧ coherence merc = 1/2 ∧ coherence merc = √(((3:ℝ) - 2) / (2 * (3 - 1))) ∧
      ∀ z, (supp z).card ≤ 1 → peel merc (merc *ᵥ z) 1 = z := by
  have hc : Coherent merc 1 := ⟨merc_unit, by rw [merc_coh]; norm_num⟩
  refine ⟨merc_unit, merc_coh, ?_, fun z hz => hc.peel_exact hz hz⟩
  rw [merc_coh, show ((3:ℝ) - 2) / (2 * (3 - 1)) = (1/2)^2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Golden ratio. -/
noncomputable def gr : ℝ := (1 + √5) / 2
/-- Normalising constant of the icosahedral frame. -/
noncomputable def ic : ℝ := 1 / √(gr + 2)

/-- The six diagonals of the icosahedron. -/
noncomputable def ico : Matrix (Fin 3) (Fin 6) ℝ :=
  !![0, 0, ic, ic, ic * gr, -(ic * gr);
     ic, ic, ic * gr, -(ic * gr), 0, 0;
     ic * gr, -(ic * gr), 0, 0, ic, ic]

lemma ic_facts : ic ^ 2 = (1 - 1/√5) / 2 ∧ ic ^ 2 * gr = 1/√5 ∧ ic ^ 2 * gr ^ 2 = (1 + 1/√5) / 2 := by
  have h5 : √(5:ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hp : 0 < √(5:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hg : 0 < gr + 2 := by unfold gr; positivity
  have h1 : ic ^ 2 = (1 - 1/√5) / 2 := by
    rw [ic, div_pow, one_pow, Real.sq_sqrt hg.le, div_eq_iff hg.ne', gr]
    field_simp
    nlinarith
  have h2 : ic ^ 2 * gr = 1/√5 := by
    rw [h1, gr]; field_simp; nlinarith
  refine ⟨h1, h2, ?_⟩
  rw [sq gr, ← mul_assoc, h2, gr]; field_simp; ring

lemma ico_gram_self (i : Fin 6) : gram ico i i = 1 := by
  obtain ⟨h1, h2, h3⟩ := ic_facts
  generalize 1/√(5:ℝ) = k at h1 h2 h3
  fin_cases i <;> simp [gram, ico, Fin.sum_univ_three] <;> linarith [h1, h2, h3]

lemma ico_gram_off (i j : Fin 6) (h : i ≠ j) : |gram ico i j| = 1/√5 := by
  obtain ⟨h1, h2, h3⟩ := ic_facts
  have hp : (0:ℝ) ≤ 1/√5 := by positivity
  generalize 1/√(5:ℝ) = k at h1 h2 h3 hp ⊢
  have key : gram ico i j = k ∨ gram ico i j = -k := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl h
      | (left; simp only [gram, ico, Fin.sum_univ_three]; simp; linarith [h1, h2, h3])
      | (right; simp only [gram, ico, Fin.sum_univ_three]; simp; linarith [h1, h2, h3])
  rcases key with h | h <;> rw [h]
  · exact abs_of_nonneg hp
  · rw [abs_neg, abs_of_nonneg hp]

lemma ico_unit : UnitCols ico := unit_of_gram ico_gram_self
lemma ico_coh : coherence ico = 1/√5 :=
  coherence_eq (by positivity) ico_gram_off (show (0 : Fin 6) ≠ 1 by decide)

lemma sqrt5_bounds : (0.447:ℝ) < 1/√5 ∧ 1/√5 < 0.4473 := by
  have hp : 0 < √(5:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have h1 : √(5:ℝ) < 2.2370 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2 : 2.2360 < √(5:ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- **Witness 1b.** `N = 6 = 2d`, coherence `1/√5 < 1/2`, equality in the Welch bound, exact recovery of
every 1-sparse vector. -/
theorem witness_icosahedron :
    UnitCols ico ∧ coherence ico = 1/√5 ∧ coherence ico = √(((6:ℝ) - 3) / (3 * (6 - 1))) ∧
      ∀ z, (supp z).card ≤ 1 → peel ico (ico *ᵥ z) 1 = z := by
  have hc : Coherent ico 1 := ⟨ico_unit, by rw [ico_coh]; push_cast; linarith [sqrt5_bounds.2]⟩
  refine ⟨ico_unit, ico_coh, ?_, fun z hz => hc.peel_exact hz hz⟩
  rw [ico_coh, show ((6:ℝ) - 3) / (3 * (6 - 1)) = 1/5 by norm_num, Real.sqrt_div zero_le_one,
    Real.sqrt_one]

/-- Five unit vectors in `ℝ⁴` with all inner products `-1/4` (a regular simplex). -/
noncomputable def simp5 : Matrix (Fin 4) (Fin 5) ℝ :=
  !![(3*√5 - 1)/8, -(1 + √5)/8, -(1 + √5)/8, -(1 + √5)/8, 1/2;
     -(1 + √5)/8, (3*√5 - 1)/8, -(1 + √5)/8, -(1 + √5)/8, 1/2;
     -(1 + √5)/8, -(1 + √5)/8, (3*√5 - 1)/8, -(1 + √5)/8, 1/2;
     -(1 + √5)/8, -(1 + √5)/8, -(1 + √5)/8, (3*√5 - 1)/8, 1/2]

lemma simp5_gram (i j : Fin 5) : gram simp5 i j = if i = j then 1 else -1/4 := by
  have h5 : √(5:ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;> simp [gram, simp5, Fin.sum_univ_four] <;> nlinarith [h5]

lemma simp5_unit : UnitCols simp5 := unit_of_gram fun i => by rw [simp5_gram]; simp
lemma simp5_coh : coherence simp5 = 1/4 :=
  coherence_eq (by norm_num) (fun i j hij => by rw [simp5_gram]; simp only [hij, ite_false]; norm_num [abs_of_neg])
    (show (0 : Fin 5) ≠ 1 by decide)

/-- Loud entry 10, quiet tail 1. -/
def zLoud : Fin 5 → ℝ := ![10, 1, 0, 0, 0]

lemma supp_le {n : ℕ} {z : Fin n → ℝ} (S : Finset (Fin n)) (h : ∀ i ∉ S, z i = 0) :
    (supp z).card ≤ S.card :=
  card_le_card fun i hi => by_contra fun hS => mem_supp.mp hi (h i hS)

lemma zLoud_supp : (supp zLoud).card ≤ 2 :=
  supp_le {0, 1} (by intro i hi; fin_cases i <;> simp [zLoud] at hi ⊢)

lemma simp5_proxy (i : Fin 5) :
    (simp5ᵀ *ᵥ (simp5 *ᵥ zLoud)) i = ![39/4, -3/2, -11/4, -11/4, -11/4] i := by
  rw [proxy_eq]
  simp only [simp5_gram, Fin.sum_univ_five]
  fin_cases i <;> simp [zLoud] <;> norm_num

/-- `refit` on one column is the plain projection coefficient. -/
lemma refit_singleton {δ ι : Type*} [Fintype δ] [Fintype ι] [DecidableEq ι] {Φ : Matrix δ ι ℝ}
    (h : UnitCols Φ) (i : ι) (y : δ → ℝ) : refit Φ {i} y i = (Φᵀ *ᵥ y) i := by
  have hu := gram_isUnit h (S := {i}) (by simp)
  have h0 := residual_orth hu y (mem_singleton_self i)
  rw [residual, mulVec_sub, Pi.sub_apply, proxy_eq, sum_eq_single i, gram_self h, one_mul] at h0
  · linarith
  · intro j _ hj; rw [refit_off (by simpa using hj), mul_zero]
  · simp

/-- **Witness 2.** `N = 5 > d = 4`, `z = (10, 1, 0, 0, 0)`.
One step: the tail answers `-3/2` (wrong sign), silent coordinates answer `-11/4`, and no threshold
isolates the support. Two rounds of cancellation return `z` with zero error: round one selects exactly
the loud coordinate (fitted value `39/4`), round two adds the tail and both values become exact. -/
theorem witness_drowned_tail :
    UnitCols simp5 ∧ coherence simp5 = 1/4 ∧ |zLoud 1| ≤ coherence simp5 * loud zLoud 1 ∧
    (simp5ᵀ *ᵥ (simp5 *ᵥ zLoud)) 1 = -3/2 ∧ (simp5ᵀ *ᵥ (simp5 *ᵥ zLoud)) 2 = -11/4 ∧
    (∀ τ, ¬ Isolates simp5 τ zLoud) ∧
    peelSupport simp5 (simp5 *ᵥ zLoud) 1 = {0} ∧ peel simp5 (simp5 *ᵥ zLoud) 1 0 = 39/4 ∧
    peelSupport simp5 (simp5 *ᵥ zLoud) 2 = {0, 1} ∧ peel simp5 (simp5 *ᵥ zLoud) 2 = zLoud := by
  have hloud : loud zLoud 1 = 10 := by
    have h : loud zLoud 1 = ∑ i, |zLoud i| - |zLoud 1| := by rw [l1_split zLoud 1]; ring
    rw [h]; simp [Fin.sum_univ_five, zLoud]
  have hd : |zLoud 1| ≤ coherence simp5 * loud zLoud 1 := by
    rw [simp5_coh, hloud]; norm_num [zLoud]
  have ha : Aligned simp5 zLoud 1 2 := by
    refine ⟨by simp [zLoud], by simp [zLoud], ?_, ?_⟩
    · have h1 := add_sum_erase univ (fun i => gram simp5 1 i * zLoud i) (mem_univ 1)
      simp only [simp5_gram, Fin.sum_univ_five] at h1
      rw [simp5_coh, hloud]
      simp only [simp5_gram]
      simp [zLoud] at h1 ⊢
      linarith
    · rw [simp5_coh]
      simp only [simp5_gram, Fin.sum_univ_five]
      simp [zLoud]; norm_num [abs_of_neg]
  obtain ⟨hall, hex⟩ := peel_ordered simp5_unit (s := 2) (z := zLoud) (by rw [simp5_coh]; norm_num)
    ![0, 1] (by decide)
    (by intro i; fin_cases i <;> simp [zLoud, Fin.exists_fin_two])
    (by
      intro t
      rw [simp5_coh]
      have h0 : tail zLoud ![0, 1] 0 = 11 := by
        simp [tail, zLoud]; norm_num
      have h1 : tail zLoud ![0, 1] 1 = 1 := by
        have : ({r : Fin 2 | 1 ≤ r.val} : Finset (Fin 2)) = {1} := by decide
        simp [tail, zLoud, this]
      fin_cases t
      · refine ⟨?_, fun r hr => ?_⟩
        · simp only [Fin.zero_eta, h0]; norm_num [zLoud]
        · fin_cases r
          · simp at hr
          · simp only [Fin.zero_eta, h0]; norm_num [zLoud]
      · refine ⟨?_, fun r hr => ?_⟩
        · simp only [Fin.mk_one, h1]; norm_num [zLoud]
        · fin_cases r <;> simp at hr)
  have hs1 : peelSupport simp5 (simp5 *ᵥ zLoud) 1 = {0} := by
    rw [hall 1 (by norm_num)]; decide
  refine ⟨simp5_unit, simp5_coh, hd, ?_, ?_, (oneStep_drowned simp5_unit ha hd).2.2, hs1, ?_, ?_, hex⟩
  · rw [simp5_proxy]; simp
  · rw [simp5_proxy]; simp
  · rw [peel, hs1, refit_singleton simp5_unit, simp5_proxy]; simp
  · rw [hall 2 le_rfl]; decide

/-- The uniform theorem also covers this frame: every 2-sparse vector, at any dynamic range. -/
theorem simp5_all : ∀ z, (supp z).card ≤ 2 → peel simp5 (simp5 *ᵥ z) 2 = z := fun z hz =>
  Coherent.peel_exact (s := 2) ⟨simp5_unit, by rw [simp5_coh]; norm_num⟩ hz hz

/-- Dominance reaches beyond `(2s-1) μ < 1`: on the icosahedral frame `3μ > 1`, yet a `10 : 1` pair is
peeled in order and recovered exactly. -/
theorem ico_ordered :
    1 < (2 * (2:ℝ) - 1) * coherence ico ∧
      peel ico (ico *ᵥ ![10, 1, 0, 0, 0, 0]) 2 = ![10, 1, 0, 0, 0, 0] := by
  obtain ⟨hb1, hb2⟩ := sqrt5_bounds
  refine ⟨by rw [ico_coh]; linarith, ?_⟩
  refine (peel_ordered ico_unit (s := 2) (by rw [ico_coh]; push_cast; linarith) ![0, 1] (by decide)
    (by intro i; fin_cases i <;> simp [Fin.exists_fin_two]) ?_).2
  intro t
  rw [ico_coh]
  set k := 1/√(5:ℝ)
  have h0 : tail (![10, 1, 0, 0, 0, 0] : Fin 6 → ℝ) ![0, 1] 0 = 11 := by simp [tail]; norm_num
  have h1 : tail (![10, 1, 0, 0, 0, 0] : Fin 6 → ℝ) ![0, 1] 1 = 1 := by
    have : ({r : Fin 2 | 1 ≤ r.val} : Finset (Fin 2)) = {1} := by decide
    simp [tail, this]
  have hk : 0 < 1 + k := by linarith
  fin_cases t
  · have e : 2 * k * (1 + k) / (1 + k - ((0:ℕ):ℝ) * k) = 2 * k := by
      simp; field_simp
    refine ⟨?_, fun r hr => ?_⟩
    · simp only [Fin.zero_eta, h0, e]; simp; linarith
    · fin_cases r
      · simp at hr
      · simp only [Fin.zero_eta, h0, e]; simp; linarith
  · refine ⟨?_, fun r hr => ?_⟩
    · simp only [Fin.mk_one, h1]; simp; nlinarith
    · fin_cases r <;> simp at hr

end Frames'


/-! ## 13. Where the statement had to be corrected -/
section Corrections

/-- The dominance condition as stated in the problem: `|z_t| > μ/(1-(s-t)μ) ∑_{r>t} |z_r|`
(`t` counted from 1 there, from 0 here). -/
def StatedDominance {ι : Type*} {s : ℕ} (μ : ℝ) (z : ι → ℝ) (σ : Fin s → ι) : Prop :=
  ∀ t : Fin s, μ / (1 - ((s : ℝ) - (t.val + 1)) * μ) * tail z σ (t.val + 1) < |z (σ t)|

lemma tail_two {ι : Type*} (z : ι → ℝ) (σ : Fin 2 → ι) :
    tail z σ 1 = |z (σ 1)| ∧ tail z σ 2 = 0 := by
  have h1 : ({r : Fin 2 | 1 ≤ r.val} : Finset (Fin 2)) = {1} := by decide
  have h2 : ({r : Fin 2 | 2 ≤ r.val} : Finset (Fin 2)) = ∅ := by decide
  exact ⟨by rw [tail, h1, sum_singleton], by rw [tail, h2, sum_empty]⟩

/-- **The stated dominance alternative is not sufficient for any decoder.** On the Mercedes frame two
different 2-sparse vectors both satisfy it and have the same encoding. -/
theorem stated_dominance_insufficient :
    ∃ z z' : Fin 3 → ℝ, ∃ σ σ' : Fin 2 → Fin 3,
      Function.Injective σ ∧ Function.Injective σ' ∧
      (∀ i, z i ≠ 0 ↔ ∃ t, σ t = i) ∧ (∀ i, z' i ≠ 0 ↔ ∃ t, σ' t = i) ∧
      StatedDominance (coherence merc) z σ ∧ StatedDominance (coherence merc) z' σ' ∧
      merc *ᵥ z = merc *ᵥ z' ∧ z ≠ z' ∧
      ∀ D : (Fin 2 → ℝ) → Fin 3 → ℝ, D (merc *ᵥ z) ≠ z ∨ D (merc *ᵥ z') ≠ z' := by
  have he : merc *ᵥ ![1, 9/10, 0] = merc *ᵥ ![1/10, 0, -9/10] := by
    funext i
    fin_cases i <;> simp [merc, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have hne : (![1, 9/10, 0] : Fin 3 → ℝ) ≠ ![1/10, 0, -9/10] := by
    intro h; have := congrFun h 0; norm_num at this
  refine ⟨![1, 9/10, 0], ![1/10, 0, -9/10], ![0, 1], ![2, 0], by decide, by decide, ?_, ?_, ?_, ?_,
    he, hne, fun D => ?_⟩
  · intro i; fin_cases i <;> simp [Fin.exists_fin_two]
  · intro i; fin_cases i <;> simp [Fin.exists_fin_two]
  · intro t
    rw [merc_coh]
    fin_cases t
    · simp only [Fin.zero_eta, zero_add, (tail_two _ _).1]; norm_num
    · simp only [Fin.mk_one, Nat.reduceAdd, (tail_two _ _).2]; norm_num
  · intro t
    rw [merc_coh]
    fin_cases t
    · simp only [Fin.zero_eta, zero_add, (tail_two _ _).1]; norm_num [abs_of_neg]
    · simp only [Fin.mk_one, Nat.reduceAdd, (tail_two _ _).2]; norm_num
  · by_contra h
    push Not at h
    exact hne (h.1.symm.trans ((congrArg D he).trans h.2))

/-- Four unit vectors in `ℝ³` with inner products `-1/3` (regular tetrahedron). -/
noncomputable def tetra : Matrix (Fin 3) (Fin 4) ℝ :=
  !![1/√3, 1/√3, -(1/√3), -(1/√3);
     1/√3, -(1/√3), 1/√3, -(1/√3);
     1/√3, -(1/√3), -(1/√3), 1/√3]

lemma tetra_gram (i j : Fin 4) : gram tetra i j = if i = j then 1 else -1/3 := by
  have h : (1/√(3:ℝ)) ^ 2 = 1/3 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  simp only [gram, tetra, Fin.sum_univ_three]
  generalize 1/√(3:ℝ) = k at h
  fin_cases i <;> fin_cases j <;> simp <;> linarith [h]

/-- **`(2s-1) μ < 1` cannot be relaxed to `≤`.** On the tetrahedron `3μ = 1` and two different 2-sparse
vectors share one encoding. -/
theorem uniform_condition_sharp :
    UnitCols tetra ∧ (2 * (2:ℝ) - 1) * coherence tetra = 1 ∧
      ∃ z z' : Fin 4 → ℝ, (supp z).card ≤ 2 ∧ (supp z').card ≤ 2 ∧ z ≠ z' ∧
        tetra *ᵥ z = tetra *ᵥ z' := by
  have hc : coherence tetra = 1/3 :=
    coherence_eq (by norm_num)
      (fun i j hij => by rw [tetra_gram]; simp only [hij, ite_false]; norm_num [abs_of_neg])
      (show (0 : Fin 4) ≠ 1 by decide)
  refine ⟨unit_of_gram fun i => by rw [tetra_gram]; simp, by rw [hc]; norm_num,
    ![1, 1, 0, 0], ![0, 0, -1, -1], ?_, ?_, ?_, ?_⟩
  · exact supp_le {0, 1} (by intro i hi; fin_cases i <;> simp at hi ⊢)
  · exact supp_le {2, 3} (by intro i hi; fin_cases i <;> simp at hi ⊢)
  · intro h; have := congrFun h 0; norm_num at this
  · funext i
    fin_cases i <;> simp [tetra, mulVec, dotProduct, Fin.sum_univ_four]

/-- Identity of size 36 plus one flat column `(-1/6, 1/6, …, 1/6)`. -/
noncomputable def flat36 : Matrix (Fin 36) (Fin 36 ⊕ Unit) ℝ := fun a =>
  Sum.elim (fun b => if a = b then 1 else 0) fun _ => if a = 0 then -1/6 else 1/6

/-- Three active entries `1 > 0.95 > 0.9`. -/
noncomputable def z36 : Fin 36 ⊕ Unit → ℝ :=
  Sum.elim (fun b => if b = 0 then 1 else if b = 1 then 19/20 else 0) fun _ => 9/10

lemma flat_g1 (b b' : Fin 36) : gram flat36 (.inl b) (.inl b') = if b = b' then 1 else 0 := by
  simp only [gram, flat36, Sum.elim_inl, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
lemma flat_g2 (b : Fin 36) (u : Unit) :
    gram flat36 (.inl b) (.inr u) = if b = 0 then -1/6 else 1/6 := by
  simp only [gram, flat36, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, sum_ite_eq',
    mem_univ, ite_true]
lemma flat_g3 (u u' : Unit) : gram flat36 (.inr u) (.inr u') = 1 := by
  have : ∀ a : Fin 36, (if a = 0 then (-1/6 : ℝ) else 1/6) * (if a = 0 then -1/6 else 1/6) = 1/36 := by
    intro a; split_ifs <;> norm_num
  simp only [gram, flat36, Sum.elim_inr, this]
  simp

/-- **"Each round finds the largest remaining entry" is false in general**, even under
`(2s-1) μ < 1`: here `s = 3`, `5μ ≤ 5/6`, and round one selects the second-largest entry. -/
theorem largest_first_false :
    Coherent flat36 3 ∧ (supp z36).card ≤ 3 ∧ (∀ i, i ≠ .inl 0 → |z36 i| < |z36 (.inl 0)|) ∧
      peelSupport flat36 (flat36 *ᵥ z36) 1 = {.inl 1} := by
  have hunit : UnitCols flat36 := unit_of_gram fun i => by
    rcases i with b | u
    · rw [flat_g1]; simp
    · exact flat_g3 u u
  have habs : ∀ b : Fin 36, |(if b = 0 then (-1/6 : ℝ) else 1/6)| = 1/6 := by
    intro b; split_ifs <;> norm_num [abs_of_neg]
  have hcoh : coherence flat36 ≤ 1/6 := by
    refine coherence_le (by norm_num) fun i j hij => ?_
    rcases i with b | u <;> rcases j with b' | u'
    · rw [flat_g1, ite_eq_right fun h => hij (by rw [h])]; norm_num
    · rw [flat_g2, habs]
    · rw [gram_comm, flat_g2, habs]
    · exact absurd rfl hij
  have hv1 : ∀ b, (flat36ᵀ *ᵥ (flat36 *ᵥ z36)) (.inl b) =
      (if b = 0 then 1 else if b = 1 then 19/20 else 0) + (if b = 0 then -1/6 else 1/6) * (9/10) := by
    intro b
    rw [proxy_eq, Fintype.sum_sum_type]
    simp only [flat_g1, flat_g2, z36, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul,
      sum_ite_eq, mem_univ, ite_true, univ_unique, sum_singleton]
  have hv2 : ∀ u, (flat36ᵀ *ᵥ (flat36 *ᵥ z36)) (.inr u) = 107/120 := by
    intro u
    rw [proxy_eq, Fintype.sum_sum_type]
    simp only [gram_comm flat36 (.inr u), flat_g2, flat_g3, z36, Sum.elim_inl, Sum.elim_inr]
    rw [← sum_subset (subset_univ ({0, 1} : Finset (Fin 36))), sum_pair (by decide)]
    · simp; norm_num
    · intro b _ hb
      simp only [mem_insert, mem_singleton, not_or] at hb
      simp [hb.1, hb.2]
  refine ⟨⟨hunit, by push_cast; linarith⟩, ?_, ?_, ?_⟩
  · refine (card_le_card (t := {.inl 0, .inl 1, .inr ()}) fun i hi => ?_).trans card_le_three
    rw [mem_supp] at hi
    rcases i with b | u
    · by_contra h
      simp only [mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false, not_or] at h
      exact hi (by simp [z36, h.1, h.2])
    · simp
  · intro i hi
    rcases i with b | u
    · have hb : b ≠ 0 := fun h => hi (by rw [h])
      simp only [z36, Sum.elim_inl, hb, ite_false, ite_true]
      split_ifs <;> norm_num
    · simp only [z36, Sum.elim_inr, Sum.elim_inl, ite_true]; norm_num
  · have hres : residual flat36 ∅ (flat36 *ᵥ z36) = flat36 *ᵥ z36 := by
      have : refit flat36 ∅ (flat36 *ᵥ z36) = 0 := funext fun i => refit_off (notMem_empty i)
      rw [residual, this, mulVec_zero, sub_zero]
    have htop : (flat36ᵀ *ᵥ (flat36 *ᵥ z36)) (.inl 1) = 11/10 := by
      rw [hv1]; simp; norm_num
    have hlt : ∀ i, i ≠ .inl 1 → |(flat36ᵀ *ᵥ (flat36 *ᵥ z36)) i| < 11/10 := by
      intro i hi
      rcases i with b | u
      · have hb : b ≠ 1 := fun h => hi (by rw [h])
        rw [hv1]
        by_cases h0 : b = 0
        · simp only [h0, ite_true]; norm_num [abs_of_pos]
        · simp only [h0, hb, ite_false]; norm_num [abs_of_pos]
      · rw [hv2]; norm_num [abs_of_pos]
    rw [peelSupport, peelSupport, hres, empty_union]
    ext i
    rw [mem_strongest, mem_singleton]
    constructor
    · rintro ⟨_, h⟩
      by_contra hne
      have h1 := h (.inl 1)
      rw [htop, abs_of_pos (by norm_num : (0:ℝ) < 11/10)] at h1
      exact absurd (hlt i hne) (not_lt.mpr h1)
    · rintro rfl
      rw [htop]
      refine ⟨by norm_num, fun j => ?_⟩
      rw [abs_of_pos (by norm_num : (0:ℝ) < 11/10)]
      by_cases hj : j = .inl 1
      · rw [hj, htop, abs_of_pos (by norm_num : (0:ℝ) < 11/10)]
      · exact (hlt j hj).le

/-- A frame in which the drowning inequality holds but one step still works. -/
noncomputable def lucky : Matrix (Fin 3) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 1, 0, 3/5; 0, 0, 1, 4/5]

/-- **`|z_tail| ≤ μ ∑|z_loud|` does not force one-step failure for every frame**; it does so when the
cross-talk is aligned (`oneStep_drowned`). -/
theorem drowning_not_universal :
    UnitCols lucky ∧ |(![10, 1, 0, 0] : Fin 4 → ℝ) 1| ≤
        coherence lucky * loud (![10, 1, 0, 0] : Fin 4 → ℝ) 1 ∧
      Isolates lucky (4/5) ![10, 1, 0, 0] := by
  have hu : UnitCols lucky := by
    intro i; fin_cases i <;> simp [lucky, Fin.sum_univ_three]
    norm_num
  have hc : 4/5 ≤ coherence lucky := by
    have h := abs_gram_le lucky (show (2 : Fin 4) ≠ 3 by decide)
    have : gram lucky 2 3 = 4/5 := by simp [gram, lucky, Fin.sum_univ_three]
    rwa [this, abs_of_pos (by norm_num)] at h
  have hl : loud (![10, 1, 0, 0] : Fin 4 → ℝ) 1 = 10 := by
    have h : loud (![10, 1, 0, 0] : Fin 4 → ℝ) 1 =
        ∑ i, |(![10, 1, 0, 0] : Fin 4 → ℝ) i| - |(![10, 1, 0, 0] : Fin 4 → ℝ) 1| := by
      rw [l1_split _ 1]; ring
    rw [h]; simp [Fin.sum_univ_four]
  refine ⟨hu, by rw [hl]; simp; linarith, fun i => ?_⟩
  fin_cases i <;>
    simp [oneStep, hard, lucky, mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_four]
  all_goals norm_num [abs_of_pos]

/-- **Equal Frobenius energy does not fix the SNR of a single input.** Here `K = 2`, both operators are
equal, and the ratio at `x = (1,1)` is `2`, not `1/(K-1) = 1`. -/
theorem snr_pointwise_false :
    let W : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ => !![1, 1; 0, 0]
    (∑ i, (W 0 *ᵥ ![1, 1]) i ^ 2) / avg (sqErr W 0 ![1, 1]) = 2 := by
  intro W
  have he : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [rademacher_variance, noise, he, sum_singleton]
  simp [W, Fin.sum_univ_two, mulVec, dotProduct]
  norm_num

end Corrections

/-! ## 14. Operator witness -/
section OperatorWitness

/-- A dense pair. -/
noncomputable def wDense : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![!![1, 2; 3, 4], !![5, 6; 7, 8]]

/-- A sparse pair: the wanted operator is ten times quieter than the other, and their output
directions are not orthogonal. -/
noncomputable def wSparse : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![!![7/25, 0; 24/25, 0], !![0, 10; 0, 0]]

lemma erase0 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide

lemma sparse_owned : ∀ (k i j : Fin 2), id j ≠ k → wSparse k i j = 0 := by
  intro k i j h; fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [wSparse] at h ⊢

lemma sgn_cases (u : ℤˣ) : sgn u = 1 ∨ sgn u = -1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h, sgn]

lemma sparse_coh (c : Signs 2 2) : coherence (normCols (superpose wSparse c)) ≤ 7/25 := by
  have hS : ∀ i j, superpose wSparse c i j = wSparse j i j * sgn (c j j) := fun i j =>
    superpose_owned (own := id) sparse_owned c i j
  have h10 : √(100:ℝ) = 10 := by
    rw [show (100:ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have key : gram (normCols (superpose wSparse c)) 0 1 = 7/25 * (sgn (c 0 0) * sgn (c 1 1)) := by
    have n0 : ∑ a, superpose wSparse c a 0 ^ 2 = 1 := by
      simp only [hS, mul_pow, sgn_sq, Fin.sum_univ_two]; norm_num [wSparse]
    have n1 : ∑ a, superpose wSparse c a 1 ^ 2 = 100 := by
      simp only [hS, mul_pow, sgn_sq, Fin.sum_univ_two]; norm_num [wSparse]
    simp only [gram, normCols, n0, n1, h10, Real.sqrt_one]
    simp only [hS, Fin.sum_univ_two]
    simp [wSparse]; ring
  have habs : |gram (normCols (superpose wSparse c)) 0 1| ≤ 7/25 := by
    rw [key]
    rcases sgn_cases (c 0 0) with h | h <;> rcases sgn_cases (c 1 1) with h' | h' <;>
      rw [h, h'] <;> norm_num [abs_of_neg, abs_of_pos]
  refine coherence_le (by norm_num) fun i j hij => ?_
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact habs
  · rw [gram_comm]; exact habs
  · exact absurd rfl hij

/-- **Witness 3.** `K = 2`, `2 × 2` operators, one `2 × 2` matrix `S`.
* dense pair: the mean over all 16 sign assignments is exactly `W_1 x = (3, 7)`, the variance exactly
  `174`;
* sparse pair: mean `W_1 x = (7/25, 24/25)`, variance `100` against signal energy `1`; for every sign
  assignment no threshold on the raw readout gives `W_1 x`, while two rounds of peeling on the columns of
  `S` give it with zero error. -/
theorem witness_operator :
    ((fun i => avg fun c => (superpose wDense c *ᵥ bindVec (c 0) ![1, 1]) i) = ![3, 7]) ∧
    avg (sqErr wDense 0 ![1, 1]) = 174 ∧
    ((fun i => avg fun c => (superpose wSparse c *ᵥ bindVec (c 0) ![1, 1]) i) = ![7/25, 24/25]) ∧
    avg (sqErr wSparse 0 ![1, 1]) = 100 ∧
    ∀ c : Signs 2 2,
      (∀ τ, (fun i => hard τ ((superpose wSparse c *ᵥ bindVec (c 0) ![1, 1]) i)) ≠
        wSparse 0 *ᵥ ![1, 1]) ∧
      opDecode (superpose wSparse c) id 0 (superpose wSparse c *ᵥ bindVec (c 0) ![1, 1]) 2 =
        wSparse 0 *ᵥ ![1, 1] := by
  have hx : wSparse 0 *ᵥ ![1, 1] = ![7/25, 24/25] := by
    funext i; fin_cases i <;> simp [wSparse, mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_, fun c => ⟨fun τ h => ?_, ?_⟩⟩
  · rw [rademacher_unbiased]
    funext i; fin_cases i <;> simp [wDense, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · rw [rademacher_variance, noise, erase0, sum_singleton]
    simp [wDense, Fin.sum_univ_two]; norm_num
  · rw [rademacher_unbiased, hx]
  · rw [rademacher_variance, noise, erase0, sum_singleton]
    simp [wSparse, Fin.sum_univ_two]; norm_num
  · have h0 := congrFun h 0
    rw [readout_eq, hx] at h0
    have hcr : cross wSparse 0 ![1, 1] c 0 = 10 * (sgn (c 1 1) * sgn (c 0 1)) := by
      rw [cross, erase0, sum_product, sum_singleton]
      simp [wSparse, chi, Fin.sum_univ_two]
    rw [hcr] at h0
    unfold hard at h0
    rcases sgn_cases (c 1 1) with h1 | h1 <;> rcases sgn_cases (c 0 1) with h2 | h2 <;>
      rw [h1, h2] at h0 <;> split_ifs at h0 <;> norm_num at h0
  · refine column_escape (s := 2) 0 ![1, 1] sparse_owned ?_ c ?_ ?_
    · intro j; fin_cases j
      · exact ⟨0, by norm_num [wSparse]⟩
      · exact ⟨0, by norm_num [wSparse]⟩
    · have := sparse_coh c; push_cast; linarith
    · exact (card_le_univ _).trans (by simp)

end OperatorWitness


/-! ## 15. Combined statement -/

/-- Everything in one statement. Part A: Welch, one-step limit, exact peeling, ordered peeling.
Part B: Rademacher law, SNR, sparse escape, capacity. Part C: the three witnesses. -/
theorem superposition_main :
    -- A1. Welch bound, and the orthogonal ceiling it implies
    (∀ (d N : ℕ) (Φ : Matrix (Fin d) (Fin N) ℝ), UnitCols Φ → d < N →
      √(((N : ℝ) - d) / (d * (N - 1))) ≤ coherence Φ) ∧
    (∀ (d N : ℕ) (Φ : Matrix (Fin d) (Fin N) ℝ), UnitCols Φ → coherence Φ = 0 → N ≤ d) ∧
    -- A2. One step: exact limit under aligned cross-talk; a drowned tail defeats every threshold
    (∀ (d N : ℕ) (Φ : Matrix (Fin d) (Fin N) ℝ) (z : Fin N → ℝ) (m j : Fin N), UnitCols Φ →
      Aligned Φ z m j →
      ((∀ i, z i ≠ 0 → |z m| ≤ |z i|) →
        ((∃ τ, Isolates Φ τ z) ↔ 2 * coherence Φ * loud z m < (1 - coherence Φ) * |z m|)) ∧
      (|z m| ≤ coherence Φ * loud z m →
        z m * (Φᵀ *ᵥ (Φ *ᵥ z)) m ≤ 0 ∧ ∀ τ, ¬ Isolates Φ τ z)) ∧
    -- A2. Exact recovery in at most `s` rounds, at any dynamic range, from `y = Φ z` alone
    (∀ (d N s : ℕ) (Φ : Matrix (Fin d) (Fin N) ℝ), UnitCols Φ →
      (2 * (s : ℝ) - 1) * coherence Φ < 1 →
      ∀ z : Fin N → ℝ, (supp z).card ≤ s → ∀ T, s ≤ T → peel Φ (Φ *ᵥ z) T = z) ∧
    -- A2. Each round selects active, new coordinates of at least `(1-2(s-1)μ)` times the largest left
    (∀ (d N s : ℕ) (Φ : Matrix (Fin d) (Fin N) ℝ), Coherent Φ s →
      ∀ z : Fin N → ℝ, (supp z).card ≤ s → ∀ t,
        ∀ i ∈ strongest (Φᵀ *ᵥ residual Φ (peelSupport Φ (Φ *ᵥ z) t) (Φ *ᵥ z)),
          i ∈ supp z ∧ i ∉ peelSupport Φ (Φ *ᵥ z) t ∧
          ∀ k ∉ peelSupport Φ (Φ *ᵥ z) t,
            (1 - 2 * ((s : ℝ) - 1) * coherence Φ) * |z k| ≤ |z i|) ∧
    -- A2. Corrected dominance: rounds follow the order of the ordering `σ` exactly
    (∀ (d N s : ℕ) (Φ : Matrix (Fin d) (Fin N) ℝ) (z : Fin N → ℝ) (σ : Fin s → Fin N), UnitCols Φ →
      (s : ℝ) * coherence Φ < 1 → Function.Injective σ → (∀ i, z i ≠ 0 ↔ ∃ t, σ t = i) →
      Dominant (coherence Φ) z σ →
      (∀ t ≤ s, peelSupport Φ (Φ *ᵥ z) t = ({r : Fin s | r.val < t} : Finset (Fin s)).image σ) ∧
        peel Φ (Φ *ᵥ z) s = z) ∧
    -- B1. Exact unbiasedness and variance over all `2^(K n)` sign assignments
    (∀ (K m n : ℕ) (W : Fin K → Matrix (Fin m) (Fin n) ℝ) (l : Fin K) (x : Fin n → ℝ),
      ((fun i => avg fun c => (superpose W c *ᵥ bindVec (c l) x) i) = W l *ᵥ x) ∧
      avg (fun c => ∑ i, ((superpose W c *ᵥ bindVec (c l) x) i - (W l *ᵥ x) i) ^ 2) =
        ∑ k ∈ univ.erase l, ∑ j, (∑ i, W k i j ^ 2) * x j ^ 2) ∧
    -- B1. SNR `1/(K-1)` for equal energies and isotropic inputs
    (∀ (K m n M : ℕ) (W : Fin K → Matrix (Fin m) (Fin n) ℝ) (l : Fin K)
      (X : Matrix (Fin n) (Fin M) ℝ) (α E : ℝ), 0 < α → 0 < E →
      X * Xᵀ = α • (1 : Matrix (Fin n) (Fin n) ℝ) → (∀ k, frobSq (W k) = E) → 2 ≤ K →
      (∑ t, ∑ i, (W l *ᵥ fun j => X j t) i ^ 2) / (∑ t, avg (sqErr W l fun j => X j t))
        = 1 / ((K : ℝ) - 1)) ∧
    -- B2. Sparse escape, using only the superposed matrix `S`
    (∀ (K m n s : ℕ) (W : Fin K → Matrix (Fin m) (Fin n) ℝ) (own : Fin n → Fin K) (l : Fin K)
      (x : Fin n → ℝ) (c : Signs K n), (∀ k i j, own j ≠ k → W k i j = 0) →
      (∀ j, ∃ i, W (own j) i j ≠ 0) →
      (2 * (s : ℝ) - 1) * coherence (normCols (superpose W c)) < 1 → (supp x).card ≤ s →
      opDecode (superpose W c) own l (superpose W c *ᵥ bindVec (c l) x) s = W l *ᵥ x) ∧
    -- B2. Sparse escape, dictionary form: `W_k = Φ Z_k`, atom `i` owned by operator `own i`
    (∀ (K m n N s : ℕ) (Φ : Matrix (Fin m) (Fin N) ℝ) (own : Fin N → Fin K)
      (Z : Fin K → Matrix (Fin N) (Fin n) ℝ) (l : Fin K) (x : Fin n → ℝ) (c : Signs K n),
      Coherent Φ s → (∀ k i j, own i ≠ k → Z k i j = 0) →
      (supp fun i => ∑ j, |Z (own i) i j * x j|).card ≤ s →
      (Φ *ᵥ fun i => if own i = l then
        peel Φ (superpose (fun k => Φ * Z k) c *ᵥ bindVec (c l) x) s i else 0) = (Φ * Z l) *ᵥ x) ∧
    -- B2. Capacity, necessary side
    (∀ (d N s : ℕ) (Φ : Matrix (Fin d) (Fin N) ℝ), Coherent Φ s → 1 ≤ s → d < N →
      (N : ℝ) * ((2 * (s : ℝ) - 1) ^ 2 - d) < d * ((2 * (s : ℝ) - 1) ^ 2 - 1)) ∧
    (∀ (d N s : ℕ) (Φ : Matrix (Fin d) (Fin N) ℝ), Coherent Φ s → 1 ≤ s → 0 < N → 100 * d ≤ N →
      99 * (2 * (s : ℝ) - 1) ^ 2 + 1 < 100 * d) ∧
    -- B2. Capacity, sufficient side: explicit and exponential
    (∀ (p r s : ℕ), p.Prime → (2 * (s : ℝ) - 1) * r < p →
      ∃ Φ : Matrix (Fin (p ^ 2)) (Fin (p ^ (r + 1))) ℝ, Coherent Φ s ∧
        ∀ z, (supp z).card ≤ s → ∀ T, s ≤ T → peel Φ (Φ *ᵥ z) T = z) ∧
    (∀ (d N s : ℕ), 0 < d → 1 ≤ s →
      (N : ℝ) * (N - 1) < Real.exp (d / (2 * (2 * (s : ℝ) - 1) ^ 2)) →
      ∃ Φ : Matrix (Fin d) (Fin N) ℝ, Coherent Φ s ∧
        ∀ z, (supp z).card ≤ s → ∀ T, s ≤ T → peel Φ (Φ *ᵥ z) T = z) ∧
    (∃ Φ : Matrix (Fin 10201) (Fin 1030301) ℝ, Coherent Φ 25 ∧
      ∀ z, (supp z).card ≤ 25 → ∀ T, 25 ≤ T → peel Φ (Φ *ᵥ z) T = z) ∧
    -- C1. `N > d` frames meeting the Welch bound, all 1-sparse vectors exact
    (UnitCols merc ∧ coherence merc = 1/2 ∧ coherence merc = √(((3:ℝ) - 2) / (2 * (3 - 1))) ∧
      ∀ z, (supp z).card ≤ 1 → peel merc (merc *ᵥ z) 1 = z) ∧
    (UnitCols ico ∧ coherence ico = 1/√5 ∧ coherence ico = √(((6:ℝ) - 3) / (3 * (6 - 1))) ∧
      ∀ z, (supp z).card ≤ 1 → peel ico (ico *ᵥ z) 1 = z) ∧
    -- C2. `z = (10,1,0,0,0)` through `simp5 : ℝ⁵ → ℝ⁴`: one step fails, two rounds are exact
    ((simp5ᵀ *ᵥ (simp5 *ᵥ zLoud)) 1 = -3/2 ∧ (∀ τ, ¬ Isolates simp5 τ zLoud) ∧
      peelSupport simp5 (simp5 *ᵥ zLoud) 1 = {0} ∧ peel simp5 (simp5 *ᵥ zLoud) 2 = zLoud) ∧
    -- C3. Two `2 × 2` operators in one `2 × 2` matrix
    (avg (sqErr wDense 0 ![1, 1]) = 174 ∧ avg (sqErr wSparse 0 ![1, 1]) = 100 ∧
      ∀ c : Signs 2 2,
        (∀ τ, (fun i => hard τ ((superpose wSparse c *ᵥ bindVec (c 0) ![1, 1]) i)) ≠
          wSparse 0 *ᵥ ![1, 1]) ∧
        opDecode (superpose wSparse c) id 0 (superpose wSparse c *ᵥ bindVec (c 0) ![1, 1]) 2 =
          wSparse 0 *ᵥ ![1, 1]) := by
  refine ⟨fun d N Φ h hN => ?_, fun d N Φ h h0 => ?_, fun d N Φ z m j h ha => ⟨oneStep_iff h ha,
    fun hd => ⟨(oneStep_drowned h ha hd).1, (oneStep_drowned h ha hd).2.2⟩⟩,
    fun d N s Φ h hc z hz T hT => (Coherent.mk h hc).peel_exact hz (hz.trans hT),
    fun d N s Φ h z hz t i hi => h.round hz (h.invariant hz t).1 hi,
    fun d N s Φ z σ h hs hσ hr hd => peel_ordered h hs σ hσ hr hd,
    fun K m n W l x => ⟨rademacher_unbiased W l x, rademacher_variance W l x⟩,
    fun K m n M W l X α E hα hE hX hW hK => snr_exact W l X hα hE hX hW hK,
    fun K m n s W own l x c hW hne hcoh hx => column_escape l x hW hne c hcoh hx,
    fun K m n N s Φ own Z l x c h hZ hs => operator_escape l x h own Z hZ hs c,
    fun d N s Φ h hs hN => ?_, fun d N s Φ h hs hN h100 => hundredfold_necessary h hs hN h100,
    fun p r s hp h => ?_, fun d N s hd hs hN => exponential_packing hd hs hN, hundredfold_concrete,
    witness_mercedes, witness_icosahedron, ?_, ?_⟩
  · simpa using welch_bound h (by simpa using hN)
  · simpa using orthogonal_ceiling h h0
  · simpa using capacity_welch h hs (by simpa using hN)
  · have : Fact p.Prime := ⟨hp⟩
    exact explicit_packing r s h
  · obtain ⟨_, _, _, h1, _, h2, h3, _, _, h4⟩ := witness_drowned_tail
    exact ⟨h1, h2, h3, h4⟩
  · obtain ⟨_, h1, _, h2, h3⟩ := witness_operator
    exact ⟨h1, h2, h3⟩


/-! ## 16. Limit 1: noise and finite precision -/
section Noise
variable {δ ι : Type*} [Fintype δ] [Fintype ι] [DecidableEq ι]

/-- Any implementation of the decoder on input `y`. `fit S` are the coefficients it computes on `S`,
`resp S` the responses it computes for the residual. The normal equations and the responses may be off
by at most `κ`; nothing else is assumed about the arithmetic. -/
structure Impl (Φ : Matrix δ ι ℝ) (y : δ → ℝ) (s : ℕ) (κ : ℝ) where
  fit : Finset ι → ι → ℝ
  resp : Finset ι → ι → ℝ
  fit_off : ∀ S, ∀ i ∉ S, fit S i = 0
  fit_ok : ∀ S, S.card ≤ s → ∀ i ∈ S, |(Φᵀ *ᵥ (y - Φ *ᵥ fit S)) i| ≤ κ
  resp_ok : ∀ S, S.card ≤ s → ∀ i, |resp S i - (Φᵀ *ᵥ (y - Φ *ᵥ fit S)) i| ≤ κ

/-- Exact arithmetic is an implementation with `κ = 0`. -/
noncomputable def exactImpl {Φ : Matrix δ ι ℝ} {s : ℕ} (h : Coherent Φ s) (y : δ → ℝ) :
    Impl Φ y s 0 where
  fit S := refit Φ S y
  resp S := Φᵀ *ᵥ residual Φ S y
  fit_off _ _ hi := refit_off hi
  fit_ok S hS i hi := by
    have := residual_orth (h.gram_unit hS) y hi
    rw [residual] at this
    rw [this, abs_zero]
  resp_ok S _ i := by rw [residual, sub_self, abs_zero]

open Classical in
/-- Unselected coordinates with the strongest response, provided it exceeds the threshold `τ`. -/
noncomputable def pick (v : ι → ℝ) (S : Finset ι) (τ : ℝ) : Finset ι :=
  {i | i ∉ S ∧ τ < |v i| ∧ ∀ j ∉ S, |v j| ≤ |v i|}

variable {Φ : Matrix δ ι ℝ} {y : δ → ℝ} {s : ℕ} {κ ε : ℝ} {z : ι → ℝ}

/-- Support after `t` rounds. The decoder stops by itself once no response exceeds `τ`. -/
noncomputable def Impl.support (A : Impl Φ y s κ) (τ : ℝ) : ℕ → Finset ι
  | 0 => ∅
  | t + 1 => A.support τ t ∪ pick (A.resp (A.support τ t)) (A.support τ t) τ

/-- Output after `T` rounds. -/
noncomputable def Impl.decode (A : Impl Φ y s κ) (τ : ℝ) (T : ℕ) : ι → ℝ := A.fit (A.support τ T)

lemma mem_pick {v : ι → ℝ} {S : Finset ι} {τ : ℝ} {i : ι} :
    i ∈ pick v S τ ↔ i ∉ S ∧ τ < |v i| ∧ ∀ j ∉ S, |v j| ≤ |v i| := by simp [pick]

lemma pick_empty {v : ι → ℝ} {S : Finset ι} {τ : ℝ} (h : pick v S τ = ∅) : ∀ i ∉ S, |v i| ≤ τ := by
  intro i hi
  by_contra hlt
  push Not at hlt
  obtain ⟨m, hm, hmax⟩ := exists_max_image Sᶜ (fun j => |v j|) ⟨i, mem_compl.mpr hi⟩
  have : m ∈ pick v S τ := mem_pick.mpr ⟨mem_compl.mp hm, hlt.trans_le (hmax i (mem_compl.mpr hi)),
    fun j hj => hmax j (mem_compl.mpr hj)⟩
  rw [h] at this
  exact notMem_empty _ this

/-- `1 - (2s-1) μ`, the margin of the frame. -/
noncomputable def margin (Φ : Matrix δ ι ℝ) (s : ℕ) : ℝ := 1 - (2 * (s : ℝ) - 1) * coherence Φ

lemma Coherent.margin_pos (h : Coherent Φ s) : 0 < margin Φ s := sub_pos.mpr h.coh

/-- Stopping threshold for total error level `E`. -/
noncomputable def stopAt (Φ : Matrix δ ι ℝ) (s : ℕ) (E : ℝ) : ℝ := (1 + coherence Φ) * E / margin Φ s

/-- One round with every quantity known only up to `E`. -/
lemma Coherent.noisy_round (h : Coherent Φ s) {P S : Finset ι} (hP : P.card ≤ s) {w v : ι → ℝ}
    (hw : ∀ i ∉ P, w i = 0) {E : ℝ} (hE : 0 ≤ E)
    (hS : ∀ i ∈ S, |(Φᵀ *ᵥ (Φ *ᵥ w)) i| ≤ E) (hv : ∀ i, |v i - (Φᵀ *ᵥ (Φ *ᵥ w)) i| ≤ E) :
    (∀ i ∈ pick v S (stopAt Φ s E), i ∈ P) ∧
    (pick v S (stopAt Φ s E) = ∅ → ∀ i, |w i| ≤ 2 * E / margin Φ s) ∧
    (S = P → ∀ i, |w i| ≤ E / (1 - ((s : ℝ) - 1) * coherence Φ)) := by
  set q := Φᵀ *ᵥ (Φ *ᵥ w) with hq
  have hμ := coherence_nonneg Φ
  have hB := h.margin_pos
  have hs : (P.card : ℝ) ≤ s := by exact_mod_cast hP
  have hsμ : 0 ≤ (s : ℝ) * coherence Φ := mul_nonneg (Nat.cast_nonneg s) hμ
  set B := margin Φ s with hBdef
  have hAB : 1 - ((s : ℝ) - 1) * coherence Φ = B + s * coherence Φ := by rw [hBdef, margin]; ring
  have hA1 : 1 + coherence Φ = B + 2 * (s * coherence Φ) := by rw [hBdef, margin]; ring
  rw [hAB]
  set c := (s : ℝ) * coherence Φ with hc
  have hA : 0 < B + c := by linarith
  by_cases hι : Nonempty ι
  swap
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    exact ⟨fun i => (this.false i).elim, fun _ i => (this.false i).elim, fun _ i => (this.false i).elim⟩
  obtain ⟨m, hm⟩ := Finite.exists_max fun j => |w j|
  have hM := abs_nonneg (w m)
  have hl1 : ∑ j, |w j| ≤ s * |w m| := (l1_le hw hm).trans (by gcongr)
  -- response at the largest error
  have hqm : |w m| * (B + c) ≤ |q m| := by
    have h1 := proxy_bound h.unit w m
    have h2 : coherence Φ * ((∑ j, |w j|) - |w m|) ≤ coherence Φ * ((s - 1) * |w m|) :=
      mul_le_mul_of_nonneg_left (by linarith) hμ
    have h3 := abs_sub_abs_le_abs_sub (w m) (q m)
    rw [abs_sub_comm] at h3
    have h4 : |w m| - coherence Φ * ((s - 1) * |w m|) ≤ |q m| := by linarith
    rw [← hAB]; linarith
  have hin : ∀ j ∉ P, |q j| ≤ c * |w m| := by
    intro j hj
    have h1 := proxy_bound h.unit w j
    rw [hw j hj, sub_zero, abs_zero, sub_zero] at h1
    calc |q j| ≤ _ := h1
      _ ≤ coherence Φ * (s * |w m|) := mul_le_mul_of_nonneg_left hl1 hμ
      _ = _ := by rw [hc]; ring
  have hvq : ∀ i, |v i| ≤ |q i| + E := fun i => by
    have := abs_sub_abs_le_abs_sub (v i) (q i); linarith [hv i]
  have hqv : ∀ i, |q i| ≤ |v i| + E := fun i => by
    have := abs_sub_abs_le_abs_sub (q i) (v i)
    rw [abs_sub_comm] at this; linarith [hv i]
  have hmS : m ∈ S → |w m| * B ≤ E := fun hmS => by
    have := hqm.trans (hS m hmS)
    nlinarith [mul_nonneg hM hsμ]
  refine ⟨fun i hi => ?_, fun hempty i => ?_, fun hSP i => ?_⟩
  · obtain ⟨hiS, hiτ, hmax⟩ := mem_pick.mp hi
    by_contra hiP
    have h1 := (hvq i).trans (add_le_add_left (hin i hiP) E)
    rw [stopAt, div_lt_iff₀ hB, hA1] at hiτ
    have hMB : |w m| * B ≤ 2 * E := by
      by_cases hmS' : m ∈ S
      · linarith [hmS hmS']
      · have h2 := hqm.trans (hqv m)
        have h3 := hmax m hmS'
        nlinarith
    have h4 : |v i| * B ≤ (c * |w m| + E) * B := mul_le_mul_of_nonneg_right h1 hB.le
    have h5 : c * (|w m| * B) ≤ c * (2 * E) := mul_le_mul_of_nonneg_left hMB hsμ
    linarith
  · refine (hm i).trans ?_
    rw [le_div_iff₀ hB]
    by_cases hmS' : m ∈ S
    · linarith [hmS hmS']
    · have h2 := hqm.trans (hqv m)
      have h3 := pick_empty hempty m hmS'
      rw [stopAt, le_div_iff₀ hB, hA1] at h3
      have h4 : |w m| * (B + c) * B ≤ (|v m| + E) * B := mul_le_mul_of_nonneg_right h2 hB.le
      have h5 : (|w m| * B) * (B + c) ≤ (2 * E) * (B + c) := by linarith
      exact le_of_mul_le_mul_right h5 hA
  · refine (hm i).trans ?_
    rw [le_div_iff₀ hA]
    by_cases hmP : m ∈ P
    · exact hqm.trans (hS m (hSP ▸ hmP))
    · rw [hw m hmP, abs_zero, zero_mul]; exact hE

/-- **Stability.** `y = Φ z + e` with `|⟨φ_i, e⟩| ≤ ε`, arithmetic error at most `κ`, `(2s-1) μ < 1`.
After `s` rounds the decoder has selected no wrong atom, and every coefficient is within
`2(ε+κ)/(1-(2s-1)μ)`. No lower bound on the entries of `z` is needed. -/
theorem Impl.stable (A : Impl Φ y s κ) (h : Coherent Φ s) (hz : (supp z).card ≤ s) {e : δ → ℝ}
    (hy : y = Φ *ᵥ z + e) (hε : ∀ i, |(Φᵀ *ᵥ e) i| ≤ ε) {T : ℕ} (hT : s ≤ T) :
    A.support (stopAt Φ s (ε + κ)) T ⊆ supp z ∧
      (∀ i, |A.decode (stopAt Φ s (ε + κ)) T i - z i| ≤ 2 * (ε + κ) / margin Φ s) ∧
      (A.support (stopAt Φ s (ε + κ)) T = supp z →
        ∀ i, |A.decode (stopAt Φ s (ε + κ)) T i - z i| ≤
          (ε + κ) / (1 - ((s : ℝ) - 1) * coherence Φ)) := by
  by_cases hι : Nonempty ι
  swap
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    exact ⟨fun i => (this.false i).elim, fun i => (this.false i).elim, fun _ i => (this.false i).elim⟩
  obtain ⟨i0⟩ := hι
  have hκ : 0 ≤ κ := (abs_nonneg _).trans (A.resp_ok ∅ (by simp) i0)
  have hE : 0 ≤ ε + κ := add_nonneg ((abs_nonneg _).trans (hε i0)) hκ
  set τ := stopAt Φ s (ε + κ) with hτ
  -- the round lemma applied to a correct partial support
  have key : ∀ S ⊆ supp z,
      (∀ i ∈ pick (A.resp S) S τ, i ∈ supp z) ∧
      (pick (A.resp S) S τ = ∅ → ∀ i, |A.fit S i - z i| ≤ 2 * (ε + κ) / margin Φ s) ∧
      (S = supp z → ∀ i, |A.fit S i - z i| ≤ (ε + κ) / (1 - ((s : ℝ) - 1) * coherence Φ)) := by
    intro S hS
    have hcard := (card_le_card hS).trans hz
    have hw : ∀ i ∉ supp z, (z - A.fit S) i = 0 := fun i hi => by
      rw [Pi.sub_apply, not_mem_supp.mp hi, A.fit_off S i fun h => hi (hS h), sub_zero]
    have hres' : ∀ u : ι → ℝ, Φᵀ *ᵥ (y - Φ *ᵥ u) = Φᵀ *ᵥ (Φ *ᵥ (z - u)) + Φᵀ *ᵥ e := fun u => by
      rw [hy, ← mulVec_add, mulVec_sub Φ z u]; congr 1; abel
    have hres := hres' (A.fit S)
    have h1 : ∀ i ∈ S, |(Φᵀ *ᵥ (Φ *ᵥ (z - A.fit S))) i| ≤ ε + κ := fun i hi => by
      have a1 := A.fit_ok S hcard i hi
      rw [hres, Pi.add_apply] at a1
      have := abs_sub_abs_le_abs_sub ((Φᵀ *ᵥ (Φ *ᵥ (z - A.fit S))) i) (-(Φᵀ *ᵥ e) i)
      rw [sub_neg_eq_add, abs_neg] at this
      linarith [hε i]
    have h2 : ∀ i, |A.resp S i - (Φᵀ *ᵥ (Φ *ᵥ (z - A.fit S))) i| ≤ ε + κ := fun i => by
      have a1 := A.resp_ok S hcard i
      rw [hres, Pi.add_apply] at a1
      calc _ = |(A.resp S i - ((Φᵀ *ᵥ (Φ *ᵥ (z - A.fit S))) i + (Φᵀ *ᵥ e) i)) + (Φᵀ *ᵥ e) i| := by
            congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ ε + κ := by linarith [hε i]
    obtain ⟨a, b, c⟩ := h.noisy_round hz hw hE h1 h2
    refine ⟨a, fun h i => ?_, fun h i => ?_⟩
    · rw [abs_sub_comm]; exact b h i
    · rw [abs_sub_comm]; exact c h i
  have inv : ∀ t, A.support τ t ⊆ supp z ∧ (t ≤ (A.support τ t).card ∨
      pick (A.resp (A.support τ t)) (A.support τ t) τ = ∅) := by
    intro t
    induction t with
    | zero => exact ⟨by simp [Impl.support], Or.inl (Nat.zero_le _)⟩
    | succ t ih =>
      obtain ⟨hS, hp⟩ := ih
      have hstep : A.support τ (t + 1) =
          A.support τ t ∪ pick (A.resp (A.support τ t)) (A.support τ t) τ := rfl
      refine ⟨by rw [hstep]; exact union_subset hS (key _ hS).1, ?_⟩
      by_cases he : pick (A.resp (A.support τ t)) (A.support τ t) τ = ∅
      · right; rw [hstep, he, union_empty]; exact he
      · left
        have hc := hp.resolve_right he
        obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.mp he
        have : (A.support τ t).card < (A.support τ (t + 1)).card := by
          rw [hstep]
          exact card_lt_card ⟨subset_union_left, fun hc =>
            (mem_pick.mp hi).1 (hc (mem_union_right _ hi))⟩
        omega
  obtain ⟨hS, hp⟩ := inv T
  obtain ⟨_, k2, k3⟩ := key _ hS
  refine ⟨hS, ?_, k3⟩
  rcases hp with hp | hp
  · have heq : A.support τ T = supp z := eq_of_subset_of_card_le hS (hz.trans (hT.trans hp))
    intro i
    refine (k3 heq i).trans ?_
    have hB := h.margin_pos
    have hsμ : 0 ≤ (s : ℝ) * coherence Φ := mul_nonneg (Nat.cast_nonneg s) (coherence_nonneg Φ)
    have hAB : 1 - ((s : ℝ) - 1) * coherence Φ = margin Φ s + s * coherence Φ := by
      rw [margin]; ring
    rw [hAB]
    calc (ε + κ) / (margin Φ s + s * coherence Φ) ≤ (ε + κ) / margin Φ s := by gcongr; linarith
      _ ≤ 2 * (ε + κ) / margin Φ s := by gcongr; linarith
  · exact k2 hp

/-- Every entry above the error bound is found; if all are, the support is exact and the error drops to
`(ε+κ)/(1-(s-1)μ)`. -/
theorem Impl.finds_all (A : Impl Φ y s κ) (h : Coherent Φ s) (hz : (supp z).card ≤ s) {e : δ → ℝ}
    (hy : y = Φ *ᵥ z + e) (hε : ∀ i, |(Φᵀ *ᵥ e) i| ≤ ε) {T : ℕ} (hT : s ≤ T)
    (hbig : ∀ i, z i ≠ 0 → 2 * (ε + κ) / margin Φ s < |z i|) :
    A.support (stopAt Φ s (ε + κ)) T = supp z ∧
      ∀ i, |A.decode (stopAt Φ s (ε + κ)) T i - z i| ≤
        (ε + κ) / (1 - ((s : ℝ) - 1) * coherence Φ) := by
  obtain ⟨h1, h2, h3⟩ := A.stable h hz hy hε hT
  have heq : A.support (stopAt Φ s (ε + κ)) T = supp z := by
    refine subset_antisymm h1 fun i hi => ?_
    by_contra hiS
    have := h2 i
    rw [Impl.decode, A.fit_off _ i hiS, zero_sub, abs_neg] at this
    exact absurd (hbig i (mem_supp.mp hi)) (not_lt.mpr this)
  exact ⟨heq, h3 heq⟩

/-- **Zero error is restored for quantised coefficients.** If every entry of `z` is a multiple of `q`
and `4(ε+κ) < q (1-(2s-1)μ)`, rounding the output to the grid returns `z` exactly, despite the noise and
the inexact arithmetic. -/
theorem Impl.grid_exact (A : Impl Φ y s κ) (h : Coherent Φ s) (hz : (supp z).card ≤ s) {e : δ → ℝ}
    (hy : y = Φ *ᵥ z + e) (hε : ∀ i, |(Φᵀ *ᵥ e) i| ≤ ε) {T : ℕ} (hT : s ≤ T) {q : ℝ} (hq : 0 < q)
    (k : ι → ℤ) (hk : ∀ i, z i = q * k i) (hsmall : 4 * (ε + κ) < q * margin Φ s) :
    ∀ i, q * round (A.decode (stopAt Φ s (ε + κ)) T i / q) = z i := by
  intro i
  have h2 := (A.stable h hz hy hε hT).2.1 i
  set r := A.decode (stopAt Φ s (ε + κ)) T i
  have hB := h.margin_pos
  have h3 : 2 * (ε + κ) / margin Φ s < q / 2 := by
    rw [div_lt_iff₀ hB]; linarith
  have h4 : |r / q - k i| < 1 / 2 := by
    have : r / q - k i = (r - z i) / q := by rw [hk i]; field_simp
    rw [this, abs_div, abs_of_pos hq, div_lt_iff₀ hq]
    linarith
  have h5 : round (r / q) = k i := by
    rw [round_eq_iff]
    have := abs_lt.mp h4
    constructor <;> linarith [this.1, this.2]
  rw [h5, hk i]

/-! ### Where the noise comes from -/

/-- Storing `y` in finite words: entrywise error `Δ` gives `ε ≤ √d Δ`. -/
theorem word_noise (h : UnitCols Φ) {e : δ → ℝ} {Δ : ℝ} (hΔ : ∀ a, |e a| ≤ Δ) (i : ι) :
    |(Φᵀ *ᵥ e) i| ≤ √(Fintype.card δ : ℝ) * Δ := by
  by_cases hδ : Nonempty δ
  swap
  · have : IsEmpty δ := not_nonempty_iff.mp hδ
    simpa using h i
  obtain ⟨a0⟩ := hδ
  have h0 : 0 ≤ Δ := (abs_nonneg _).trans (hΔ a0)
  have h1 := sum_mul_sq_le_sq_mul_sq univ (fun a => Φ a i) e
  rw [h i, one_mul] at h1
  have h2 : ∑ a, e a ^ 2 ≤ Fintype.card δ * Δ ^ 2 := by
    calc _ ≤ ∑ _a : δ, Δ ^ 2 := sum_le_sum fun a _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hΔ a) 2
      _ = _ := by simp
  have h3 : (√(Fintype.card δ : ℝ) * Δ) ^ 2 = Fintype.card δ * Δ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [h3]
  exact h1.trans h2

/-- Storing the frame in finite words: if the encoder used `Φ'` with entries within `η` of `Φ`, the
mismatch acts as noise of size `√d η ‖z‖₁`. Loud entries therefore raise the floor under quiet ones. -/
theorem frame_noise (h : UnitCols Φ) {Φ' : Matrix δ ι ℝ} {η : ℝ} (hη : ∀ a i, |Φ' a i - Φ a i| ≤ η)
    (z : ι → ℝ) (i : ι) :
    |(Φᵀ *ᵥ (Φ' *ᵥ z - Φ *ᵥ z)) i| ≤ √(Fintype.card δ : ℝ) * (η * ∑ j, |z j|) := by
  refine word_noise h (fun a => ?_) i
  have : (Φ' *ᵥ z - Φ *ᵥ z) a = ∑ j, (Φ' a j - Φ a j) * z j := by
    simp only [Pi.sub_apply, mulVec, dotProduct, ← sum_sub_distrib, sub_mul]
  rw [this, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hη a j) (abs_nonneg _)

/-- Coefficients that are only approximately sparse: a small dense part `t` acts as noise of size
`|t_i| + μ ‖t‖₁`. -/
theorem dense_part_noise (h : UnitCols Φ) (t : ι → ℝ) (i : ι) :
    |(Φᵀ *ᵥ (Φ *ᵥ t)) i| ≤ |t i| + coherence Φ * ∑ j, |t j| := by
  have h1 := proxy_bound h t i
  have h2 := abs_sub_abs_le_abs_sub ((Φᵀ *ᵥ (Φ *ᵥ t)) i) (t i)
  nlinarith [mul_nonneg (coherence_nonneg Φ) (abs_nonneg (t i))]

/-! ### The noise bound is optimal up to a factor 2, for every decoder -/

/-- `2s` unit vectors in dimension `2s` with all inner products `-μ`. -/
noncomputable def altFrame (s : ℕ) (μ : ℝ) : Matrix (Fin (2 * s)) (Fin (2 * s)) ℝ := fun a i =>
  (if a = i then √(1 + μ) else 0) + (√(1 - (2 * (s : ℝ) - 1) * μ) - √(1 + μ)) / (2 * s)

lemma altFrame_gram {s : ℕ} (hs : 1 ≤ s) {μ : ℝ} (hμ : 0 ≤ μ) (hB : 0 < 1 - (2 * (s : ℝ) - 1) * μ)
    (i j : Fin (2 * s)) : gram (altFrame s μ) i j = if i = j then 1 else -μ := by
  have hp : √(1 + μ) ^ 2 = 1 + μ := Real.sq_sqrt (by linarith)
  have hg : √(1 - (2 * (s : ℝ) - 1) * μ) ^ 2 = 1 - (2 * (s : ℝ) - 1) * μ := Real.sq_sqrt hB.le
  have hs' : (0 : ℝ) < 2 * s := by
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  unfold gram altFrame
  generalize √(1 + μ) = p at hp
  generalize √(1 - (2 * (s : ℝ) - 1) * μ) = g at hg
  set r := (g - p) / (2 * s) with hr
  have hr' : 2 * (s : ℝ) * r = g - p := by rw [hr]; field_simp
  have h1 : ∀ a : Fin (2 * s), ((if a = i then p else 0) + r) * ((if a = j then p else 0) + r) =
      (if a = i then (if i = j then p * p else 0) else 0) + (if a = i then p * r else 0) +
        (if a = j then p * r else 0) + r * r := by
    intro a
    by_cases h1 : a = i
    · subst h1; by_cases h2 : a = j <;> simp [h2] <;> ring
    · by_cases h2 : a = j
      · subst h2; simp [h1]; ring
      · simp [h1, h2]
  simp only [h1, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have h3 : 2 * (p * r) + 2 * (s : ℝ) * (r * r) = -μ := by
    have h4 : 2 * (s : ℝ) * (2 * (p * r) + 2 * (s : ℝ) * (r * r)) = 2 * s * -μ := by
      calc _ = (2 * s * r) * (2 * p + 2 * s * r) := by ring
        _ = g ^ 2 - p ^ 2 := by rw [hr']; ring
        _ = _ := by rw [hg, hp]; ring
    exact mul_left_cancel₀ hs'.ne' h4
  split_ifs
  · nlinarith
  · linarith

/-- **No decoder does better than half the bound.** For every `s ≥ 1`, `0 ≤ μ < 1/(2s-1)` and noise level
`ε` there are a frame of coherence `μ` and two `s`-sparse signals with admissible noise and the same `y`;
whatever a decoder answers, in every coordinate it is off by at least `ε/(1-(2s-1)μ)` for one of them. -/
theorem noise_lower_bound {s : ℕ} (hs : 1 ≤ s) {μ ε : ℝ} (hμ : 0 ≤ μ)
    (hB : 0 < 1 - (2 * (s : ℝ) - 1) * μ) (hε : 0 ≤ ε) :
    ∃ Φ : Matrix (Fin (2 * s)) (Fin (2 * s)) ℝ, Coherent Φ s ∧ coherence Φ = μ ∧
      ∃ (z z' : Fin (2 * s) → ℝ) (e e' : Fin (2 * s) → ℝ),
        (supp z).card ≤ s ∧ (supp z').card ≤ s ∧
        (∀ i, |(Φᵀ *ᵥ e) i| ≤ ε) ∧ (∀ i, |(Φᵀ *ᵥ e') i| ≤ ε) ∧ Φ *ᵥ z + e = Φ *ᵥ z' + e' ∧
        ∀ (D : (Fin (2 * s) → ℝ) → Fin (2 * s) → ℝ) (i : Fin (2 * s)),
          ε / margin Φ s ≤ |D (Φ *ᵥ z + e) i - z i| ∨ ε / margin Φ s ≤ |D (Φ *ᵥ z + e) i - z' i| := by
  have hgr := altFrame_gram hs hμ hB
  set Φ := altFrame s μ
  have hunit : UnitCols Φ := fun i => by
    have := hgr i i
    rw [ite_eq_left rfl] at this
    rw [← this, gram]; exact sum_congr rfl fun _ _ => sq _
  have hcoh : coherence Φ = μ := by
    refine le_antisymm (coherence_le hμ fun i j hij => ?_) ?_
    · rw [hgr, ite_eq_right hij, abs_neg, abs_of_nonneg hμ]
    · have h01 : (⟨0, by omega⟩ : Fin (2 * s)) ≠ ⟨1, by omega⟩ := by simp
      have := abs_gram_le Φ h01
      rwa [hgr, ite_eq_right h01, abs_neg, abs_of_nonneg hμ] at this
  have hm : margin Φ s = 1 - (2 * (s : ℝ) - 1) * μ := by rw [margin, hcoh]
  set B := 1 - (2 * (s : ℝ) - 1) * μ with hBdef
  set h := 2 * ε / B with hh
  have hh0 : 0 ≤ h := by positivity
  have hhB : h * B = 2 * ε := by rw [hh]; field_simp
  -- response of the all-ones vector
  have hone : ∀ i, (Φᵀ *ᵥ (Φ *ᵥ fun _ => h / 2)) i = ε := by
    intro i
    rw [proxy_eq]
    have : ∀ j, gram Φ i j * (h / 2) = (if i = j then (1 + μ) * (h / 2) else 0) + -μ * (h / 2) := by
      intro j; rw [hgr]; split_ifs <;> ring
    simp only [this, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have : (1 + μ) * (h / 2) + 2 * (s : ℝ) * (-μ * (h / 2)) = h * B / 2 := by rw [hBdef]; ring
    rw [this, hhB]; ring
  have hcard : ∀ p : Fin (2 * s) → Prop, ∀ [DecidablePred p], (univ.filter p).card ≤ s →
      ∀ u : Fin (2 * s) → ℝ, (∀ i, ¬ p i → u i = 0) → (supp u).card ≤ s := by
    intro p _ hp u hu
    refine (card_le_card fun i hi => ?_).trans hp
    rw [mem_filter]
    exact ⟨mem_univ i, by_contra fun hn => mem_supp.mp hi (hu i hn)⟩
  have hc1 : (univ.filter fun i : Fin (2 * s) => i.val < s).card = s := by
    rw [Fin.card_filter_val_lt]; omega
  have hc2 : (univ.filter fun i : Fin (2 * s) => ¬ i.val < s).card = s := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * s))))
      (fun i => i.val < s)
    rw [hc1, card_univ, Fintype.card_fin] at this
    omega
  refine ⟨Φ, ⟨hunit, by rw [hcoh]; linarith⟩, hcoh, fun i => if i.val < s then h else 0,
    fun i => if i.val < s then 0 else -h, -(Φ *ᵥ fun _ => h / 2), Φ *ᵥ fun _ => h / 2,
    hcard _ hc1.le _ fun i hi => by simp [hi], hcard _ hc2.le _ fun i hi => ?_, fun i => ?_, fun i => ?_,
    ?_, fun D i => ?_⟩
  · rw [not_not] at hi; simp [hi]
  · rw [mulVec_neg, Pi.neg_apply, abs_neg, hone, abs_of_nonneg hε]
  · rw [hone, abs_of_nonneg hε]
  · rw [← mulVec_neg, ← mulVec_add, ← mulVec_add]
    congr 1
    funext i
    simp only [Pi.add_apply, Pi.neg_apply]
    split_ifs <;> ring
  · rw [hm]
    set r := D _ i
    by_contra hcon
    push Not at hcon
    have hd : ε / B = h / 2 := by rw [hh]; ring
    rw [hd] at hcon
    obtain ⟨c1, c2⟩ := hcon
    rw [abs_lt] at c1 c2
    split_ifs at c1 c2 <;> linarith [c1.1, c1.2, c2.1, c2.2]

end Noise


/-! ## 17. Limit 2: dense operators -/
section Dense

/-- A linear code with fewer numbers than degrees of freedom sends some nonzero object to `0`. -/
lemma code_kernel {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {M : ℕ}
    (E : V →ₗ[ℝ] (Fin M → ℝ)) (h : M < Module.finrank ℝ V) : ∃ v, v ≠ 0 ∧ E v = 0 := by
  have h1 : LinearMap.ker E ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using h)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
  exact ⟨v, hv0, hv⟩

variable {K m n M : ℕ}

lemma finrank_ops : Module.finrank ℝ (Fin K → Matrix (Fin m) (Fin n) ℝ) = K * (m * n) := by
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_matrix]

/-- Total energy of a family of operators. -/
def energy (W : Fin K → Matrix (Fin m) (Fin n) ℝ) : ℝ := ∑ k, frobSq (W k)

lemma energy_smul (r : ℝ) (W : Fin K → Matrix (Fin m) (Fin n) ℝ) :
    energy (r • W) = r ^ 2 * energy W := by
  simp only [energy, frobSq, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_pow, mul_sum]

lemma energy_pos {W : Fin K → Matrix (Fin m) (Fin n) ℝ} (h : W ≠ 0) : 0 < energy W := by
  by_contra hle
  apply h
  have h0 : energy W = 0 := le_antisymm (not_lt.mp hle)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  funext k; ext i j
  have h1 := (sum_eq_zero_iff_of_nonneg fun k _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sq_nonneg _).mp h0 k (mem_univ k)
  have h2 := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun _ _ => sq_nonneg _).mp h1 i
    (mem_univ i)
  have h3 := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp h2 j (mem_univ j)
  simpa using h3

/-- **Dense operators cannot be packed.** Any linear code that stores `K` arbitrary `m × n` operators in
fewer than `K m n` numbers fails for every decoder, however nonlinear: some operator family is read back
wrongly on some input. -/
theorem dense_no_decoder (E : (Fin K → Matrix (Fin m) (Fin n) ℝ) →ₗ[ℝ] (Fin M → ℝ))
    (hM : M < K * (m * n)) (D : (Fin M → ℝ) → Fin K → (Fin n → ℝ) → Fin m → ℝ) :
    ∃ W l x, D (E W) l x ≠ W l *ᵥ x := by
  obtain ⟨v, hv, hE⟩ := code_kernel E (by rwa [finrank_ops])
  by_contra hcon
  push Not at hcon
  apply hv
  funext l
  have h1 : ∀ x, v l *ᵥ x = 0 := fun x => by
    rw [← hcon v l x, hE, ← map_zero E, hcon 0 l x]; simp
  exact Matrix.ext_of_mulVec_single fun j => by rw [h1]; simp

/-- **Worst case**: at every energy level `R`, some family is reconstructed with error at least `R`, which
is the error of answering `0`. -/
theorem dense_worst_case (E : (Fin K → Matrix (Fin m) (Fin n) ℝ) →ₗ[ℝ] (Fin M → ℝ))
    (hM : M < K * (m * n)) (D : (Fin M → ℝ) → Fin K → Matrix (Fin m) (Fin n) ℝ) {R : ℝ}
    (hR : 0 ≤ R) : ∃ W, energy W = R ∧ R ≤ energy (D (E W) - W) := by
  obtain ⟨v, hv, hE⟩ := code_kernel E (by rwa [finrank_ops])
  have hpos := energy_pos hv
  set u := √(R / energy v) • v with hu
  have huE : E u = 0 := by rw [hu, map_smul, hE, smul_zero]
  have huR : energy u = R := by
    rw [hu, energy_smul, Real.sq_sqrt (by positivity)]; field_simp
  have hneg : energy (-u) = R := by
    rw [← huR, ← neg_one_smul ℝ u, energy_smul]; ring
  have hpar : energy (D 0 - u) + energy (D 0 - -u) = 2 * energy (D 0) + 2 * R := by
    rw [← huR]
    simp only [energy, frobSq, mul_sum, ← sum_add_distrib, Pi.sub_apply, Pi.neg_apply,
      Matrix.sub_apply, Matrix.neg_apply]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have h0 : 0 ≤ energy (D 0) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  by_cases h : R ≤ energy (D 0 - u)
  · exact ⟨u, huR, by rwa [huE]⟩
  · refine ⟨-u, hneg, ?_⟩
    rw [map_neg, huE, neg_zero]
    linarith

/-- Average over an isotropic ensemble: `∑_t ‖T x_t‖² = α ‖T‖_F²` when `X Xᵀ = α I`. -/
lemma iso_energy {κ ν τ : Type*} [Fintype κ] [Fintype ν] [Fintype τ] [DecidableEq κ]
    (T : Matrix ν κ ℝ) (X : Matrix κ τ ℝ) {α : ℝ} (hX : X * Xᵀ = α • (1 : Matrix κ κ ℝ)) :
    ∑ t, ∑ i, (T *ᵥ fun j => X j t) i ^ 2 = α * ∑ i, ∑ j, T i j ^ 2 := by
  have hXe : ∀ j j', ∑ t, X j t * X j' t = if j = j' then α else 0 := by
    intro j j'
    have := congrFun (congrFun hX j) j'
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [mulVec, dotProduct, sq, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  have : ∀ j', ∑ t, T i j * X j t * (T i j' * X j' t) = if j = j' then T i j * T i j' * α else 0 := by
    intro j'
    rw [← mul_ite_zero, ← hXe, mul_sum]
    exact sum_congr rfl fun t _ => by ring
  simp only [this, sum_ite_eq, mem_univ, ite_true]
  ring

/-- A linear code of `M` numbers and a linear decoder miss at least `D - M` of `D` dimensions:
`‖I - B A‖_F² ≥ D - M`. -/
theorem linear_code_limit {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix (Fin M) κ ℝ)
    (B : Matrix κ (Fin M) ℝ) :
    (Fintype.card κ : ℝ) - M ≤ ∑ i, ∑ j, ((1 : Matrix κ κ ℝ) - B * A) i j ^ 2 := by
  -- orthonormal basis of the kernel of `A`
  let L : EuclideanSpace ℝ κ →ₗ[ℝ] (Fin M → ℝ) :=
    A.mulVecLin ∘ₗ (WithLp.linearEquiv 2 ℝ (κ → ℝ)).toLinearMap
  have hdim : Fintype.card κ ≤ M + Module.finrank ℝ (LinearMap.ker L) := by
    have h1 := L.finrank_range_add_finrank_ker
    have h2 : Module.finrank ℝ (LinearMap.range L) ≤ M := by
      simpa using (LinearMap.range L).finrank_le
    rw [finrank_euclideanSpace] at h1
    omega
  set b := stdOrthonormalBasis ℝ (LinearMap.ker L)
  set k := Module.finrank ℝ (LinearMap.ker L)
  set v : Fin k → EuclideanSpace ℝ κ := fun i => (b i : EuclideanSpace ℝ κ) with hv
  have hon : Orthonormal ℝ v := b.orthonormal.comp_linearIsometry (LinearMap.ker L).subtypeₗᵢ
  set T := (1 : Matrix κ κ ℝ) - B * A with hT
  have hTv : ∀ i a, ∑ j, T a j * v i j = v i a := by
    intro i a
    have h0 : A *ᵥ (fun j => v i j) = 0 := (b i).2
    have h1 : T *ᵥ (fun j => v i j) = fun j => v i j := by
      rw [hT, sub_mulVec, one_mulVec, ← mulVec_mulVec, h0, mulVec_zero, sub_zero]
    exact congrFun h1 a
  have hnorm : ∀ i, ∑ a, v i a ^ 2 = 1 := by
    intro i
    have h1 := hon.1 i
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h1
    simpa using h1
  have hbessel : ∀ a, ∑ i, v i a ^ 2 ≤ ∑ j, T a j ^ 2 := by
    intro a
    have h1 := hon.sum_inner_products_le (WithLp.toLp 2 (T a) : EuclideanSpace ℝ κ) (s := univ)
    rw [EuclideanSpace.norm_sq_eq] at h1
    simp only [Real.norm_eq_abs, sq_abs, PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h1
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) h1
    rw [← hTv i a]
  have : (k : ℝ) = ∑ a, ∑ i, v i a ^ 2 := by
    rw [sum_comm]; simp [hnorm]
  have hd : (Fintype.card κ : ℝ) ≤ M + k := by exact_mod_cast hdim
  calc _ ≤ (k : ℝ) := by linarith
    _ = _ := this
    _ ≤ _ := sum_le_sum fun a _ => hbessel a

/-- **Average case.** Over any isotropic ensemble of operator families, a linear code of `M` numbers with a
linear decoder loses at least the fraction `1 - M/D` of the energy, `D = K m n`. With `M = m n` this is
`1 - 1/K`. -/
theorem dense_average_limit {κ τ : Type*} [Fintype κ] [Fintype τ] [DecidableEq κ]
    (A : Matrix (Fin M) κ ℝ) (B : Matrix κ (Fin M) ℝ) (X : Matrix κ τ ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hX : X * Xᵀ = α • (1 : Matrix κ κ ℝ)) :
    (1 - (M : ℝ) / Fintype.card κ) * ∑ t, ∑ i, X i t ^ 2 ≤
      ∑ t, ∑ i, ((B *ᵥ (A *ᵥ fun j => X j t)) i - X i t) ^ 2 := by
  have h1 := iso_energy (1 : Matrix κ κ ℝ) X hX
  have h2 := iso_energy ((1 : Matrix κ κ ℝ) - B * A) X hX
  have h3 := linear_code_limit A B
  have e1 : ∑ i, ∑ j, (1 : Matrix κ κ ℝ) i j ^ 2 = Fintype.card κ := by
    simp [Matrix.one_apply]
  simp only [one_mulVec] at h1
  rw [e1] at h1
  have e2 : ∀ t i, ((1 - B * A) *ᵥ fun j => X j t) i ^ 2 =
      ((B *ᵥ (A *ᵥ fun j => X j t)) i - X i t) ^ 2 := by
    intro t i
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, Pi.sub_apply]; ring
  simp only [e2] at h2
  rw [h1, h2]
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | h0
  · rw [h0]; simp only [Nat.cast_zero, mul_zero]
    exact mul_nonneg hα (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  · have h0' : (0 : ℝ) < Fintype.card κ := by exact_mod_cast h0
    calc _ = α * ((Fintype.card κ : ℝ) - M) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hα

/-- Exact mean error of the readout scaled by `β`. -/
theorem scaled_error (W : Fin K → Matrix (Fin m) (Fin n) ℝ) (l : Fin K) (x : Fin n → ℝ) (β : ℝ) :
    avg (fun c => ∑ i, (β * (superpose W c *ᵥ bindVec (c l) x) i - (W l *ᵥ x) i) ^ 2) =
      (1 - β) ^ 2 * ∑ i, (W l *ᵥ x) i ^ 2 + β ^ 2 * noise W l x := by
  have h0 : ∀ i, ∑ c : Signs K n, cross W l x c i = 0 := by
    intro i
    unfold cross
    rw [sum_comm]
    refine sum_eq_zero fun p hp => ?_
    rw [← mul_sum, sum_chi (ne_of_mem_erase (mem_product.mp hp).1), mul_zero]
  have hv := rademacher_variance W l x
  have hp : (0 : ℝ) < 2 ^ (K * n) := by positivity
  rw [avg, div_eq_iff hp.ne'] at hv ⊢
  have h1 : ∀ c : Signs K n, ∑ i, (β * (superpose W c *ᵥ bindVec (c l) x) i - (W l *ᵥ x) i) ^ 2 =
      (1 - β) ^ 2 * ∑ i, (W l *ᵥ x) i ^ 2 + β ^ 2 * sqErr W l x c +
        ∑ i, (-2 * (1 - β) * β * (W l *ᵥ x) i) * cross W l x c i := by
    intro c
    simp only [sqErr, readout_eq, add_sub_cancel_left, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  simp only [h1, sum_add_distrib, ← mul_sum, hv, sum_const, card_univ, card_signs, nsmul_eq_mul]
  rw [sum_comm]
  simp only [← mul_sum, h0, mul_zero, sum_const_zero]
  push_cast; ring

/-- **The average limit is attained.** Reading `S` with the scale `1/K` loses exactly the fraction
`1 - 1/K`, for equal energies and isotropic inputs. -/
theorem scaled_readout_optimal (W : Fin K → Matrix (Fin m) (Fin n) ℝ) (l : Fin K) {τ : ℕ}
    (X : Matrix (Fin n) (Fin τ) ℝ) {α E : ℝ} (hX : X * Xᵀ = α • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hW : ∀ k, frobSq (W k) = E) :
    ∑ t, avg (fun c => ∑ i, (1 / (K : ℝ) * (superpose W c *ᵥ bindVec (c l) fun j => X j t) i -
        (W l *ᵥ fun j => X j t) i) ^ 2) =
      (1 - 1 / (K : ℝ)) * ∑ t, ∑ i, (W l *ᵥ fun j => X j t) i ^ 2 := by
  have hK : (0 : ℝ) < K := by exact_mod_cast l.pos
  have hsig : ∑ t, ∑ i, (W l *ᵥ fun j => X j t) i ^ 2 = α * E := by
    rw [iso_energy (W l) X hX, ← hW l, frobSq]
  have hnoise : ∑ t, noise W l (fun j => X j t) = ((K : ℝ) - 1) * (α * E) := by
    simp only [noise]
    rw [sum_comm]
    have : ∀ k ∈ univ.erase l, ∑ t, ∑ j, (∑ i, W k i j ^ 2) * X j t ^ 2 = α * E := by
      intro k _
      rw [sum_comm, ← hW k, frobSq, sum_comm (s := univ) (t := univ) (f := fun i j => W k i j ^ 2),
        mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have h := congrFun (congrFun hX j) j
      simp only [Matrix.mul_apply, transpose_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one] at h
      rw [← mul_sum, ← h, mul_comm]
      congr 1
      exact sum_congr rfl fun t _ => sq _
    rw [sum_congr rfl this, sum_const, card_erase_of_mem (mem_univ l), card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub l.pos, Nat.cast_one]
  simp only [scaled_error, sum_add_distrib, ← mul_sum, hsig, hnoise]
  field_simp
  ring

/-! ### Mostly sparse operators: the dense remainder enters as noise -/

lemma superpose_add (U V : Fin K → Matrix (Fin m) (Fin n) ℝ) (c : Signs K n) :
    superpose (fun k => U k + V k) c = superpose U c + superpose V c := by
  simp only [superpose, Matrix.add_mul, sum_add_distrib]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coefficients seen by the reader of operator `l`. -/
def codes (own : ι → Fin K) (Z : Fin K → Matrix ι (Fin n) ℝ) (l : Fin K) (c : Signs K n)
    (x : Fin n → ℝ) : ι → ℝ := fun i => ∑ j, Z (own i) i j * (chi l c (own i, j) * x j)

lemma dict_readout (Φ : Matrix (Fin m) ι ℝ) (own : ι → Fin K) (Z : Fin K → Matrix ι (Fin n) ℝ)
    (hZ : ∀ k i j, own i ≠ k → Z k i j = 0) (l : Fin K) (c : Signs K n) (x : Fin n → ℝ) :
    superpose (fun k => Φ * Z k) c *ᵥ bindVec (c l) x = Φ *ᵥ codes own Z l c x := by
  have : superpose (fun k => Φ * Z k) c *ᵥ bindVec (c l) x =
      Φ *ᵥ ∑ k, (Z k *ᵥ fun j => chi l c (k, j) * x j) := by
    unfold superpose bindVec
    rw [sum_mulVec, mulVec_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mulVec_mulVec, Matrix.mul_assoc, diagonal_mul_diagonal, Matrix.mul_assoc, ← mulVec_mulVec,
      ← mulVec_mulVec]
    congr 2
    funext j
    simp [mulVec_diagonal, chi]
  rw [this]
  congr 1
  funext i
  rw [Finset.sum_apply, sum_eq_single (own i)]
  · rfl
  · intro k _ hk
    simp [mulVec, dotProduct, hZ k i _ hk.symm]
  · simp

/-- **Checkable guarantee for real operators.** `W_k = Φ Z_k + R_k` with sparse codes `Z_k` and dense
remainders `R_k`. If the superposed remainder is seen by the atoms at level at most `ε` and the arithmetic
is accurate to `κ`, every output coordinate of `W_l x` is off by at most
`2 s (ε+κ)/(1-(2s-1)μ) + |(R_l x)_a|`. All terms can be computed from given operators. -/
theorem dense_remainder {Φ : Matrix (Fin m) ι ℝ} {s : ℕ} (h : Coherent Φ s) (own : ι → Fin K)
    (Z : Fin K → Matrix ι (Fin n) ℝ) (hZ : ∀ k i j, own i ≠ k → Z k i j = 0)
    (R : Fin K → Matrix (Fin m) (Fin n) ℝ) (l : Fin K) (x : Fin n → ℝ) (c : Signs K n)
    (hs : (supp (codes own Z l c x)).card ≤ s) {ε κ : ℝ} (hε0 : 0 ≤ ε) (hκ0 : 0 ≤ κ)
    (hε : ∀ i, |(Φᵀ *ᵥ (superpose R c *ᵥ bindVec (c l) x)) i| ≤ ε)
    (A : Impl Φ (superpose (fun k => Φ * Z k + R k) c *ᵥ bindVec (c l) x) s κ) (a : Fin m) :
    |(Φ *ᵥ fun i => if own i = l then A.decode (stopAt Φ s (ε + κ)) s i else 0) a -
        ((Φ * Z l + R l) *ᵥ x) a| ≤
      2 * s * (ε + κ) / margin Φ s + |(R l *ᵥ x) a| := by
  set ζ := codes own Z l c x with hζ
  have hy : superpose (fun k => Φ * Z k + R k) c *ᵥ bindVec (c l) x =
      Φ *ᵥ ζ + superpose R c *ᵥ bindVec (c l) x := by
    rw [superpose_add, add_mulVec, dict_readout Φ own Z hZ]
  obtain ⟨h1, h2, _⟩ := A.stable h hs hy hε le_rfl
  set u := A.decode (stopAt Φ s (ε + κ)) s with hu
  -- the part of the codes that belongs to operator `l` reproduces `Φ Z_l x`
  have hl : (Φ * Z l) *ᵥ x = Φ *ᵥ fun i => if own i = l then ζ i else 0 := by
    rw [← mulVec_mulVec]
    congr 1
    funext i
    split_ifs with hi
    · simp only [hζ, codes, hi, chi, sgn_mul_self, one_mul]; rfl
    · simp [mulVec, dotProduct, hZ l i _ hi]
  have hent : ∀ i, |Φ a i| ≤ 1 := fun i => by
    have h3 : Φ a i ^ 2 ≤ 1 := by
      rw [← h.unit i]
      exact single_le_sum (f := fun a => Φ a i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)
    exact abs_le_one_iff_mul_self_le_one.mpr (by rwa [← sq])
  have hoff : ∀ i ∉ supp ζ, u i - ζ i = 0 := fun i hi => by
    rw [not_mem_supp.mp hi, hu, Impl.decode, A.fit_off _ i fun h => hi (h1 h), sub_zero]
  have hmain : |∑ i, Φ a i * (if own i = l then u i - ζ i else 0)| ≤
      2 * s * (ε + κ) / margin Φ s := by
    by_cases hne : (supp ζ).Nonempty
    swap
    · have h0 : ∀ i, u i - ζ i = 0 := fun i => hoff i fun hi => hne ⟨i, hi⟩
      simp only [h0, ite_self, mul_zero, sum_const_zero, abs_zero]
      have := h.margin_pos
      positivity
    obtain ⟨i0, _⟩ := hne
    have hb := (abs_nonneg _).trans (h2 i0)
    rw [← sum_subset (subset_univ (supp ζ)) fun i _ hi => by rw [hoff i hi, ite_self, mul_zero]]
    calc _ ≤ ∑ i ∈ supp ζ, |Φ a i * (if own i = l then u i - ζ i else 0)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ supp ζ, 2 * (ε + κ) / margin Φ s := by
          refine sum_le_sum fun i _ => ?_
          rw [abs_mul]
          have h5 : |if own i = l then u i - ζ i else 0| ≤ 2 * (ε + κ) / margin Φ s := by
            split_ifs
            · exact h2 i
            · rw [abs_zero]; exact hb
          calc _ ≤ 1 * (2 * (ε + κ) / margin Φ s) :=
                mul_le_mul (hent i) h5 (abs_nonneg _) zero_le_one
            _ = _ := one_mul _
      _ = (supp ζ).card * (2 * (ε + κ) / margin Φ s) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ s * (2 * (ε + κ) / margin Φ s) := by
          gcongr
      _ = _ := by ring
  have hsplit : (Φ *ᵥ fun i => if own i = l then u i else 0) a - ((Φ * Z l + R l) *ᵥ x) a =
      ∑ i, Φ a i * (if own i = l then u i - ζ i else 0) - (R l *ᵥ x) a := by
    rw [add_mulVec, hl, Pi.add_apply]
    simp only [mulVec, dotProduct]
    rw [← sub_sub, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [hsplit]
  exact (abs_sub _ _).trans (add_le_add_left hmain _)

end Dense


/-! ## 18. Limit 3: closing the capacity gap for peeling -/
section Bent
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- A `±1`-valued character of the additive group of a field of characteristic 2, not constant on any
line through `0`. -/
structure SignChar (F : Type*) [Field F] [Fintype F] where
  χ : F → ℝ
  add : ∀ a b, χ (a + b) = χ a * χ b
  sq_one : ∀ a, χ a ^ 2 = 1
  sum_zero : ∀ b, b ≠ 0 → ∑ x, χ (x * b) = 0

lemma exists_signChar [CharP F 2] : Nonempty (SignChar F) := by
  let _ : Algebra (ZMod 2) F := ZMod.algebra F 2
  have h1 : ∃ φ : Module.Dual (ZMod 2) F, φ 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff (ZMod 2) (1 : F)).mp h)
  obtain ⟨φ, hφ⟩ := h1
  have hz : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hadd : ∀ a b, (if φ (a + b) = 0 then (1 : ℝ) else -1) =
      (if φ a = 0 then 1 else -1) * (if φ b = 0 then 1 else -1) := by
    intro a b
    rw [map_add]
    rcases hz (φ a) with ha | ha <;> rcases hz (φ b) with hb | hb <;> rw [ha, hb] <;> simp [h11]
  refine ⟨⟨fun a => if φ a = 0 then 1 else -1, hadd, fun a => by split_ifs <;> norm_num, fun b hb => ?_⟩⟩
  set f : F → ℝ := fun x => if φ (x * b) = 0 then 1 else -1 with hf
  have hshift : ∑ x, f (x + b⁻¹) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight b⁻¹) f
  have hneg : ∀ x, f (x + b⁻¹) = -f x := by
    intro x
    simp only [hf]
    rw [add_mul, inv_mul_cancel₀ hb, hadd, ite_eq_right hφ, mul_neg_one]
  simp only [hneg, sum_neg_distrib] at hshift
  change ∑ x, f x = 0
  linarith

/-- Explicit `±1/q` frame: `d = q²` coordinates `(x, y)`, `q³` columns `(a, u, v)`, entry
`χ(a x y + u x + v y)/q`. It consists of `q` orthonormal bases. -/
noncomputable def bentFrame (c : SignChar F) : Matrix (F × F) (F × F × F) ℝ :=
  fun p k => c.χ (k.1 * (p.1 * p.2) + k.2.1 * p.1 + k.2.2 * p.2) / Fintype.card F

variable [CharP F 2]

lemma bent_gram (c : SignChar F) (k k' : F × F × F) :
    gram (bentFrame c) k k' =
      (∑ y, c.χ (y * (k.2.2 + k'.2.2)) *
        if (k.1 + k'.1) * y + (k.2.1 + k'.2.1) = 0 then (Fintype.card F : ℝ) else 0) /
        (Fintype.card F : ℝ) ^ 2 := by
  have h0 : c.χ 0 = 1 := by
    have h1 := c.add 0 0
    have h2 := c.sq_one 0
    rw [add_zero, ← sq, h2] at h1
    exact h1
  have hin : ∀ b, ∑ x, c.χ (x * b) = if b = 0 then (Fintype.card F : ℝ) else 0 := by
    intro b
    split_ifs with hb
    · subst hb; simp [h0]
    · exact c.sum_zero b hb
  rw [gram, Fintype.sum_prod_type_right, sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [← hin, mul_sum, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [bentFrame, bentFrame, div_mul_div_comm, ← c.add, ← c.add, ← sq]
  congr 2
  ring

/-- `q³` unit vectors in dimension `q²` with coherence at most `1/q = 1/√d`. -/
theorem bent_spec (c : SignChar F) :
    UnitCols (bentFrame c) ∧ coherence (bentFrame c) ≤ 1 / (Fintype.card F : ℝ) := by
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have habs : ∀ a, |c.χ a| = 1 := fun a => by
    rcases mul_self_eq_one_iff.mp ((sq _).symm.trans (c.sq_one a)) with h | h <;> rw [h] <;> norm_num
  have h0 : c.χ 0 = 1 := by
    have h1 := c.add 0 0
    have h2 := c.sq_one 0
    rw [add_zero, ← sq, h2] at h1
    exact h1
  constructor
  · intro k
    have h1 := bent_gram c k k
    simp only [CharTwo.add_self_eq_zero, zero_mul, ite_true, mul_zero, h0, one_mul, sum_const,
      card_univ, nsmul_eq_mul] at h1
    rw [← sq, div_self (by positivity)] at h1
    rw [← h1, gram]
    exact sum_congr rfl fun _ _ => sq _
  · refine coherence_le (by positivity) fun k k' hkk => ?_
    rw [bent_gram]
    set A := k.1 + k'.1 with hA
    set U := k.2.1 + k'.2.1 with hU
    set V := k.2.2 + k'.2.2 with hV
    by_cases hA0 : A = 0
    · by_cases hU0 : U = 0
      · -- same quadratic and `x` part: the `y` part must differ
        have hV0 : V ≠ 0 := by
          intro hV0
          apply hkk
          exact Prod.ext (CharTwo.add_eq_zero.mp hA0)
            (Prod.ext (CharTwo.add_eq_zero.mp hU0) (CharTwo.add_eq_zero.mp hV0))
        simp only [hA0, hU0, zero_mul, add_zero, ite_true]
        rw [← sum_mul, c.sum_zero V hV0, zero_mul, zero_div, abs_zero]
        positivity
      · simp only [hA0, zero_mul, zero_add, hU0, ite_false, mul_zero, sum_const_zero, zero_div, abs_zero]
        positivity
    · -- exactly one `y` survives
      have huniq : ∀ y, (A * y + U = 0) ↔ y = -U / A := by
        intro y
        rw [eq_div_iff hA0]
        constructor
        · intro h; linear_combination h
        · intro h; linear_combination h
      simp only [huniq, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
      rw [abs_div, abs_mul, habs, one_mul, abs_of_pos hq, abs_of_pos (by positivity : (0:ℝ) < _ ^ 2)]
      apply le_of_eq
      field_simp

end Bent

/-- **Sharper explicit packing.** For `q = 2^m`: `q³` directions in dimension `d = q²`, superposition
factor `q = √d`, exact `s`-sparse recovery whenever `2s-1 < q`, i.e. `(2s-1)² < d`. -/
theorem bent_packing {m s : ℕ} (hm : m ≠ 0) (hs : 2 * (s : ℝ) - 1 < 2 ^ m) :
    ∃ Φ : Matrix (Fin ((2 ^ m) ^ 2)) (Fin ((2 ^ m) ^ 3)) ℝ, Coherent Φ s ∧
      ∀ z, (supp z).card ≤ s → ∀ T, s ≤ T → peel Φ (Φ *ᵥ z) T = z := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 m) := Fintype.ofFinite _
  have hq : Fintype.card (GaloisField 2 m) = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 m hm]
  obtain ⟨c⟩ := exists_signChar (F := GaloisField 2 m)
  have c1 : Fintype.card (GaloisField 2 m × GaloisField 2 m) = (2 ^ m) ^ 2 := by
    rw [Fintype.card_prod, hq, sq]
  have c2 : Fintype.card (GaloisField 2 m × GaloisField 2 m × GaloisField 2 m) = (2 ^ m) ^ 3 := by
    rw [Fintype.card_prod, Fintype.card_prod, hq]; ring
  obtain ⟨hu, hc⟩ := reindex_frame (Fintype.equivFinOfCardEq c1).symm
    (Fintype.equivFinOfCardEq c2).symm (bent_spec c).1 (by positivity) (bent_spec c).2
  set Φ := (bentFrame c).submatrix (Fintype.equivFinOfCardEq c1).symm
    (Fintype.equivFinOfCardEq c2).symm
  rw [hq] at hc
  push_cast at hc
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  have hcoh : Coherent Φ s := by
    refine ⟨hu, ?_⟩
    rcases Nat.eq_zero_or_pos s with rfl | h1
    · have := coherence_nonneg Φ
      simp; linarith
    · have h1' : (1 : ℝ) ≤ s := by exact_mod_cast h1
      calc (2 * (s : ℝ) - 1) * coherence Φ ≤ (2 * (s : ℝ) - 1) * (1 / 2 ^ m) :=
            mul_le_mul_of_nonneg_left hc (by linarith)
        _ = (2 * (s : ℝ) - 1) / 2 ^ m := by ring
        _ < 1 := (div_lt_one hp).mpr hs
  exact ⟨Φ, hcoh, fun z hz T hT => hcoh.peel_exact hz (hz.trans hT)⟩

/-- **100× on `d = 4^m`, both sides.** `(2s-1)² < d` suffices and `99(2s-1)² + 1 < 100 d` is necessary:
the two conditions differ by 1%. -/
theorem hundredfold_sharp {m s : ℕ} (hm : 100 ≤ 2 ^ m) (hs : 1 ≤ s) :
    ((2 * (s : ℝ) - 1) ^ 2 < ((2 ^ m) ^ 2 : ℕ) →
      ∃ N, 100 * (2 ^ m) ^ 2 ≤ N ∧ ∃ Φ : Matrix (Fin ((2 ^ m) ^ 2)) (Fin N) ℝ, Coherent Φ s) ∧
    ((∃ N, 100 * (2 ^ m) ^ 2 ≤ N ∧ ∃ Φ : Matrix (Fin ((2 ^ m) ^ 2)) (Fin N) ℝ, Coherent Φ s) →
      99 * (2 * (s : ℝ) - 1) ^ 2 + 1 < 100 * ((2 ^ m) ^ 2 : ℕ)) := by
  constructor
  · intro h
    have hm0 : m ≠ 0 := by rintro rfl; norm_num at hm
    push_cast at h
    obtain ⟨Φ, hΦ, _⟩ := bent_packing (s := s) hm0 (lt_of_pow_lt_pow_left₀ 2 (by positivity) h)
    refine ⟨_, ?_, Φ, hΦ⟩
    calc 100 * (2 ^ m) ^ 2 ≤ 2 ^ m * (2 ^ m) ^ 2 := by gcongr
      _ = _ := by ring
  · rintro ⟨N, hN, Φ, hΦ⟩
    refine hundredfold_necessary hΦ hs (lt_of_lt_of_le ?_ hN) hN
    positivity

/-- **An exact answer.** In dimension 16384 a hundredfold packing with `(2s-1) μ < 1` exists if and only
if `s ≤ 64`. -/
theorem hundredfold_exact {s : ℕ} (hs : 1 ≤ s) :
    (∃ N, 100 * 16384 ≤ N ∧ ∃ Φ : Matrix (Fin 16384) (Fin N) ℝ, Coherent Φ s) ↔ s ≤ 64 := by
  have h := hundredfold_sharp (m := 7) (s := s) (by norm_num) hs
  norm_num at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · rintro ⟨N, hN, Φ, hΦ⟩
    have h3 := h2 N (by omega) Φ hΦ
    by_contra hgt
    have h4 : (65 : ℝ) ≤ s := by exact_mod_cast (by omega : 65 ≤ s)
    nlinarith
  · intro hle
    have h4 : (s : ℝ) ≤ 64 := by exact_mod_cast hle
    have h5 : (1 : ℝ) ≤ s := by exact_mod_cast hs
    obtain ⟨N, hN, Φ, hΦ⟩ := h1 (by nlinarith)
    exact ⟨N, by omega, Φ, hΦ⟩

/-! ## 19. Limit 4: what any decoder can do, and what superposition cannot save -/
section AnyDecoder

/-- Moment-curve frame with unit columns: column `i` is `(1, i, i², …)` normalised. -/
noncomputable def momentFrame (d N : ℕ) : Matrix (Fin d) (Fin N) ℝ :=
  fun a i => (i.val : ℝ) ^ a.val / √(∑ b : Fin d, ((i.val : ℝ) ^ b.val) ^ 2)

lemma moment_norm_pos {d : ℕ} (hd : 0 < d) (t : ℝ) : 0 < ∑ b : Fin d, (t ^ b.val) ^ 2 := by
  refine lt_of_lt_of_le one_pos ?_
  have := single_le_sum (f := fun b : Fin d => (t ^ b.val) ^ 2) (fun _ _ => sq_nonneg _)
    (mem_univ ⟨0, hd⟩)
  simpa using this

/-- Any `d` columns of the moment-curve frame are independent. -/
lemma moment_injective {d N : ℕ} (hd : 0 < d) {w : Fin N → ℝ} (hw : (supp w).card ≤ d)
    (h0 : momentFrame d N *ᵥ w = 0) : w = 0 := by
  set P := supp w with hP
  set ρ : Fin N → ℝ := fun i => √(∑ b : Fin d, ((i.val : ℝ) ^ b.val) ^ 2) with hρ
  have hρ0 : ∀ i, ρ i ≠ 0 := fun i => (Real.sqrt_pos.mpr (moment_norm_pos hd _)).ne'
  let e : Fin P.card ≃ P := P.equivFin.symm
  have hv := eq_zero_of_forall_pow_sum_mul_pow_eq_zero (f := fun j => ((e j : Fin N).val : ℝ))
    (v := fun j => w (e j) / ρ (e j))
    (fun a b hab => by
      have h1 : ((e a : Fin N).val : ℝ) = ((e b : Fin N).val : ℝ) := hab
      exact e.injective (Subtype.ext (Fin.ext (by exact_mod_cast h1))))
    (fun i => by
      have h1 := congrFun h0 ⟨i.val, i.2.trans_le hw⟩
      simp only [mulVec, dotProduct, momentFrame, Pi.zero_apply] at h1
      rw [← sum_subset (subset_univ P) fun j _ hj => by rw [not_mem_supp.mp hj, mul_zero],
        ← sum_coe_sort P, ← e.sum_comp] at h1
      rw [← h1]
      exact sum_congr rfl fun j _ => by ring)
  funext i
  by_contra hne
  have hi : i ∈ P := mem_supp.mpr hne
  have h2 := congrFun hv (e.symm ⟨i, hi⟩)
  simp only [Equiv.apply_symm_apply, Pi.zero_apply] at h2
  exact (div_ne_zero hne (hρ0 i)) h2

lemma supp_sub_card {N : ℕ} (z z' : Fin N → ℝ) :
    (supp (z - z')).card ≤ (supp z).card + (supp z').card := by
  refine (card_le_card fun i hi => ?_).trans (card_union_le _ _)
  rw [mem_supp] at hi
  rw [mem_union, mem_supp, mem_supp]
  by_contra h
  push Not at h
  exact hi (by rw [Pi.sub_apply, h.1, h.2, sub_zero])

/-- **Exact capacity when any decoder is allowed.** For `2s ≤ N`, `N` unit vectors in `ℝ^d` from which every
`s`-sparse vector can be recovered by *some* decoder exist if and only if `d ≥ 2s`; `N` plays no role. -/
theorem capacity_any_decoder {d N s : ℕ} (hs : 1 ≤ s) (hN : 2 * s ≤ N) :
    (∃ Φ : Matrix (Fin d) (Fin N) ℝ, UnitCols Φ ∧ ∃ D : (Fin d → ℝ) → Fin N → ℝ,
      ∀ z, (supp z).card ≤ s → D (Φ *ᵥ z) = z) ↔ 2 * s ≤ d := by
  constructor
  · rintro ⟨Φ, _, D, hD⟩
    by_contra hlt
    push Not at hlt
    -- a kernel vector on the first `2s` columns, split into two halves
    let L : (Fin (2 * s) → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
      (Φ.submatrix id (Fin.castLE hN)).mulVecLin
    have h1 : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hlt)
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
    set w : Fin N → ℝ := fun i => if h : i.val < 2 * s then v ⟨i, h⟩ else 0 with hw
    have hΦw : Φ *ᵥ w = 0 := by
      have h2 : Φ.submatrix id (Fin.castLE hN) *ᵥ v = 0 := hv
      rw [← h2]
      funext a
      simp only [mulVec, dotProduct, submatrix_apply, id]
      have h3 : ∑ j : Fin (2 * s), Φ a (Fin.castLE hN j) * v j =
          ∑ i ∈ univ.map (Fin.castLEEmb hN), Φ a i * w i := by
        rw [sum_map]
        exact sum_congr rfl fun j _ => by simp [hw]
      rw [h3]
      symm
      refine sum_subset (subset_univ _) fun i _ hi => ?_
      have : ¬ i.val < 2 * s := fun h => hi (mem_map.mpr ⟨⟨i, h⟩, mem_univ _, by ext; simp⟩)
      simp [hw, this]
    set z : Fin N → ℝ := fun i => if i.val < s then w i else 0 with hz
    set z' : Fin N → ℝ := fun i => if i.val < s then 0 else -w i with hz'
    have hzz : z - z' = w := by
      funext i; simp only [hz, hz', Pi.sub_apply]; split_ifs <;> ring
    have hc : ∀ (lo hi : ℕ), hi ≤ lo + s → ∀ u : Fin N → ℝ,
        (∀ i, ¬ (lo ≤ i.val ∧ i.val < hi) → u i = 0) → (supp u).card ≤ s := by
      intro lo hi hlh u hu
      calc (supp u).card = ((supp u).map Fin.valEmbedding).card := (card_map _).symm
        _ ≤ (Finset.Ico lo hi).card := card_le_card fun x hx => by
            obtain ⟨i, hi1, rfl⟩ := mem_map.mp hx
            rw [Finset.mem_Ico]
            by_contra h
            exact mem_supp.mp hi1 (hu i h)
        _ ≤ s := by rw [Nat.card_Ico]; omega
    have c1 : (supp z).card ≤ s := hc 0 s (by omega) z fun i hi => by
      have : ¬ i.val < s := fun h => hi ⟨Nat.zero_le _, h⟩
      simp [hz, this]
    have c2 : (supp z').card ≤ s := hc s (2 * s) (by omega) z' fun i hi => by
      by_cases h : i.val < s
      · simp [hz', h]
      · have : ¬ i.val < 2 * s := fun h2 => hi ⟨not_lt.mp h, h2⟩
        simp [hz', h, hw, this]
    have heq : Φ *ᵥ z = Φ *ᵥ z' := by
      rw [← sub_eq_zero, ← mulVec_sub, hzz, hΦw]
    have h4 : z = z' := by rw [← hD z c1, heq, hD z' c2]
    apply hv0
    funext j
    have h5 := congrFun hzz (Fin.castLE hN j)
    rw [h4, sub_self] at h5
    simpa [hw] using h5.symm
  · intro hd
    have hd0 : 0 < d := by omega
    refine ⟨momentFrame d N, fun i => ?_, ?_⟩
    · simp only [momentFrame, div_pow]
      rw [← sum_div, Real.sq_sqrt (moment_norm_pos hd0 _).le, div_self (moment_norm_pos hd0 _).ne']
    · classical
      refine ⟨fun y => if h : ∃ z, (supp z).card ≤ s ∧ momentFrame d N *ᵥ z = y then h.choose else 0,
        fun z hz => ?_⟩
      have hex : ∃ z', (supp z').card ≤ s ∧ momentFrame d N *ᵥ z' = momentFrame d N *ᵥ z :=
        ⟨z, hz, rfl⟩
      simp only [hex, dite_true]
      obtain ⟨g1, g2⟩ := hex.choose_spec
      have := moment_injective hd0 (w := hex.choose - z)
        ((supp_sub_card _ _).trans (by omega)) (by rw [mulVec_sub, g2, sub_self])
      exact sub_eq_zero.mp this

/-- **Crowding costs noise tolerance.** Two atoms with inner product `g` can be confused, by every decoder,
at noise energy `(1-g)/2`: the two one-atom signals then produce the same `y`. -/
theorem noise_confusion {d N : ℕ} {Φ : Matrix (Fin d) (Fin N) ℝ} (h : UnitCols Φ) {i j : Fin N}
    (hij : i ≠ j) (D : (Fin d → ℝ) → Fin N → ℝ) :
    ∃ e e' : Fin d → ℝ, ∑ a, e a ^ 2 = (1 - gram Φ i j) / 2 ∧ ∑ a, e' a ^ 2 = (1 - gram Φ i j) / 2 ∧
      (D (Φ *ᵥ Pi.single i 1 + e) ≠ Pi.single i 1 ∨ D (Φ *ᵥ Pi.single j 1 + e') ≠ Pi.single j 1) := by
  have hsq : ∑ a, (Φ a j - Φ a i) ^ 2 = 2 * (1 - gram Φ i j) := by
    have : ∀ a, (Φ a j - Φ a i) ^ 2 = Φ a j ^ 2 + Φ a i ^ 2 - 2 * (Φ a i * Φ a j) := fun a => by ring
    simp only [this, sum_sub_distrib, sum_add_distrib, h i, h j, ← mul_sum]
    rw [gram]; ring
  refine ⟨fun a => (Φ a j - Φ a i) / 2, fun a => (Φ a i - Φ a j) / 2, ?_, ?_, ?_⟩
  · simp only [div_pow, ← sum_div, hsq]; ring
  · have : ∀ a, (Φ a i - Φ a j) ^ 2 = (Φ a j - Φ a i) ^ 2 := fun a => by ring
    simp only [div_pow, ← sum_div, this, hsq]; ring
  · have hy : (Φ *ᵥ Pi.single i 1 + fun a => (Φ a j - Φ a i) / 2) =
        Φ *ᵥ Pi.single j 1 + fun a => (Φ a i - Φ a j) / 2 := by
      funext a
      simp only [Pi.add_apply, mulVec_single_one, Matrix.col_apply]
      ring
    by_contra hcon
    push Not at hcon
    rw [hy, hcon.2] at hcon
    have := congrFun hcon.1 i
    simp [hij] at this

end AnyDecoder


/-! ## 20. Combined statement on the limits -/

/-- **Noisy witness.** On the 4×5 simplex frame every 2-sparse integer vector, at any size, is recovered
with zero error from `Φ z + e` after rounding to integers, as long as noise and arithmetic error seen by the
atoms stay below `1/16` in total. -/
theorem witness_noisy {ε κ : ℝ} (hsmall : ε + κ < 1/16) (k : Fin 5 → ℤ)
    (hk : (supp fun i => (k i : ℝ)).card ≤ 2) (e : Fin 4 → ℝ) (hε : ∀ i, |(simp5ᵀ *ᵥ e) i| ≤ ε)
    (A : Impl simp5 (simp5 *ᵥ (fun i => (k i : ℝ)) + e) 2 κ) :
    ∀ i, round (A.decode (stopAt simp5 2 (ε + κ)) 2 i) = k i := by
  have hc : Coherent simp5 2 := ⟨simp5_unit, by rw [simp5_coh]; norm_num⟩
  have hm : margin simp5 2 = 1/4 := by rw [margin, simp5_coh]; norm_num
  intro i
  have := A.grid_exact hc hk rfl hε le_rfl one_pos k (fun i => (one_mul _).symm)
    (by rw [hm]; linarith) i
  rw [one_mul, div_one] at this
  exact_mod_cast this

/-- The four limits in one statement: noise and finite precision, dense operators, the peeling capacity,
and the capacity of arbitrary decoders. -/
theorem superposition_limits :
    -- L1. Noise `ε` and arithmetic error `κ`: no wrong atom, error at most `2(ε+κ)/(1-(2s-1)μ)`
    (∀ (d N s : ℕ) (Φ : Matrix (Fin d) (Fin N) ℝ) (y e : Fin d → ℝ) (z : Fin N → ℝ) (ε κ : ℝ)
      (A : Impl Φ y s κ), Coherent Φ s → (supp z).card ≤ s → y = Φ *ᵥ z + e →
      (∀ i, |(Φᵀ *ᵥ e) i| ≤ ε) →
      A.support (stopAt Φ s (ε + κ)) s ⊆ supp z ∧
      ∀ i, |A.decode (stopAt Φ s (ε + κ)) s i - z i| ≤
        2 * (ε + κ) / (1 - (2 * (s : ℝ) - 1) * coherence Φ)) ∧
    -- L1. Zero error again for coefficients on a grid `q ℤ`
    (∀ (d N s : ℕ) (Φ : Matrix (Fin d) (Fin N) ℝ) (y e : Fin d → ℝ) (z : Fin N → ℝ) (ε κ q : ℝ)
      (A : Impl Φ y s κ) (k : Fin N → ℤ), Coherent Φ s → (supp z).card ≤ s → y = Φ *ᵥ z + e →
      (∀ i, |(Φᵀ *ᵥ e) i| ≤ ε) → 0 < q → (∀ i, z i = q * k i) →
      4 * (ε + κ) < q * (1 - (2 * (s : ℝ) - 1) * coherence Φ) →
      ∀ i, q * round (A.decode (stopAt Φ s (ε + κ)) s i / q) = z i) ∧
    -- L1. No decoder beats half of that bound
    (∀ (s : ℕ) (μ ε : ℝ), 1 ≤ s → 0 ≤ μ → 0 < 1 - (2 * (s : ℝ) - 1) * μ → 0 ≤ ε →
      ∃ Φ : Matrix (Fin (2 * s)) (Fin (2 * s)) ℝ, Coherent Φ s ∧ coherence Φ = μ ∧
      ∃ z z' e e', (supp z).card ≤ s ∧ (supp z').card ≤ s ∧
        (∀ i, |(Φᵀ *ᵥ e) i| ≤ ε) ∧ (∀ i, |(Φᵀ *ᵥ e') i| ≤ ε) ∧ Φ *ᵥ z + e = Φ *ᵥ z' + e' ∧
        ∀ (D : (Fin (2 * s) → ℝ) → Fin (2 * s) → ℝ) (i : Fin (2 * s)),
          ε / margin Φ s ≤ |D (Φ *ᵥ z + e) i - z i| ∨ ε / margin Φ s ≤ |D (Φ *ᵥ z + e) i - z' i|) ∧
    -- L2. Dense operators: any linear code shorter than `K m n` fails for every decoder
    (∀ (K m n M : ℕ) (E : (Fin K → Matrix (Fin m) (Fin n) ℝ) →ₗ[ℝ] (Fin M → ℝ)), M < K * (m * n) →
      (∀ D : (Fin M → ℝ) → Fin K → (Fin n → ℝ) → Fin m → ℝ, ∃ W l x, D (E W) l x ≠ W l *ᵥ x) ∧
      ∀ (D : (Fin M → ℝ) → Fin K → Matrix (Fin m) (Fin n) ℝ) (R : ℝ), 0 ≤ R →
        ∃ W, energy W = R ∧ R ≤ energy (D (E W) - W)) ∧
    -- L2. On average a linear code of `M` numbers for `D` loses the fraction `1 - M/D` ...
    (∀ (D M T : ℕ) (A : Matrix (Fin M) (Fin D) ℝ) (B : Matrix (Fin D) (Fin M) ℝ)
      (X : Matrix (Fin D) (Fin T) ℝ) (α : ℝ), 0 ≤ α →
      X * Xᵀ = α • (1 : Matrix (Fin D) (Fin D) ℝ) →
      (1 - (M : ℝ) / D) * ∑ t, ∑ i, X i t ^ 2 ≤
        ∑ t, ∑ i, ((B *ᵥ (A *ᵥ fun j => X j t)) i - X i t) ^ 2) ∧
    -- L2. ... and the readout of `S` scaled by `1/K` loses exactly `1 - 1/K`
    (∀ (K m n T : ℕ) (W : Fin K → Matrix (Fin m) (Fin n) ℝ) (l : Fin K) (X : Matrix (Fin n) (Fin T) ℝ)
      (α E : ℝ), X * Xᵀ = α • (1 : Matrix (Fin n) (Fin n) ℝ) → (∀ k, frobSq (W k) = E) →
      ∑ t, avg (fun c => ∑ i, (1 / (K : ℝ) * (superpose W c *ᵥ bindVec (c l) fun j => X j t) i -
          (W l *ᵥ fun j => X j t) i) ^ 2) =
        (1 - 1 / (K : ℝ)) * ∑ t, ∑ i, (W l *ᵥ fun j => X j t) i ^ 2) ∧
    -- L2. Mostly sparse operators: computable error bound
    (∀ (K m n N s : ℕ) (Φ : Matrix (Fin m) (Fin N) ℝ) (own : Fin N → Fin K)
      (Z : Fin K → Matrix (Fin N) (Fin n) ℝ) (R : Fin K → Matrix (Fin m) (Fin n) ℝ) (l : Fin K)
      (x : Fin n → ℝ) (c : Signs K n) (ε κ : ℝ)
      (A : Impl Φ (superpose (fun k => Φ * Z k + R k) c *ᵥ bindVec (c l) x) s κ), Coherent Φ s →
      (∀ k i j, own i ≠ k → Z k i j = 0) → (supp (codes own Z l c x)).card ≤ s → 0 ≤ ε → 0 ≤ κ →
      (∀ i, |(Φᵀ *ᵥ (superpose R c *ᵥ bindVec (c l) x)) i| ≤ ε) → ∀ a,
      |(Φ *ᵥ fun i => if own i = l then A.decode (stopAt Φ s (ε + κ)) s i else 0) a -
          ((Φ * Z l + R l) *ᵥ x) a| ≤ 2 * s * (ε + κ) / margin Φ s + |(R l *ᵥ x) a|) ∧
    -- L3. Peeling capacity: factor `2^m` in dimension `4^m` whenever `2s-1 < 2^m`
    (∀ m s : ℕ, m ≠ 0 → 2 * (s : ℝ) - 1 < 2 ^ m →
      ∃ Φ : Matrix (Fin ((2 ^ m) ^ 2)) (Fin ((2 ^ m) ^ 3)) ℝ, Coherent Φ s ∧
        ∀ z, (supp z).card ≤ s → ∀ T, s ≤ T → peel Φ (Φ *ᵥ z) T = z) ∧
    -- L3. An exact 100× answer: dimension 16384, `s ≤ 64`
    (∀ s : ℕ, 1 ≤ s →
      ((∃ N, 100 * 16384 ≤ N ∧ ∃ Φ : Matrix (Fin 16384) (Fin N) ℝ, Coherent Φ s) ↔ s ≤ 64)) ∧
    -- L4. Arbitrary decoders: possible iff `d ≥ 2s`, for every `N ≥ 2s`
    (∀ d N s : ℕ, 1 ≤ s → 2 * s ≤ N →
      ((∃ Φ : Matrix (Fin d) (Fin N) ℝ, UnitCols Φ ∧ ∃ D : (Fin d → ℝ) → Fin N → ℝ,
        ∀ z, (supp z).card ≤ s → D (Φ *ᵥ z) = z) ↔ 2 * s ≤ d)) := by
  refine ⟨fun d N s Φ y e z ε κ A h hz hy hε => ?_,
    fun d N s Φ y e z ε κ q A k h hz hy hε hq hk hs => A.grid_exact h hz hy hε le_rfl hq k hk hs,
    fun s μ ε hs hμ hB hε => noise_lower_bound hs hμ hB hε,
    fun K m n M E hM => ⟨dense_no_decoder E hM, fun D R hR => dense_worst_case E hM D hR⟩,
    fun D M T A B X α hα hX => ?_, fun K m n T W l X α E hX hW => scaled_readout_optimal W l X hX hW,
    fun K m n N s Φ own Z R l x c ε κ A h hZ hs h1 h2 hε a =>
      dense_remainder h own Z hZ R l x c hs h1 h2 hε A a,
    fun m s hm hs => bent_packing hm hs, fun s hs => hundredfold_exact hs,
    fun d N s hs hN => capacity_any_decoder hs hN⟩
  · obtain ⟨h1, h2, _⟩ := A.stable h hz hy hε le_rfl
    exact ⟨h1, h2⟩
  · simpa using dense_average_limit A B X hα hX

end Superposition

#print axioms Superposition.superposition_main
#print axioms Superposition.superposition_limits
#print axioms Superposition.peel_ordered
#print axioms Superposition.iht_never_exact
#print axioms Superposition.silu_leaks
#print axioms Superposition.operator_escape
#print axioms Superposition.capacity_necessary
#print axioms Superposition.hundredfold_sufficient
#print axioms Superposition.witness_drowned_tail
#print axioms Superposition.witness_operator
#print axioms Superposition.simp5_all
#print axioms Superposition.ico_ordered
#print axioms Superposition.stated_dominance_insufficient
#print axioms Superposition.largest_first_false
#print axioms Superposition.drowning_not_universal
#print axioms Superposition.snr_pointwise_false
#print axioms Superposition.uniform_condition_sharp
#print axioms Superposition.Impl.finds_all
#print axioms Superposition.word_noise
#print axioms Superposition.frame_noise
#print axioms Superposition.dense_part_noise
#print axioms Superposition.witness_noisy
#print axioms Superposition.hundredfold_sharp
#print axioms Superposition.noise_confusion
