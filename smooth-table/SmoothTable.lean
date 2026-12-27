import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic
import Mathlib.Topology.Order.Lattice

/-!
# Decoupled low-rank core + continuous, collision-safe lookup table

`F̃(x) = L* x + Δ_safe(φ(x))`, all of it closed-form finite linear algebra fitted once from `(X, Y, H)`.

* Part A  : `core`, `table`, `decoupled_optimal`, `decoupled_le_seq`, `decoupled_lt_iff`,
            `decoupled_lt_of_leakage`.
* Part B  : `sparsity`, `global_continuity`, `trust_region`, `safe_far_rate`, `safe_tendsto_zero`;
            gate: `gate_beats_both_iff`, `insample_ungated_optimal`, `wiener_optimal`,
            `no_universal_win`.
* Part C  : `blind_spot`, `w_*` (anti-leakage and all baselines), `anti_jump`.
* Limits  : `weights_not_C1`, `divergence_needs_bounded_mean`.

Sections 1–3 (Ky Fan, Eckart–Young, reduced-rank regression) are adapted from
`../joint-lowrank/JointLowRank.lean`, generalised to arbitrary finite index types.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace SmoothTable

section Part0
open Matrix Finset


/-! ## 1. Frobenius norm and orthogonal projections -/

section Frob
variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

/-- Squared Frobenius norm. -/
def frobSq (A : Matrix ι κ ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

/-- Frobenius norm. -/
noncomputable def frob (A : Matrix ι κ ℝ) : ℝ := √(frobSq A)

lemma frobSq_nonneg (A : Matrix ι κ ℝ) : 0 ≤ frobSq A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma frob_nonneg (A : Matrix ι κ ℝ) : 0 ≤ frob A := Real.sqrt_nonneg _

lemma frob_sq (A : Matrix ι κ ℝ) : frob A ^ 2 = frobSq A := Real.sq_sqrt (frobSq_nonneg A)

lemma frobSq_eq_trace (A : Matrix ι κ ℝ) : frobSq A = trace (A * Aᵀ) := by
  simp [frobSq, trace, Matrix.mul_apply, pow_two]

lemma frobSq_transpose (A : Matrix ι κ ℝ) : frobSq Aᵀ = frobSq A := by
  unfold frobSq; rw [sum_comm]; rfl

lemma frobSq_eq_trace' (A : Matrix ι κ ℝ) : frobSq A = trace (Aᵀ * A) := by
  rw [← frobSq_transpose, frobSq_eq_trace, transpose_transpose]

lemma frobSq_eq_zero {A : Matrix ι κ ℝ} (h : frobSq A = 0) : A = 0 := by
  ext i j
  have h1 := (sum_eq_zero_iff_of_nonneg
    (fun i _ => sum_nonneg fun j _ => sq_nonneg (A i j))).1 h i (mem_univ i)
  have h2 := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (A i j))).1 h1 j (mem_univ j)
  simpa using h2

lemma frob_eq_norm (A : Matrix ι κ ℝ) :
    frob A = ‖(WithLp.toLp 2 (fun p : ι × κ => A p.1 p.2) : EuclideanSpace ℝ (ι × κ))‖ := by
  rw [EuclideanSpace.norm_eq, frob, frobSq, Fintype.sum_prod_type]
  simp

lemma frob_add_le (A B : Matrix ι κ ℝ) : frob (A + B) ≤ frob A + frob B := by
  simp only [frob_eq_norm]
  exact norm_add_le (WithLp.toLp 2 (fun p : ι × κ => A p.1 p.2) : EuclideanSpace ℝ (ι × κ))
    (WithLp.toLp 2 (fun p : ι × κ => B p.1 p.2))

lemma frob_neg (A : Matrix ι κ ℝ) : frob (-A) = frob A := by simp [frob, frobSq]

lemma frobSq_mul_le (A : Matrix ι κ ℝ) (B : Matrix κ μ ℝ) :
    frobSq (A * B) ≤ frobSq A * frobSq B := by
  have : ∀ i j, (A * B) i j ^ 2 ≤ (∑ k, A i k ^ 2) * ∑ k, B k j ^ 2 := fun i j => by
    rw [Matrix.mul_apply]; exact sum_mul_sq_le_sq_mul_sq _ _ _
  calc frobSq (A * B) ≤ ∑ i, ∑ j, (∑ k, A i k ^ 2) * ∑ k, B k j ^ 2 :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => this i j
    _ = frobSq A * frobSq B := by
        simp only [← mul_sum, ← sum_mul, frobSq]
        rw [sum_comm (f := fun j k => B k j ^ 2)]

lemma frob_mul_le (A : Matrix ι κ ℝ) (B : Matrix κ μ ℝ) : frob (A * B) ≤ frob A * frob B := by
  unfold frob; rw [← Real.sqrt_mul (frobSq_nonneg A)]
  exact Real.sqrt_le_sqrt (frobSq_mul_le A B)

/-- Orthogonal projection matrices. -/
structure IsProj (P : Matrix ι ι ℝ) : Prop where
  symm : Pᵀ = P
  idem : P * P = P

lemma IsProj.frobSq_right {P : Matrix κ κ ℝ} (hP : IsProj P) (M : Matrix ι κ ℝ) :
    frobSq M = frobSq (M * P) + frobSq (M - M * P) := by
  simp only [frobSq_eq_trace, transpose_mul, transpose_sub, hP.symm]
  have e1 : M * P * (P * Mᵀ) = M * P * Mᵀ := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc M P P, hP.idem]
  have e2 : (M - M * P) * (Mᵀ - P * Mᵀ) = M * Mᵀ - M * P * Mᵀ := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, e1, ← Matrix.mul_assoc M P Mᵀ]; abel
  rw [e1, e2, trace_sub]; ring

lemma IsProj.frobSq_left {Q : Matrix ι ι ℝ} (hQ : IsProj Q) (M : Matrix ι κ ℝ) :
    frobSq M = frobSq (Q * M) + frobSq (M - Q * M) := by
  have := hQ.frobSq_right Mᵀ
  rw [← frobSq_transpose M, this, ← frobSq_transpose (Q * M), ← frobSq_transpose (M - Q * M)]
  simp [transpose_mul, hQ.symm]

lemma IsProj.frobSq_mul_le {P : Matrix κ κ ℝ} (hP : IsProj P) (M : Matrix ι κ ℝ) :
    frobSq (M * P) ≤ frobSq M := by
  rw [hP.frobSq_right M]; linarith [frobSq_nonneg (M - M * P)]

lemma IsProj.frobSq_mul_le' {Q : Matrix ι ι ℝ} (hQ : IsProj Q) (M : Matrix ι κ ℝ) :
    frobSq (Q * M) ≤ frobSq M := by
  rw [hQ.frobSq_left M]; linarith [frobSq_nonneg (M - Q * M)]

lemma IsProj.frobSq_sub_right {P : Matrix κ κ ℝ} (hP : IsProj P) (M : Matrix ι κ ℝ) :
    frobSq (M - M * P) = trace (Mᵀ * M) - trace (P * (Mᵀ * M)) := by
  have h1 := hP.frobSq_right M
  have h2 : frobSq (M * P) = trace (P * (Mᵀ * M)) := by
    rw [frobSq_eq_trace, transpose_mul, hP.symm, ← Matrix.mul_assoc, Matrix.mul_assoc M P P,
      hP.idem, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  rw [frobSq_eq_trace' M] at h1
  linarith

lemma IsProj.frobSq_sub_left {Q : Matrix ι ι ℝ} (hQ : IsProj Q) (M : Matrix ι κ ℝ) :
    frobSq (M - Q * M) = trace (M * Mᵀ) - trace (Q * (M * Mᵀ)) := by
  have := hQ.frobSq_sub_right Mᵀ
  rw [← frobSq_transpose]
  simpa [transpose_mul, hQ.symm] using this

end Frob

/-! ## 2. Spectral truncation (one symmetric eigendecomposition) -/

section Spectral
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Indices of the `r` largest eigenvalues (Mathlib sorts `eigenvalues₀` decreasingly). -/
noncomputable def topSet (ι : Type*) [Fintype ι] [DecidableEq ι] (r : ℕ) : Finset ι :=
  univ.filter fun i =>
    (((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i : Fin (Fintype.card ι)) : ℕ) < r

lemma card_topSet (r : ℕ) : (topSet ι r).card = min (Fintype.card ι) r := by
  rw [← Fin.card_filter_val_lt]
  refine card_bij (fun i _ => (Fintype.equivOfCardEq (Fintype.card_fin _)).symm i) ?_ ?_ ?_
  · intro i hi; simpa [topSet] using hi
  · intro i _ j _ h; simpa using h
  · intro k hk
    exact ⟨Fintype.equivOfCardEq (Fintype.card_fin _) k, by simpa [topSet] using hk, by simp⟩

lemma card_topSet_le (r : ℕ) : (topSet ι r).card ≤ r := by rw [card_topSet]; exact min_le_right _ _

lemma topSet_eq_univ {r : ℕ} (h : Fintype.card ι ≤ r) : topSet ι r = univ := by
  rw [← card_eq_iff_eq_univ, card_topSet, min_eq_left h]

open Classical in
/-- `∑_{j<r, λ_j≠0} λ_j⁻¹ v_j v_jᵀ`: inverse of `K` on its `r` leading eigenvectors. -/
noncomputable def topPinv (K : Matrix ι ι ℝ) (r : ℕ) : Matrix ι ι ℝ :=
  if h : K.IsHermitian then
    (h.eigenvectorUnitary : Matrix ι ι ℝ) *
      diagonal (fun i => if i ∈ topSet ι r then (h.eigenvalues i)⁻¹ else 0) *
      (h.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ
  else 0

open Classical in
/-- Sum of the `r` largest eigenvalues. -/
noncomputable def topSum (K : Matrix ι ι ℝ) (r : ℕ) : ℝ :=
  if h : K.IsHermitian then ∑ i ∈ topSet ι r, h.eigenvalues i else 0

/-- Sum of the discarded eigenvalues. -/
noncomputable def tail (K : Matrix ι ι ℝ) (r : ℕ) : ℝ := trace K - topSum K r

/-- Orthogonal projection onto the `r` leading eigenvectors (with nonzero eigenvalue). -/
noncomputable def topProj (K : Matrix ι ι ℝ) (r : ℕ) : Matrix ι ι ℝ := topPinv K r * K

/-- `V diag(f) Vᵀ`. -/
def conj (V : Matrix ι ι ℝ) (f : ι → ℝ) : Matrix ι ι ℝ := V * diagonal f * Vᵀ

lemma conj_mul {V : Matrix ι ι ℝ} (hV : Vᵀ * V = 1) (f h : ι → ℝ) :
    conj V f * conj V h = conj V (fun i => f i * h i) := by
  unfold conj
  calc V * diagonal f * Vᵀ * (V * diagonal h * Vᵀ)
      = V * diagonal f * (Vᵀ * V) * diagonal h * Vᵀ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hV, Matrix.mul_one, Matrix.mul_assoc V, diagonal_mul_diagonal]

lemma conj_transpose (V : Matrix ι ι ℝ) (f : ι → ℝ) : (conj V f)ᵀ = conj V f := by
  simp [conj, transpose_mul, Matrix.mul_assoc]

lemma trace_conj {V : Matrix ι ι ℝ} (hV : Vᵀ * V = 1) (f : ι → ℝ) :
    trace (conj V f) = ∑ i, f i := by
  rw [conj, trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul, trace_diagonal]

lemma rank_conj_le (V : Matrix ι ι ℝ) (f : ι → ℝ) (S : Finset ι) (hf : ∀ i, i ∉ S → f i = 0) :
    (conj V f).rank ≤ S.card := by
  refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
  rw [rank_diagonal, Fintype.card_subtype]
  refine card_le_card fun i hi => ?_
  by_contra h
  exact (mem_filter.1 hi).2 (hf i h)

lemma spectral_data {K : Matrix ι ι ℝ} (hK : K.PosSemidef) :
    ∃ (V : Matrix ι ι ℝ) (l : ι → ℝ), Vᵀ * V = 1 ∧ (∀ i, 0 ≤ l i) ∧ K = conj V l ∧
      (∀ r, topPinv K r = conj V (fun i => if i ∈ topSet ι r then (l i)⁻¹ else 0)) ∧
      (∀ r, topSum K r = ∑ i ∈ topSet ι r, l i) ∧
      (∀ r i j, i ∈ topSet ι r → j ∉ topSet ι r → l j ≤ l i) ∧
      K.rank = Fintype.card {i // l i ≠ 0} := by
  have h := hK.1
  refine ⟨(h.eigenvectorUnitary : Matrix ι ι ℝ), h.eigenvalues, ?_, hK.eigenvalues_nonneg, ?_,
    ?_, ?_, ?_, h.rank_eq_card_non_zero_eigs⟩
  · have := Unitary.coe_star_mul_self h.eigenvectorUnitary
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  · have := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [conj, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, Function.comp_def]
      using this
  · intro r; simp only [topPinv, dite_eq_left h, conj]
  · intro r; simp only [topSum, dite_eq_left h]
  · intro r i j hi hj
    refine h.eigenvalues₀_antitone ?_
    simp only [topSet, mem_filter, mem_univ, true_and, not_lt] at hi hj
    exact Fin.le_def.2 (hi.le.trans hj)

lemma topProj_eq {K : Matrix ι ι ℝ} {V : Matrix ι ι ℝ} {l : ι → ℝ} (hV : Vᵀ * V = 1)
    (hKV : K = conj V l) {r : ℕ}
    (hp : topPinv K r = conj V (fun i => if i ∈ topSet ι r then (l i)⁻¹ else 0)) :
    topProj K r = conj V (fun i => if i ∈ topSet ι r ∧ l i ≠ 0 then 1 else 0) := by
  rw [topProj, hp]; nth_rewrite 1 [hKV]; rw [conj_mul hV]
  congr 1; ext i
  by_cases h1 : i ∈ topSet ι r <;> by_cases h2 : l i = 0 <;> simp [h1, h2]

lemma isProj_topProj {K : Matrix ι ι ℝ} (hK : K.PosSemidef) (r : ℕ) : IsProj (topProj K r) := by
  obtain ⟨V, l, hV, -, hKV, hp, -⟩ := spectral_data hK
  rw [topProj_eq hV hKV (hp r)]
  refine ⟨conj_transpose _ _, ?_⟩
  rw [conj_mul hV]; congr 1; ext i; split_ifs <;> simp

lemma rank_topPinv_le {K : Matrix ι ι ℝ} (hK : K.PosSemidef) (r : ℕ) : (topPinv K r).rank ≤ r := by
  obtain ⟨V, l, -, -, -, hp, -⟩ := spectral_data hK
  rw [hp r]
  exact (rank_conj_le _ _ (topSet ι r) fun i hi => by simp [hi]).trans (card_topSet_le r)

lemma trace_topProj_mul {K : Matrix ι ι ℝ} (hK : K.PosSemidef) (r : ℕ) :
    trace (topProj K r * K) = topSum K r := by
  obtain ⟨V, l, hV, -, hKV, hp, hs, -⟩ := spectral_data hK
  rw [topProj_eq hV hKV (hp r), hs r]; nth_rewrite 1 [hKV]
  rw [conj_mul hV, trace_conj hV, ← sum_filter_add_sum_filter_not univ (· ∈ topSet ι r)]
  have h1 : ∑ i ∈ univ.filter (· ∉ topSet ι r),
      (if i ∈ topSet ι r ∧ l i ≠ 0 then (1:ℝ) else 0) * l i = 0 :=
    sum_eq_zero fun i hi => by simp [(mem_filter.1 hi).2]
  rw [h1, add_zero, filter_mem_eq_inter, univ_inter]
  refine sum_congr rfl fun i hi => ?_
  by_cases h2 : l i = 0 <;> simp [hi, h2]

/-- **Ky Fan inequality**: no orthogonal projection of rank `≤ r` captures more than `topSum`. -/
lemma kyFan {K Q : Matrix ι ι ℝ} (hK : K.PosSemidef) (hQ : IsProj Q) {r : ℕ}
    (hr : trace Q ≤ r) : trace (Q * K) ≤ topSum K r := by
  obtain ⟨V, l, hV, hl, hKV, -, hs, hmono, -⟩ := spectral_data hK
  have hV' : V * Vᵀ = 1 := mul_eq_one_comm.1 hV
  set R := Vᵀ * Q * V with hR
  have hRs : Rᵀ = R := by simp [hR, transpose_mul, hQ.symm, Matrix.mul_assoc]
  have hRi : R * R = R := by
    calc Vᵀ * Q * V * (Vᵀ * Q * V) = Vᵀ * Q * (V * Vᵀ) * Q * V := by simp only [Matrix.mul_assoc]
      _ = Vᵀ * (Q * Q) * V := by rw [hV']; simp only [Matrix.mul_assoc, Matrix.one_mul]
      _ = R := by rw [hQ.idem]
  have hq : ∀ i, R i i = ∑ k, R i k ^ 2 := fun i => by
    conv_lhs => rw [← hRi, Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    have : R k i = R i k := by conv_lhs => rw [← hRs, transpose_apply]
    rw [this, pow_two]
  have hq0 : ∀ i, 0 ≤ R i i := fun i => by rw [hq]; exact sum_nonneg fun _ _ => sq_nonneg _
  have hq1 : ∀ i, R i i ≤ 1 := fun i => by
    have : R i i ^ 2 ≤ R i i := by
      conv_rhs => rw [hq]
      exact single_le_sum (f := fun k => R i k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    nlinarith [hq0 i]
  have htr : ∑ i, R i i ≤ r := by
    have : trace R = trace Q := by
      rw [hR, trace_mul_comm, ← Matrix.mul_assoc, hV', Matrix.one_mul]
    simpa [trace] using this.le.trans hr
  have hval : trace (Q * K) = ∑ i, R i i * l i := by
    have : trace (Q * K) = trace (R * diagonal l) := by
      rw [hKV, conj, ← Matrix.mul_assoc, trace_mul_comm, hR]; simp only [Matrix.mul_assoc]
    rw [this]; simp [trace, mul_diagonal]
  rw [hval, hs r]
  set S := topSet ι r
  have hsplit : ∑ i, R i i * l i = ∑ i ∈ S, R i i * l i + ∑ i ∈ Sᶜ, R i i * l i :=
    (sum_add_sum_compl S _).symm
  have hsplit' : ∑ i, R i i = ∑ i ∈ S, R i i + ∑ i ∈ Sᶜ, R i i := (sum_add_sum_compl S _).symm
  rcases Sᶜ.eq_empty_or_nonempty with he | hne
  · rw [hsplit, he, sum_empty, add_zero]
    exact sum_le_sum fun i _ => by nlinarith [hq1 i, hl i]
  · obtain ⟨j, hj, hjmax⟩ := exists_max_image Sᶜ l hne
    have hj' : j ∉ S := mem_compl.1 hj
    have hcard : (S.card : ℝ) = r := by
      have h1 : S.card < Fintype.card ι := by
        rw [← card_univ]; exact card_lt_card ⟨subset_univ _, fun h => hj' (h (mem_univ j))⟩
      have h2 : S.card = min (Fintype.card ι) r := card_topSet r
      have : S.card = r := by omega
      exact_mod_cast this
    have h1 : ∑ i ∈ Sᶜ, R i i * l i ≤ (∑ i ∈ Sᶜ, R i i) * l j := by
      rw [sum_mul]
      exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hjmax i hi) (hq0 i)
    have h2 : (∑ i ∈ S, (1 - R i i)) * l j ≤ ∑ i ∈ S, (1 - R i i) * l i := by
      rw [sum_mul]
      exact sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (hmono r i j hi hj') (by linarith [hq1 i])
    have h3 : ∑ i ∈ S, (1 - R i i) = r - ∑ i ∈ S, R i i := by
      rw [sum_sub_distrib]; simp [hcard]
    have h4 : ∑ i ∈ S, (1 - R i i) * l i = ∑ i ∈ S, l i - ∑ i ∈ S, R i i * l i := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    rw [h3, h4] at h2
    have h5 : ∑ i ∈ Sᶜ, R i i ≤ r - ∑ i ∈ S, R i i := by linarith
    have h6 := mul_le_mul_of_nonneg_right h5 (hl j)
    linarith

lemma tail_le {K Q : Matrix ι ι ℝ} (hK : K.PosSemidef) (hQ : IsProj Q) {r : ℕ}
    (hr : trace Q ≤ r) : tail K r ≤ trace K - trace (Q * K) := by
  unfold tail; linarith [kyFan hK hQ hr]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma posSemidef_mul_transpose (B : Matrix ι κ ℝ) : (B * Bᵀ).PosSemidef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose B

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma posSemidef_transpose_mul (B : Matrix κ ι ℝ) : (Bᵀ * B).PosSemidef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self B

omit [DecidableEq κ] in
/-- Facts about the full pseudo-inverse of `B Bᵀ`. -/
lemma pinv_facts (B : Matrix ι κ ℝ) {r : ℕ} (hr : Fintype.card ι ≤ r) :
    (topPinv (B * Bᵀ) r)ᵀ = topPinv (B * Bᵀ) r ∧
    topPinv (B * Bᵀ) r * (B * Bᵀ) * topPinv (B * Bᵀ) r = topPinv (B * Bᵀ) r ∧
    (B * Bᵀ) * topPinv (B * Bᵀ) r = topProj (B * Bᵀ) r ∧
    topProj (B * Bᵀ) r * B = B ∧
    trace (topProj (B * Bᵀ) r) = B.rank := by
  have hK := posSemidef_mul_transpose B
  have hPr := isProj_topProj hK r
  have hts := trace_topProj_mul hK r
  have hrk := rank_self_mul_transpose B
  obtain ⟨V, l, hV, hl, hKV, hp, hs, hmono, hrank⟩ := spectral_data hK
  have hu := topSet_eq_univ hr
  have hPeq := topProj_eq hV hKV (hp r)
  have hp' := hp r
  simp only [hu, mem_univ, ite_true, true_and] at hp' hPeq
  have hsum : topSum (B * Bᵀ) r = trace (B * Bᵀ) := by
    rw [hs r, hu]; conv_rhs => rw [hKV]
    rw [trace_conj hV]
  refine ⟨by rw [hp', conj_transpose], ?_, ?_, ?_, ?_⟩
  · rw [show topPinv (B * Bᵀ) r * (B * Bᵀ) = topProj (B * Bᵀ) r from rfl, hPeq, hp', conj_mul hV]
    congr 1; ext i; by_cases h : l i = 0 <;> simp [h]
  · rw [hPeq, hp']; nth_rewrite 1 [hKV]; rw [conj_mul hV]
    congr 1; ext i; by_cases h : l i = 0 <;> simp [h]
  · have h0 := hPr.frobSq_sub_left B
    rw [hts, hsum, sub_self] at h0
    exact (sub_eq_zero.1 (frobSq_eq_zero h0)).symm
  · rw [hPeq, trace_conj hV, ← hrk, hrank, Fintype.card_subtype]
    simp [sum_ite]

/-- **Eckart–Young lower bound** (column form). -/
lemma eckartYoung (A B : Matrix ι κ ℝ) {r : ℕ} (hB : B.rank ≤ r) :
    frobSq A - topSum (A * Aᵀ) r ≤ frobSq (A - B) := by
  obtain ⟨-, -, -, hQB, htr⟩ := pinv_facts B (le_refl (Fintype.card ι))
  have hQ := isProj_topProj (posSemidef_mul_transpose B) (Fintype.card ι)
  set Q := topProj (B * Bᵀ) (Fintype.card ι)
  have h1 := hQ.frobSq_left (A - B)
  have e : A - B - Q * (A - B) = A - Q * A := by rw [Matrix.mul_sub, hQB]; abel
  rw [e, hQ.frobSq_sub_left A, ← frobSq_eq_trace] at h1
  have h2 := kyFan (posSemidef_mul_transpose A) hQ (r := r) (by rw [htr]; exact_mod_cast hB)
  linarith [frobSq_nonneg (Q * (A - B))]

/-- **Eckart–Young lower bound** (row form). -/
lemma eckartYoung' (A B : Matrix κ ι ℝ) {r : ℕ} (hB : B.rank ≤ r) :
    frobSq A - topSum (Aᵀ * A) r ≤ frobSq (A - B) := by
  have := eckartYoung Aᵀ Bᵀ (r := r) (by rwa [rank_transpose])
  rwa [transpose_transpose, ← transpose_sub, frobSq_transpose, frobSq_transpose] at this

end Spectral

/-! ## 3. Closed-form reduced-rank regression -/

section RRR
variable {δ π ν : Type*} [Fintype δ] [DecidableEq δ] [Fintype π] [DecidableEq π]
  [Fintype ν] [DecidableEq ν]

/-- `Y Φᵀ (ΦΦᵀ)⁺`: the unconstrained least-squares solution. -/
noncomputable def lsq (Y : Matrix δ ν ℝ) (Φ : Matrix π ν ℝ) :
    Matrix δ π ℝ := Y * Φᵀ * topPinv (Φ * Φᵀ) (Fintype.card π)

/-- `Y Π_Φ Yᵀ`, where `Π_Φ` is the orthogonal projection onto the row space of `Φ`. -/
noncomputable def capGram (Y : Matrix δ ν ℝ) (Φ : Matrix π ν ℝ) :
    Matrix δ δ ℝ := lsq Y Φ * Φ * Yᵀ

/-- Closed-form rank-`≤ r` least-squares refit. -/
noncomputable def refit (Y : Matrix δ ν ℝ) (Φ : Matrix π ν ℝ) (r : ℕ) :
    Matrix δ π ℝ := topProj (capGram Y Φ) r * lsq Y Φ

/-- Energy of the target captured by rank-`r` readouts of the features `Φ`. -/
noncomputable def captured (Y : Matrix δ ν ℝ) (Φ : Matrix π ν ℝ)
    (r : ℕ) : ℝ := topSum (capGram Y Φ) r

lemma refit_core (Y : Matrix δ ν ℝ) (Φ : Matrix π ν ℝ) :
    ∃ P : Matrix ν ν ℝ, IsProj P ∧ Φ * P = Φ ∧ lsq Y Φ * Φ = Y * P ∧
      capGram Y Φ = (Y * P) * (Y * P)ᵀ := by
  obtain ⟨h1, h2, h3, h4, -⟩ := pinv_facts Φ (r := Fintype.card π) le_rfl
  set Z := topPinv (Φ * Φᵀ) (Fintype.card π)
  have hP : IsProj (Φᵀ * Z * Φ) := by
    refine ⟨by simp [transpose_mul, h1, Matrix.mul_assoc], ?_⟩
    calc Φᵀ * Z * Φ * (Φᵀ * Z * Φ) = Φᵀ * (Z * (Φ * Φᵀ) * Z) * Φ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h2]
  have hY : lsq Y Φ * Φ = Y * (Φᵀ * Z * Φ) := by
    change Y * Φᵀ * Z * Φ = _; simp only [Matrix.mul_assoc]
  refine ⟨Φᵀ * Z * Φ, hP, ?_, hY, ?_⟩
  · calc Φ * (Φᵀ * Z * Φ) = Φ * Φᵀ * Z * Φ := by simp only [Matrix.mul_assoc]
      _ = Φ := by rw [h3, h4]
  · rw [capGram, hY]
    generalize Φᵀ * Z * Φ = P at hP
    rw [transpose_mul, hP.symm, ← Matrix.mul_assoc, Matrix.mul_assoc Y P P, hP.idem]

lemma capGram_posSemidef (Y : Matrix δ ν ℝ) (Φ : Matrix π ν ℝ) :
    (capGram Y Φ).PosSemidef := by
  obtain ⟨P, -, -, -, h⟩ := refit_core Y Φ
  rw [h]; exact posSemidef_mul_transpose _

lemma rank_refit_le (Y : Matrix δ ν ℝ) (Φ : Matrix π ν ℝ) (r : ℕ) :
    (refit Y Φ r).rank ≤ r :=
  (rank_mul_le_left _ _).trans ((rank_mul_le_left _ _).trans
    (rank_topPinv_le (capGram_posSemidef Y Φ) r))

/-- Exact residual of the refit. -/
lemma refit_error (Y : Matrix δ ν ℝ) (Φ : Matrix π ν ℝ) (r : ℕ) :
    frobSq (Y - refit Y Φ r * Φ) = frobSq Y - captured Y Φ r := by
  have hQ := isProj_topProj (capGram_posSemidef Y Φ) r
  have ht := trace_topProj_mul (capGram_posSemidef Y Φ) r
  obtain ⟨P, hP, hΦ, hY, hG⟩ := refit_core Y Φ
  have h1 := hP.frobSq_right (Y - refit Y Φ r * Φ)
  have h2 := hP.frobSq_right Y
  have e0 : refit Y Φ r * Φ = topProj (capGram Y Φ) r * (Y * P) := by
    rw [refit, Matrix.mul_assoc, hY]
  have e1 : (Y - refit Y Φ r * Φ) * P = Y * P - topProj (capGram Y Φ) r * (Y * P) := by
    rw [Matrix.sub_mul, Matrix.mul_assoc _ Φ P, hΦ, e0]
  have e2 : Y - refit Y Φ r * Φ - (Y - refit Y Φ r * Φ) * P = Y - Y * P := by
    rw [e1, e0]; abel
  rw [e2, e1, hQ.frobSq_sub_left, ← frobSq_eq_trace, ← hG, ht] at h1
  unfold captured; linarith

/-- The refit is optimal among all readouts of rank `≤ r`. -/
lemma refit_optimal (Y : Matrix δ ν ℝ) (Φ : Matrix π ν ℝ) {r : ℕ}
    (C : Matrix δ π ℝ) (hC : C.rank ≤ r) :
    frobSq Y - captured Y Φ r ≤ frobSq (Y - C * Φ) := by
  obtain ⟨P, hP, hΦ, hY, hG⟩ := refit_core Y Φ
  have h1 := hP.frobSq_right (Y - C * Φ)
  have h2 := hP.frobSq_right Y
  have e1 : (Y - C * Φ) * P = Y * P - C * Φ := by rw [Matrix.sub_mul, Matrix.mul_assoc C, hΦ]
  have e2 : Y - C * Φ - (Y - C * Φ) * P = Y - Y * P := by rw [e1]; abel
  have h3 := eckartYoung (Y * P) (C * Φ) (r := r) ((rank_mul_le_left _ _).trans hC)
  rw [e2, e1] at h1
  rw [← hG] at h3
  unfold captured; linarith

end RRR

end Part0

section Part1
open Matrix Finset


/-! ## 4. Reduced-rank regression: equality case, stationarity, uniqueness -/

section Equality
variable {δ π ν : Type*} [Fintype δ] [DecidableEq δ] [Fintype π] [DecidableEq π]
  [Fintype ν] [DecidableEq ν]

/-- `C` is an optimal rank-`≤ r` coefficient matrix for `‖Y - C Φ‖²`. -/
def IsOpt (Y : Matrix δ ν ℝ) (Φ : Matrix π ν ℝ) (r : ℕ) (C : Matrix δ π ℝ) : Prop :=
  C.rank ≤ r ∧ ∀ C' : Matrix δ π ℝ, C'.rank ≤ r → frobSq (Y - C * Φ) ≤ frobSq (Y - C' * Φ)

lemma refit_isOpt (Y : Matrix δ ν ℝ) (Φ : Matrix π ν ℝ) (r : ℕ) : IsOpt Y Φ r (refit Y Φ r) :=
  ⟨rank_refit_le Y Φ r, fun C' h => by rw [refit_error]; exact refit_optimal Y Φ C' h⟩

lemma isOpt_iff_error {Y : Matrix δ ν ℝ} {Φ : Matrix π ν ℝ} {r : ℕ} {C : Matrix δ π ℝ}
    (hC : C.rank ≤ r) : IsOpt Y Φ r C ↔ frobSq (Y - C * Φ) = frobSq Y - captured Y Φ r := by
  refine ⟨fun h => le_antisymm ?_ (refit_optimal Y Φ C hC), fun h => ⟨hC, fun C' h' => ?_⟩⟩
  · rw [← refit_error]; exact h.2 _ (rank_refit_le Y Φ r)
  · rw [h]; exact refit_optimal Y Φ C' h'

/-- **Exact description of all optimal rank-`≤ r` fits**: `C Φ` is a leading spectral projection of
the unconstrained fit (ties included). -/
lemma isOpt_iff_spectral {Y : Matrix δ ν ℝ} {Φ : Matrix π ν ℝ} {r : ℕ} {C : Matrix δ π ℝ}
    (hC : C.rank ≤ r) : IsOpt Y Φ r C ↔ ∃ Q : Matrix δ δ ℝ, IsProj Q ∧ trace Q ≤ r ∧
      trace (Q * capGram Y Φ) = topSum (capGram Y Φ) r ∧ C * Φ = Q * (lsq Y Φ * Φ) := by
  rw [isOpt_iff_error hC]
  obtain ⟨P, hP, hΦ, hY, hG⟩ := refit_core Y Φ
  have h1 := hP.frobSq_right (Y - C * Φ)
  have h2 := hP.frobSq_right Y
  have e1 : (Y - C * Φ) * P = Y * P - C * Φ := by rw [Matrix.sub_mul, Matrix.mul_assoc C, hΦ]
  have e2 : Y - C * Φ - (Y - C * Φ) * P = Y - Y * P := by rw [e1]; abel
  rw [e2, e1] at h1
  rw [hY, hG]
  have hcap : captured Y Φ r = topSum ((Y * P) * (Y * P)ᵀ) r := by rw [captured, hG]
  rw [hcap]
  generalize Y * P = A at *
  constructor
  · intro h
    obtain ⟨-, -, -, hQC, htr⟩ := pinv_facts (C * Φ) (le_refl (Fintype.card δ))
    have hQ := isProj_topProj (posSemidef_mul_transpose (C * Φ)) (Fintype.card δ)
    set Q := topProj ((C * Φ) * (C * Φ)ᵀ) (Fintype.card δ)
    have hrk : trace Q ≤ r := by
      rw [htr]; exact_mod_cast (rank_mul_le_left C Φ).trans hC
    have h3 := hQ.frobSq_left (A - C * Φ)
    have e3 : A - C * Φ - Q * (A - C * Φ) = A - Q * A := by rw [Matrix.mul_sub, hQC]; abel
    have e4 : Q * (A - C * Φ) = Q * A - C * Φ := by rw [Matrix.mul_sub, hQC]
    rw [e3, e4, hQ.frobSq_sub_left A, ← frobSq_eq_trace] at h3
    have h4 := kyFan (posSemidef_mul_transpose A) hQ hrk
    have h5 := frobSq_nonneg (Q * A - C * Φ)
    refine ⟨Q, hQ, hrk, by linarith, ?_⟩
    exact (sub_eq_zero.1 (frobSq_eq_zero (by linarith))).symm
  · rintro ⟨Q, hQ, -, ht, hCQ⟩
    rw [hCQ, hQ.frobSq_sub_left A, ht, ← frobSq_eq_trace] at h1
    rw [hCQ]; linarith

/-- If `t = 0` minimises `‖A - t B‖²`, then `⟨A, B⟩ = 0`. -/
lemma inner_eq_zero_of_min {A B : Matrix δ ν ℝ} (h : ∀ t : ℝ, frobSq A ≤ frobSq (A - t • B)) :
    trace (A * Bᵀ) = 0 := by
  have e : ∀ t : ℝ, frobSq (A - t • B) = frobSq A - 2 * t * trace (A * Bᵀ) + t ^ 2 * frobSq B := by
    intro t
    simp only [frobSq, trace, diag_apply, Matrix.mul_apply, transpose_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  set s := trace (A * Bᵀ)
  have hB := frobSq_nonneg B
  have h1 := h (s / (frobSq B + 1))
  rw [e] at h1
  by_contra hs
  have hs2 : 0 < s ^ 2 := by positivity
  have h2 : 2 * (s / (frobSq B + 1)) * s - (s / (frobSq B + 1)) ^ 2 * frobSq B
      = s ^ 2 * (frobSq B + 2) / (frobSq B + 1) ^ 2 := by field_simp; ring
  have h3 : 0 < s ^ 2 * (frobSq B + 2) / (frobSq B + 1) ^ 2 := by positivity
  linarith

/-- First-order conditions at a rank-constrained optimum. -/
lemma IsOpt.stationary {Y : Matrix δ ν ℝ} {Φ : Matrix π ν ℝ} {r : ℕ} {C : Matrix δ π ℝ}
    (h : IsOpt Y Φ r C) : (Y - C * Φ) * (C * Φ)ᵀ = 0 ∧ Cᵀ * (Y - C * Φ) * Φᵀ = 0 := by
  constructor
  · set D := (Y - C * Φ) * (C * Φ)ᵀ with hD
    refine frobSq_eq_zero ?_
    have := inner_eq_zero_of_min (A := Y - C * Φ) (B := D * (C * Φ)) fun t => by
      have h1 := h.2 ((1 + t • D) * C) ((rank_mul_le_right _ _).trans h.1)
      have e : Y - (1 + t • D) * C * Φ = Y - C * Φ - t • (D * (C * Φ)) := by
        rw [Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.mul_assoc D]; abel
      rwa [e] at h1
    rw [transpose_mul, ← Matrix.mul_assoc, ← hD] at this
    rw [frobSq_eq_trace, this]
  · set D := Cᵀ * (Y - C * Φ) * Φᵀ with hD
    refine frobSq_eq_zero ?_
    have := inner_eq_zero_of_min (A := Y - C * Φ) (B := C * D * Φ) fun t => by
      have h1 := h.2 (C * (1 + t • D)) ((rank_mul_le_left _ _).trans h.1)
      have e : Y - C * (1 + t • D) * Φ = Y - C * Φ - t • (C * D * Φ) := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]; abel
      rwa [e] at h1
    have e2 : trace ((Y - C * Φ) * (C * D * Φ)ᵀ) = trace (D * Dᵀ) := by
      rw [transpose_mul, transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hD]
    rw [frobSq_eq_trace, ← e2, this]

/-- Pythagoras at a solution of the normal equations. -/
lemma frobSq_of_normal {Y : Matrix δ ν ℝ} {Φ : Matrix π ν ℝ} {C : Matrix δ π ℝ}
    (hn : (Y - C * Φ) * Φᵀ = 0) (C' : Matrix δ π ℝ) :
    frobSq (Y - C' * Φ) = frobSq (Y - C * Φ) + frobSq ((C - C') * Φ) := by
  have e : Y - C' * Φ = (Y - C * Φ) + (C - C') * Φ := by rw [Matrix.sub_mul]; abel
  have h0 : (Y - C * Φ) * ((C - C') * Φ)ᵀ = 0 := by
    rw [transpose_mul, ← Matrix.mul_assoc, hn, Matrix.zero_mul]
  have h0' : (C - C') * Φ * (Y - C * Φ)ᵀ = 0 := by
    have := congrArg transpose h0
    simpa [transpose_mul] using this
  rw [e]
  simp only [frobSq_eq_trace]
  rw [transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h0, h0', add_zero, zero_add,
    trace_add]

/-- A normal-equation solution of admissible rank is *the* closed-form solution when `Φ` has full
row rank. -/
lemma refit_unique {Y : Matrix δ ν ℝ} {Φ : Matrix π ν ℝ} {r : ℕ} {C : Matrix δ π ℝ}
    (hr : C.rank ≤ r) (hn : (Y - C * Φ) * Φᵀ = 0)
    (hinj : ∀ D : Matrix δ π ℝ, D * Φ = 0 → D = 0) : refit Y Φ r = C := by
  have h1 := (refit_isOpt Y Φ r).2 C hr
  rw [frobSq_of_normal hn (refit Y Φ r)] at h1
  have h2 := frobSq_nonneg ((C - refit Y Φ r) * Φ)
  exact (sub_eq_zero.1 (hinj _ (frobSq_eq_zero (by linarith)))).symm

/-- Without an active rank constraint, optimality is the normal equation. -/
lemma isOpt_iff_normal {Y : Matrix δ ν ℝ} {Φ : Matrix π ν ℝ} {r : ℕ} {C : Matrix δ π ℝ}
    (hr : Fintype.card δ ≤ r ∨ Fintype.card π ≤ r) :
    IsOpt Y Φ r C ↔ (Y - C * Φ) * Φᵀ = 0 := by
  have hall : ∀ C' : Matrix δ π ℝ, C'.rank ≤ r := fun C' =>
    hr.elim (rank_le_card_height C').trans (rank_le_card_width C').trans
  refine ⟨fun h => ?_, fun hn => ⟨hall C, fun C' _ => ?_⟩⟩
  · set D := (Y - C * Φ) * Φᵀ with hD
    refine frobSq_eq_zero ?_
    have := inner_eq_zero_of_min (A := Y - C * Φ) (B := D * Φ) fun t => by
      have h1 := h.2 (C + t • D) (hall _)
      have e : Y - (C + t • D) * Φ = Y - C * Φ - t • (D * Φ) := by
        rw [Matrix.add_mul, Matrix.smul_mul]; abel
      rwa [e] at h1
    rw [transpose_mul, ← Matrix.mul_assoc, ← hD] at this
    rw [frobSq_eq_trace, this]
  · rw [frobSq_of_normal hn C']; linarith [frobSq_nonneg ((C - C') * Φ)]

end Equality

/-! ## 5. Part A: the decoupled core–table split -/

section PartA
variable {δ ξ β ν : Type*} [Fintype δ] [DecidableEq δ] [Fintype ξ] [DecidableEq ξ]
  [Fintype β] [DecidableEq β] [Fintype ν] [DecidableEq ν]

/-- `H` is a bucket indicator matrix: entries in `{0,1}`, exactly one `1` per column, no empty
bucket. -/
structure IsPartition (H : Matrix β ν ℝ) : Prop where
  zero_one : ∀ b i, H b i = 0 ∨ H b i = 1
  one_bucket : ∀ i, ∃! b, H b i = 1
  nonempty : ∀ b, ∃ i, H b i = 1

/-- Number of samples in a bucket. -/
def size (H : Matrix β ν ℝ) (b : β) : ℝ := ∑ i, H b i

lemma IsPartition.nonneg {H : Matrix β ν ℝ} (h : IsPartition H) (b : β) (i : ν) : 0 ≤ H b i := by
  rcases h.zero_one b i with h | h <;> rw [h]; exact zero_le_one

lemma IsPartition.size_pos {H : Matrix β ν ℝ} (h : IsPartition H) (b : β) : 0 < size H b := by
  obtain ⟨i, hi⟩ := h.nonempty b
  exact sum_pos' (fun i _ => h.nonneg b i) ⟨i, mem_univ i, by rw [hi]; exact one_pos⟩

lemma IsPartition.gram {H : Matrix β ν ℝ} (h : IsPartition H) :
    H * Hᵀ = diagonal (size H) := by
  ext b c
  rw [Matrix.mul_apply, diagonal_apply]
  split_ifs with hbc
  · subst hbc
    exact sum_congr rfl fun i _ => by
      rcases h.zero_one b i with h | h <;> simp [h]
  · refine sum_eq_zero fun i _ => ?_
    rcases h.zero_one b i with h1 | h1 <;> rcases h.zero_one c i with h2 | h2 <;> simp [h1, h2]
    exact hbc ((h.one_bucket i).unique h1 h2)

lemma IsPartition.gram_inv {H : Matrix β ν ℝ} (h : IsPartition H) :
    (H * Hᵀ)⁻¹ = diagonal fun b => (size H b)⁻¹ := by
  rw [h.gram]
  refine inv_eq_right_inv ?_
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext b; exact mul_inv_cancel₀ (h.size_pos b).ne'

/-- With fewer buckets than samples, two different samples share a bucket. -/
lemma IsPartition.collision {H : Matrix β ν ℝ} (h : IsPartition H)
    (hlt : Fintype.card β < Fintype.card ν) : ∃ i j, i ≠ j ∧ ∃ b, H b i = 1 ∧ H b j = 1 := by
  choose f hf _ using fun i => h.one_bucket i
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  exact ⟨i, j, hij, f i, hf i, he ▸ hf j⟩

/-- `P_H = Hᵀ (H Hᵀ)⁻¹ H`. -/
noncomputable def bucketProj (H : Matrix β ν ℝ) : Matrix ν ν ℝ := Hᵀ * (H * Hᵀ)⁻¹ * H

/-- `P_H^⊥ = I - P_H`. -/
noncomputable def bucketPerp (H : Matrix β ν ℝ) : Matrix ν ν ℝ := 1 - bucketProj H

/-- Bucket averages of the columns of `A`. -/
noncomputable def bucketMean {α : Type*} (A : Matrix α ν ℝ) (H : Matrix β ν ℝ) : Matrix α β ℝ :=
  A * Hᵀ * (H * Hᵀ)⁻¹

lemma bucketMean_apply {α : Type*} {H : Matrix β ν ℝ} (h : IsPartition H) (A : Matrix α ν ℝ)
    (s : α) (b : β) : bucketMean A H s b = (∑ i, A s i * H b i) / size H b := by
  rw [bucketMean, h.gram_inv, mul_diagonal, Matrix.mul_apply, div_eq_mul_inv]; rfl

lemma IsPartition.mul_proj {H : Matrix β ν ℝ} (h : IsPartition H) : H * bucketProj H = H := by
  have hu : IsUnit (H * Hᵀ).det := by
    rw [h.gram, det_diagonal]
    exact (prod_ne_zero_iff.2 fun b _ => (h.size_pos b).ne').isUnit
  rw [bucketProj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul]

lemma IsPartition.isProj {H : Matrix β ν ℝ} (h : IsPartition H) : IsProj (bucketProj H) := by
  refine ⟨?_, ?_⟩
  · rw [bucketProj, h.gram_inv]; simp [transpose_mul, Matrix.mul_assoc]
  · nth_rewrite 1 [bucketProj]; rw [Matrix.mul_assoc, h.mul_proj]; rfl

lemma IsPartition.isProj_perp {H : Matrix β ν ℝ} (h : IsPartition H) :
    IsProj (bucketPerp H) := by
  have := h.isProj
  refine ⟨by rw [bucketPerp, transpose_sub, transpose_one, this.symm], ?_⟩
  rw [bucketPerp, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, this.idem]; simp

lemma IsPartition.mul_perp {H : Matrix β ν ℝ} (h : IsPartition H) : H * bucketPerp H = 0 := by
  rw [bucketPerp, Matrix.mul_sub, h.mul_proj, Matrix.mul_one, sub_self]

lemma mul_perp_apply {α : Type*} (A : Matrix α ν ℝ) (H : Matrix β ν ℝ) :
    A * bucketPerp H = A - bucketMean A H * H := by
  rw [bucketPerp, Matrix.mul_sub, Matrix.mul_one, bucketProj, bucketMean]
  simp only [Matrix.mul_assoc]

/-- The joint objective `‖Y - L X - T H‖_F²`. -/
def jointErr (Y : Matrix δ ν ℝ) (X : Matrix ξ ν ℝ) (H : Matrix β ν ℝ) (L : Matrix δ ξ ℝ)
    (T : Matrix δ β ℝ) : ℝ := frobSq (Y - L * X - T * H)

/-- `T(L) = (Y - L X) Hᵀ (H Hᵀ)⁻¹`: the best table for a given core. -/
noncomputable def table (Y : Matrix δ ν ℝ) (X : Matrix ξ ν ℝ) (H : Matrix β ν ℝ)
    (L : Matrix δ ξ ℝ) : Matrix δ β ℝ := (Y - L * X) * Hᵀ * (H * Hᵀ)⁻¹

/-- `L* = ` closed-form reduced-rank regression of `Y P_H^⊥` on `X P_H^⊥`. -/
noncomputable def core (Y : Matrix δ ν ℝ) (X : Matrix ξ ν ℝ) (H : Matrix β ν ℝ) (r : ℕ) :
    Matrix δ ξ ℝ := refit (Y * bucketPerp H) (X * bucketPerp H) r

lemma table_mul (Y : Matrix δ ν ℝ) (X : Matrix ξ ν ℝ) (H : Matrix β ν ℝ) (L : Matrix δ ξ ℝ) :
    table Y X H L * H = (Y - L * X) * bucketProj H := by
  simp only [table, bucketProj, Matrix.mul_assoc]

/-- **Exact splitting of the joint objective** (Frisch–Waugh–Lovell). -/
theorem jointErr_split {H : Matrix β ν ℝ} (h : IsPartition H) (Y : Matrix δ ν ℝ)
    (X : Matrix ξ ν ℝ) (L : Matrix δ ξ ℝ) (T : Matrix δ β ℝ) :
    jointErr Y X H L T = frobSq (Y * bucketPerp H - L * (X * bucketPerp H)) +
      frobSq ((T - table Y X H L) * H) := by
  have h1 := h.isProj_perp.frobSq_right (Y - L * X - T * H)
  have e1 : (Y - L * X - T * H) * bucketPerp H = Y * bucketPerp H - L * (X * bucketPerp H) := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc T, h.mul_perp, Matrix.mul_zero, sub_zero,
      Matrix.mul_assoc L]
  have e2 : Y - L * X - T * H - (Y - L * X - T * H) * bucketPerp H =
      -((T - table Y X H L) * H) := by
    have : (Y - L * X) * bucketPerp H = (Y - L * X) - (Y - L * X) * bucketProj H := by
      rw [bucketPerp, Matrix.mul_sub, Matrix.mul_one]
    rw [Matrix.sub_mul _ (T * H), Matrix.mul_assoc T, h.mul_perp, Matrix.mul_zero, sub_zero, this,
      Matrix.sub_mul T, table_mul]
    abel
  rw [jointErr, h1, e2, e1]
  congr 1; simp [frobSq]

lemma jointErr_table {H : Matrix β ν ℝ} (h : IsPartition H) (Y : Matrix δ ν ℝ)
    (X : Matrix ξ ν ℝ) (L : Matrix δ ξ ℝ) : jointErr Y X H L (table Y X H L) =
      frobSq (Y * bucketPerp H - L * (X * bucketPerp H)) := by
  rw [jointErr_split h, sub_self, Matrix.zero_mul]; simp [frobSq]

/-- For a fixed core, `T(L)` is the unique best table. -/
theorem table_unique {H : Matrix β ν ℝ} (h : IsPartition H) (Y : Matrix δ ν ℝ)
    (X : Matrix ξ ν ℝ) (L : Matrix δ ξ ℝ) (T : Matrix δ β ℝ) :
    jointErr Y X H L (table Y X H L) ≤ jointErr Y X H L T ∧
    (jointErr Y X H L T = jointErr Y X H L (table Y X H L) → T = table Y X H L) := by
  rw [jointErr_table h, jointErr_split h]
  refine ⟨by linarith [frobSq_nonneg ((T - table Y X H L) * H)], fun he => ?_⟩
  have h0 := frobSq_eq_zero (show frobSq ((T - table Y X H L) * H) = 0 by linarith)
  have h1 : (T - table Y X H L) * (H * Hᵀ) = 0 := by
    rw [← Matrix.mul_assoc, h0, Matrix.zero_mul]
  rw [h.gram] at h1
  ext s b
  have h2 := congrFun (congrFun h1 s) b
  rw [mul_diagonal, Matrix.zero_apply, mul_eq_zero] at h2
  have := h2.resolve_right (h.size_pos b).ne'
  simpa [sub_eq_zero] using this

theorem rank_core_le (Y : Matrix δ ν ℝ) (X : Matrix ξ ν ℝ) (H : Matrix β ν ℝ) (r : ℕ) :
    (core Y X H r).rank ≤ r := rank_refit_le _ _ r

/-- **Part A.1**: `(L*, T*)` is a global minimiser of the joint objective, with exact value. -/
theorem decoupled_optimal {H : Matrix β ν ℝ} (h : IsPartition H) (Y : Matrix δ ν ℝ)
    (X : Matrix ξ ν ℝ) (r : ℕ) :
    (∀ (L : Matrix δ ξ ℝ) (T : Matrix δ β ℝ), L.rank ≤ r →
      jointErr Y X H (core Y X H r) (table Y X H (core Y X H r)) ≤ jointErr Y X H L T) ∧
    jointErr Y X H (core Y X H r) (table Y X H (core Y X H r)) =
      frobSq (Y * bucketPerp H) - captured (Y * bucketPerp H) (X * bucketPerp H) r := by
  refine ⟨fun L T hL => ?_, by rw [jointErr_table h]; exact refit_error _ _ r⟩
  refine le_trans ?_ (table_unique h Y X L T).1
  rw [jointErr_table h, jointErr_table h]
  exact (refit_isOpt _ _ r).2 L hL

/-- The sequential core: any best rank-`≤ r` fit of the raw data (reduced-rank SVD on `(X, Y)`). -/
abbrev IsSeqCore (Y : Matrix δ ν ℝ) (X : Matrix ξ ν ℝ) (r : ℕ) (L : Matrix δ ξ ℝ) : Prop :=
  IsOpt Y X r L

/-- **Part A.2, always `≤`.** -/
theorem decoupled_le_seq {H : Matrix β ν ℝ} (h : IsPartition H) {Y : Matrix δ ν ℝ}
    {X : Matrix ξ ν ℝ} {r : ℕ} {Ls : Matrix δ ξ ℝ} (hs : IsSeqCore Y X r Ls) :
    jointErr Y X H (core Y X H r) (table Y X H (core Y X H r)) ≤
      jointErr Y X H Ls (table Y X H Ls) := (decoupled_optimal h Y X r).1 Ls _ hs.1

lemma lt_iff_not_isOpt {H : Matrix β ν ℝ} (h : IsPartition H) {Y : Matrix δ ν ℝ}
    {X : Matrix ξ ν ℝ} {r : ℕ} {Ls : Matrix δ ξ ℝ} (hs : Ls.rank ≤ r) :
    jointErr Y X H (core Y X H r) (table Y X H (core Y X H r)) <
      jointErr Y X H Ls (table Y X H Ls) ↔
    ¬ IsOpt (Y * bucketPerp H) (X * bucketPerp H) r Ls := by
  rw [isOpt_iff_error hs, (decoupled_optimal h Y X r).2, jointErr_table h]
  have := refit_optimal (Y * bucketPerp H) (X * bucketPerp H) Ls hs
  exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne this (Ne.symm h)⟩

/-- **Part A.2, exact criterion for `<`**: the sequential core is strictly beaten iff its projected
output is not a leading spectral projection of the projected least-squares fit. -/
theorem decoupled_lt_iff {H : Matrix β ν ℝ} (h : IsPartition H) {Y : Matrix δ ν ℝ}
    {X : Matrix ξ ν ℝ} {r : ℕ} {Ls : Matrix δ ξ ℝ} (hs : IsSeqCore Y X r Ls) :
    jointErr Y X H (core Y X H r) (table Y X H (core Y X H r)) <
      jointErr Y X H Ls (table Y X H Ls) ↔
    ¬ ∃ Q : Matrix δ δ ℝ, IsProj Q ∧ trace Q ≤ r ∧
      trace (Q * capGram (Y * bucketPerp H) (X * bucketPerp H)) =
        topSum (capGram (Y * bucketPerp H) (X * bucketPerp H)) r ∧
      Ls * (X * bucketPerp H) =
        Q * (lsq (Y * bucketPerp H) (X * bucketPerp H) * (X * bucketPerp H)) := by
  rw [lt_iff_not_isOpt h hs.1, isOpt_iff_spectral hs.1]

lemma perp_residual {H : Matrix β ν ℝ} (h : IsPartition H) (Y : Matrix δ ν ℝ) (X : Matrix ξ ν ℝ)
    (L : Matrix δ ξ ℝ) : (Y * bucketPerp H - L * (X * bucketPerp H)) * (X * bucketPerp H)ᵀ =
      (Y - L * X) * Xᵀ - table Y X H L * H * Xᵀ := by
  have hQ := h.isProj_perp
  have e : Y * bucketPerp H - L * (X * bucketPerp H) = (Y - L * X) * bucketPerp H := by
    rw [Matrix.sub_mul, Matrix.mul_assoc L]
  rw [e, transpose_mul, hQ.symm, ← Matrix.mul_assoc, Matrix.mul_assoc (Y - L * X) (bucketPerp H),
    hQ.idem, bucketPerp, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, table_mul]

/-- **Leakage test**: if the stored table correlates with the sequential core's own output, or with
the inputs seen through that core, the decoupled split is strictly better. -/
theorem decoupled_lt_of_leakage {H : Matrix β ν ℝ} (h : IsPartition H) {Y : Matrix δ ν ℝ}
    {X : Matrix ξ ν ℝ} {r : ℕ} {Ls : Matrix δ ξ ℝ} (hs : IsSeqCore Y X r Ls)
    (hl : table Y X H Ls * H * (Ls * X)ᵀ ≠ 0 ∨ Lsᵀ * (table Y X H Ls * H) * Xᵀ ≠ 0) :
    jointErr Y X H (core Y X H r) (table Y X H (core Y X H r)) <
      jointErr Y X H Ls (table Y X H Ls) := by
  rw [lt_iff_not_isOpt h hs.1]
  intro ho
  obtain ⟨a1, a2⟩ := ho.stationary
  obtain ⟨b1, b2⟩ := hs.stationary
  have hp := perp_residual h Y X Ls
  rcases hl with hl | hl
  · apply hl
    rw [transpose_mul, ← Matrix.mul_assoc] at a1 b1 ⊢
    rw [hp, Matrix.sub_mul, b1, zero_sub, neg_eq_zero] at a1
    exact a1
  · apply hl
    rw [Matrix.mul_assoc] at a2 b2 ⊢
    rw [hp, Matrix.mul_sub, b2, zero_sub, neg_eq_zero] at a2
    exact a2

/-- When the rank bound is not active the criterion is a single matrix test: `T_seq H Xᵀ ≠ 0`. -/
theorem decoupled_lt_iff_full {H : Matrix β ν ℝ} (h : IsPartition H) {Y : Matrix δ ν ℝ}
    {X : Matrix ξ ν ℝ} {r : ℕ} {Ls : Matrix δ ξ ℝ}
    (hr : Fintype.card δ ≤ r ∨ Fintype.card ξ ≤ r) (hs : IsSeqCore Y X r Ls) :
    jointErr Y X H (core Y X H r) (table Y X H (core Y X H r)) <
      jointErr Y X H Ls (table Y X H Ls) ↔ table Y X H Ls * H * Xᵀ ≠ 0 := by
  rw [lt_iff_not_isOpt h hs.1, isOpt_iff_normal hr, perp_residual h,
    (isOpt_iff_normal hr).1 hs, zero_sub, neg_eq_zero]

/-- If the projected problem has the unique solution `L₀` and some admissible core fits the raw data
strictly better than `L₀`, then every sequential core is strictly beaten. -/
lemma decoupled_lt_of_unique {H : Matrix β ν ℝ} (h : IsPartition H) {Y : Matrix δ ν ℝ}
    {X : Matrix ξ ν ℝ} {r : ℕ} {L₀ L' Ls : Matrix δ ξ ℝ} (hu : core Y X H r = L₀)
    (hn : (Y * bucketPerp H - L₀ * (X * bucketPerp H)) * (X * bucketPerp H)ᵀ = 0)
    (hinj : ∀ D : Matrix δ ξ ℝ, D * (X * bucketPerp H) = 0 → D = 0) (hL' : L'.rank ≤ r)
    (hlt : frobSq (Y - L' * X) < frobSq (Y - L₀ * X)) (hs : IsSeqCore Y X r Ls) :
    jointErr Y X H (core Y X H r) (table Y X H (core Y X H r)) <
      jointErr Y X H Ls (table Y X H Ls) := by
  have hne : Ls ≠ L₀ := by
    rintro rfl; exact absurd (hs.2 L' hL') (not_le.2 hlt)
  rw [hu, jointErr_table h, jointErr_table h, frobSq_of_normal hn Ls]
  have h0 : frobSq ((L₀ - Ls) * (X * bucketPerp H)) ≠ 0 := fun h0 =>
    hne (sub_eq_zero.1 (hinj _ (frobSq_eq_zero h0))).symm
  have := lt_of_le_of_ne (frobSq_nonneg _) (Ne.symm h0)
  linarith

/-! ### Rank-one ridge slopes inside a bucket -/

variable {π : Type*} [Fintype π] [DecidableEq π]

/-- Within-bucket deviations of the columns of `A`; columns outside bucket `j` are zero. -/
noncomputable def bucketDev {α : Type*} (A : Matrix α ν ℝ) (H : Matrix β ν ℝ) (j : β) :
    Matrix α ν ℝ := of fun s i => H j i * (A s i - bucketMean A H s j)

/-- Closed-form minimiser of `‖R_j - W Z_j‖² + λ‖W‖²` over `rank W ≤ 1`: one reduced-rank
regression on data augmented by `√λ I`. -/
noncomputable def localSlope (R : Matrix δ ν ℝ) (Z : Matrix π ν ℝ) (H : Matrix β ν ℝ) (lam : ℝ)
    (j : β) : Matrix δ π ℝ :=
  refit (fromCols (bucketDev R H j) (0 : Matrix δ π ℝ))
    (fromCols (bucketDev Z H j) (√lam • (1 : Matrix π π ℝ))) 1

/-- The ridge objective. -/
def ridge (A : Matrix δ ν ℝ) (B : Matrix π ν ℝ) (lam : ℝ) (W : Matrix δ π ℝ) : ℝ :=
  frobSq (A - W * B) + lam * frobSq W

lemma frobSq_fromCols {α μ : Type*} [Fintype α] [Fintype μ] (A : Matrix α ν ℝ) (B : Matrix α μ ℝ) :
    frobSq (fromCols A B) = frobSq A + frobSq B := by
  simp [frobSq, Fintype.sum_sum_type, sum_add_distrib]

lemma ridge_eq (A : Matrix δ ν ℝ) (B : Matrix π ν ℝ) {lam : ℝ} (hl : 0 ≤ lam) (W : Matrix δ π ℝ) :
    frobSq (fromCols A (0 : Matrix δ π ℝ) - W * fromCols B (√lam • (1 : Matrix π π ℝ))) =
      ridge A B lam W := by
  have : fromCols A (0 : Matrix δ π ℝ) - W * fromCols B (√lam • (1 : Matrix π π ℝ)) =
      fromCols (A - W * B) (-(√lam • W)) := by
    rw [mul_fromCols]; ext i (j | j) <;> simp
  rw [this, frobSq_fromCols, ridge]
  congr 1
  simp only [frobSq, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, neg_sq, mul_pow, Real.sq_sqrt hl, mul_sum]

theorem rank_localSlope_le (R : Matrix δ ν ℝ) (Z : Matrix π ν ℝ) (H : Matrix β ν ℝ) (lam : ℝ)
    (j : β) : (localSlope R Z H lam j).rank ≤ 1 := rank_refit_le _ _ 1

theorem localSlope_optimal (R : Matrix δ ν ℝ) (Z : Matrix π ν ℝ) (H : Matrix β ν ℝ) {lam : ℝ}
    (hl : 0 ≤ lam) (j : β) (W : Matrix δ π ℝ) (hW : W.rank ≤ 1) :
    ridge (bucketDev R H j) (bucketDev Z H j) lam (localSlope R Z H lam j) ≤
      ridge (bucketDev R H j) (bucketDev Z H j) lam W := by
  rw [← ridge_eq _ _ hl, ← ridge_eq _ _ hl]
  exact (refit_isOpt _ _ 1).2 W hW

/-- Shrinkage: `λ‖W_j‖² ≤ ‖R_j‖²`, so `W_j → 0` (the constant-vector rule) as `λ → ∞`. -/
theorem localSlope_shrinks (R : Matrix δ ν ℝ) (Z : Matrix π ν ℝ) (H : Matrix β ν ℝ) (j : β) :
    (∀ lam, 0 ≤ lam → lam * frobSq (localSlope R Z H lam j) ≤ frobSq (bucketDev R H j)) ∧
    Filter.Tendsto (fun lam => frobSq (localSlope R Z H lam j)) Filter.atTop (nhds 0) := by
  have h : ∀ lam, 0 ≤ lam → lam * frobSq (localSlope R Z H lam j) ≤ frobSq (bucketDev R H j) := by
    intro lam hl
    have h1 := localSlope_optimal R Z H hl j 0 (by simp)
    have h2 : ridge (bucketDev R H j) (bucketDev Z H j) lam 0 = frobSq (bucketDev R H j) := by
      simp [ridge, frobSq]
    rw [h2, ridge] at h1
    linarith [frobSq_nonneg (bucketDev R H j - localSlope R Z H lam j * bucketDev Z H j)]
  refine ⟨h, squeeze_zero' (Filter.Eventually.of_forall fun _ => frobSq_nonneg _) ?_
    (Filter.Tendsto.const_div_atTop Filter.tendsto_id (frobSq (bucketDev R H j)))⟩
  filter_upwards [Filter.eventually_gt_atTop 0] with lam hl
  rw [id, le_div_iff₀ hl, mul_comm]; exact h lam hl.le

/-- A rank-`≤ 1` solution of the ridge normal equations is the closed-form slope. -/
lemma localSlope_unique {R : Matrix δ ν ℝ} {Z : Matrix π ν ℝ} {H : Matrix β ν ℝ} {lam : ℝ}
    (hl : 0 < lam) {j : β} {W : Matrix δ π ℝ} (hW : W.rank ≤ 1)
    (hn : (bucketDev R H j - W * bucketDev Z H j) * (bucketDev Z H j)ᵀ = lam • W) :
    localSlope R Z H lam j = W := by
  have hs : √lam * √lam = lam := Real.mul_self_sqrt hl.le
  refine refit_unique hW ?_ fun D hD => ?_
  · rw [mul_fromCols, transpose_fromCols]
    have : fromCols (bucketDev R H j) (0 : Matrix δ π ℝ) -
        fromCols (W * bucketDev Z H j) (W * (√lam • (1 : Matrix π π ℝ))) =
        fromCols (bucketDev R H j - W * bucketDev Z H j) (-(√lam • W)) := by
      ext i (j | j) <;> simp
    rw [this, fromCols_mul_fromRows, hn]
    simp [smul_smul, hs]
  · rw [mul_fromCols] at hD
    ext i k
    have := congrFun (congrFun hD i) (Sum.inr k)
    simp only [fromCols_apply_inr, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply, mul_eq_zero] at this
    simpa [(Real.sqrt_pos.2 hl).ne'] using this

/-! ### Even rules are invisible to linear addressing -/

/-- **Linear blind spot, general form**: if the ensemble is symmetric (`τ` negates the inputs) and
the rule is even, the linear cross-covariance and the linear fit both vanish. -/
theorem even_rule_invisible {X : Matrix ξ ν ℝ} {R : Matrix δ ν ℝ} (τ : ν ≃ ν)
    (hX : ∀ a i, X a (τ i) = -X a i) (hR : ∀ s i, R s (τ i) = R s i) :
    R * Xᵀ = 0 ∧ lsq R X = 0 := by
  have h : R * Xᵀ = 0 := by
    ext s a
    have h1 : ∑ i, R s i * X a i = ∑ i, R s (τ i) * X a (τ i) :=
      (Equiv.sum_comp τ fun i => R s i * X a i).symm
    simp only [hX, hR, mul_neg, sum_neg_distrib] at h1
    rw [Matrix.mul_apply, Matrix.zero_apply]
    simp only [transpose_apply]; linarith
  exact ⟨h, by rw [lsq, h, Matrix.zero_mul]⟩

end PartA

/-! ### The fixed degree-2 lift -/

/-- Index set of the lift: the `n` coordinates and the pairs `i ≤ j` (squares when `i = j`). -/
abbrev LiftIdx (n : ℕ) := Fin n ⊕ {q : Fin n × Fin n // q.1 ≤ q.2}

/-- `φ(x) = (x_i ; x_i x_j for i ≤ j)`. -/
def lift {n : ℕ} (x : Fin n → ℝ) : LiftIdx n → ℝ := Sum.elim x fun q => x q.1.1 * x q.1.2

/-- Lift applied to every column. -/
def liftMat {n : ℕ} {ν : Type*} (X : Matrix (Fin n) ν ℝ) : Matrix (LiftIdx n) ν ℝ :=
  of fun s i => lift (fun a => X a i) s

end Part1

section Part2
open Matrix Finset Filter Topology


/-! ## 6. Part B: the globally continuous truncated-bump readout -/

/-- The `(K+1)`-th smallest value of `f` (0-based position `K` of the sorted list). -/
noncomputable def kth {M : ℕ} (f : Fin M → ℝ) {K : ℕ} (hK : K < M) : ℝ :=
  (f ∘ Tuple.sort f) ⟨K, hK⟩

section Kth
variable {M K : ℕ}

lemma kth_le_iff (f : Fin M → ℝ) (hK : K < M) (t : ℝ) :
    kth f hK ≤ t ↔ K < (univ.filter fun i => f i ≤ t).card := by
  have h := Tuple.lt_card_le_iff_apply_le_of_monotone (j := ⟨K, hK⟩) (a := t) (Tuple.monotone_sort f)
  have e : (univ.filter fun i => (f ∘ Tuple.sort f) i ≤ t).card =
      (univ.filter fun i => f i ≤ t).card :=
    card_equiv (Tuple.sort f) (by simp)
  rw [e] at h; exact h.symm

lemma kth_lt_iff (f : Fin M → ℝ) (hK : K < M) (t : ℝ) :
    kth f hK < t ↔ K < (univ.filter fun i => f i < t).card := by
  have h := Tuple.lt_card_lt_iff_apply_lt_of_monotone (j := ⟨K, hK⟩) (a := t) (Tuple.monotone_sort f)
  have e : (univ.filter fun i => (f ∘ Tuple.sort f) i < t).card =
      (univ.filter fun i => f i < t).card :=
    card_equiv (Tuple.sort f) (by simp)
  rw [e] at h; exact h.symm

/-- Order statistics are 1-Lipschitz in the sup norm: this is what removes the swap jump. -/
lemma kth_le_add {f g : Fin M → ℝ} (hK : K < M) {e : ℝ} (h : ∀ i, g i ≤ f i + e) :
    kth g hK ≤ kth f hK + e := by
  rw [kth_le_iff]
  refine lt_of_lt_of_le ((kth_le_iff f hK _).1 le_rfl) (card_le_card fun i hi => ?_)
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  linarith [h i]

end Kth

/-- Fixed hyperparameters of the readout: `K ≥ 1` neighbours, `M ≥ K + 1` prototypes, and the
positive constants `R_max, ε, η, ρ`. -/
structure Par (M : ℕ) where
  K : ℕ
  one_le_K : 1 ≤ K
  K_lt : K < M
  R : ℝ
  R_pos : 0 < R
  eps : ℝ
  eps_pos : 0 < eps
  eta : ℝ
  eta_pos : 0 < eta
  rho : ℝ
  rho_pos : 0 < rho

/-- One dictionary entry: address `p_j`, bucket mean `r̄_j`, local slope `W_j`, centre `z̄_j` and
stored collision variance `σ_j²`. -/
structure Cell (κ δ π : Type*) where
  addr : EuclideanSpace ℝ κ
  mean : EuclideanSpace ℝ δ
  slope : Matrix δ π ℝ
  center : EuclideanSpace ℝ π
  var : ℝ

section Weights
variable {κ : Type*} [Fintype κ] {M : ℕ} (P : Par M) (p : Fin M → EuclideanSpace ℝ κ)

/-- `d_{(K+1)}(a)`. -/
noncomputable def dnext (a : EuclideanSpace ℝ κ) : ℝ := kth (fun j => ‖a - p j‖) P.K_lt

/-- `ρ_cut(a) = min(d_{(K+1)}(a), R_max)`. -/
noncomputable def rcut (a : EuclideanSpace ℝ κ) : ℝ := min (dnext P p a) P.R

/-- `w̃_j(a) = max(0, 1 - d_j(a)/ρ_cut(a))²`. -/
noncomputable def bump (a : EuclideanSpace ℝ κ) (j : Fin M) : ℝ :=
  max 0 (1 - ‖a - p j‖ / rcut P p a) ^ 2

/-- `w_j(a) = w̃_j(a) / (ε + ∑_l w̃_l(a))`. -/
noncomputable def wt (a : EuclideanSpace ℝ κ) (j : Fin M) : ℝ :=
  bump P p a j / (P.eps + ∑ l, bump P p a l)

lemma bump_nonneg (a : EuclideanSpace ℝ κ) (j : Fin M) : 0 ≤ bump P p a j := sq_nonneg _

lemma wt_den_pos (a : EuclideanSpace ℝ κ) : 0 < P.eps + ∑ l, bump P p a l :=
  add_pos_of_pos_of_nonneg P.eps_pos (sum_nonneg fun l _ => bump_nonneg P p a l)

lemma wt_nonneg (a : EuclideanSpace ℝ κ) (j : Fin M) : 0 ≤ wt P p a j :=
  div_nonneg (bump_nonneg P p a j) (wt_den_pos P p a).le

variable {p}

/-- Distinct prototypes: `d_{(K+1)}(a) > 0` everywhere, prototypes included. -/
lemma dnext_pos (hp : Function.Injective p) (a : EuclideanSpace ℝ κ) : 0 < dnext P p a := by
  by_contra h
  have h1 := (kth_le_iff _ P.K_lt 0).1 (not_lt.1 h)
  have h2 : (univ.filter fun j => ‖a - p j‖ ≤ 0).card ≤ 1 := by
    refine card_le_one.2 fun i hi j hj => hp ?_
    simp only [mem_filter, mem_univ, true_and, norm_le_zero_iff, sub_eq_zero] at hi hj
    rw [← hi, ← hj]
  have := P.one_le_K
  omega

lemma rcut_pos (hp : Function.Injective p) (a : EuclideanSpace ℝ κ) : 0 < rcut P p a :=
  lt_min (dnext_pos P hp a) P.R_pos

lemma bump_eq_zero (hp : Function.Injective p) {a : EuclideanSpace ℝ κ} {j : Fin M}
    (h : rcut P p a ≤ ‖a - p j‖) : bump P p a j = 0 := by
  have : 1 - ‖a - p j‖ / rcut P p a ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ (rcut_pos P hp a)]; linarith
  rw [bump, max_eq_left this]; norm_num

/-- A prototype tied with, or beyond, the `(K+1)`-th neighbour carries weight exactly zero. -/
lemma wt_eq_zero_of_dnext_le (hp : Function.Injective p) {a : EuclideanSpace ℝ κ} {j : Fin M}
    (h : dnext P p a ≤ ‖a - p j‖) : wt P p a j = 0 := by
  rw [wt, bump_eq_zero P hp ((min_le_left _ _).trans h), zero_div]

/-- **B.1 Strict sparsity**: at most `K` weights are nonzero. -/
theorem sparsity (hp : Function.Injective p) (a : EuclideanSpace ℝ κ) :
    (univ.filter fun j => 0 < wt P p a j).card ≤ P.K := by
  have h1 : (univ.filter fun j => 0 < wt P p a j) ⊆
      univ.filter fun j => ‖a - p j‖ < dnext P p a := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    by_contra h
    rw [wt_eq_zero_of_dnext_le P hp (not_lt.1 h)] at hj
    exact lt_irrefl _ hj
  refine (card_le_card h1).trans (not_lt.1 fun h => ?_)
  exact lt_irrefl _ ((kth_lt_iff _ P.K_lt _).2 h)

lemma dnext_lipschitz : LipschitzWith 1 (dnext P p) := by
  refine LipschitzWith.of_le_add fun a b => ?_
  refine kth_le_add P.K_lt fun i => ?_
  rw [dist_eq_norm]
  have := norm_add_le (b - p i) (a - b)
  rwa [show b - p i + (a - b) = a - p i by abel] at this

lemma continuous_rcut : Continuous (rcut P p) := (dnext_lipschitz P).continuous.min continuous_const

lemma continuous_bump (hp : Function.Injective p) (j : Fin M) :
    Continuous fun a => bump P p a j := by
  unfold bump
  exact (continuous_const.max (continuous_const.sub
    ((continuous_id.sub continuous_const).norm.div (continuous_rcut P)
      fun a => (rcut_pos P hp a).ne'))).pow 2

/-- **B.2 (weights)**: every weight is continuous on the whole address space. -/
theorem continuous_wt (hp : Function.Injective p) (j : Fin M) : Continuous fun a => wt P p a j := by
  unfold wt
  exact (continuous_bump P hp j).div
    (continuous_const.add (continuous_finsetSum univ fun l _ => continuous_bump P hp l))
    fun a => (wt_den_pos P p a).ne'

/-- Close to the outer boundary the bumps vanish quadratically. -/
lemma bump_le_far (hp : Function.Injective p) {a : EuclideanSpace ℝ κ} {t : ℝ} (ht : 0 ≤ t)
    {j : Fin M} (h : P.R - t ≤ ‖a - p j‖) : bump P p a j ≤ (t / P.R) ^ 2 := by
  have hc := rcut_pos P hp a
  have hcR : rcut P p a ≤ P.R := min_le_right _ _
  refine pow_le_pow_left₀ (le_max_left _ _) (max_le (div_nonneg ht P.R_pos.le) ?_) 2
  have h1 : ‖a - p j‖ / P.R ≤ ‖a - p j‖ / rcut P p a :=
    div_le_div_of_nonneg_left (norm_nonneg _) hc hcR
  have h2 : (P.R - t) / P.R ≤ ‖a - p j‖ / P.R := div_le_div_of_nonneg_right h P.R_pos.le
  have h3 : (P.R - t) / P.R = 1 - t / P.R := by rw [sub_div, div_self P.R_pos.ne']
  linarith

end Weights

section Cap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Norm cap `v ↦ v · ρ/√(‖v‖² + ρ²)`. -/
noncomputable def cap (ρ : ℝ) (v : E) : E := (ρ / √(‖v‖ ^ 2 + ρ ^ 2)) • v

lemma cap_den_pos {ρ : ℝ} (hρ : 0 < ρ) (v : E) : 0 < √(‖v‖ ^ 2 + ρ ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

lemma norm_cap {ρ : ℝ} (hρ : 0 < ρ) (v : E) : ‖cap ρ v‖ = ρ * ‖v‖ / √(‖v‖ ^ 2 + ρ ^ 2) := by
  rw [cap, norm_smul, Real.norm_of_nonneg (div_nonneg hρ.le (cap_den_pos hρ v).le)]; ring

lemma norm_cap_lt {ρ : ℝ} (hρ : 0 < ρ) (v : E) : ‖cap ρ v‖ < ρ := by
  rw [norm_cap hρ, div_lt_iff₀ (cap_den_pos hρ v)]
  refine mul_lt_mul_of_pos_left (Real.lt_sqrt_of_sq_lt ?_) hρ
  nlinarith

lemma cap_factor_le {ρ : ℝ} (hρ : 0 < ρ) (v : E) : ρ / √(‖v‖ ^ 2 + ρ ^ 2) ≤ 1 := by
  rw [div_le_one (cap_den_pos hρ v)]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖v‖])

lemma norm_cap_le {ρ : ℝ} (hρ : 0 < ρ) (v : E) : ‖cap ρ v‖ ≤ ‖v‖ := by
  rw [cap, norm_smul, Real.norm_of_nonneg (div_nonneg hρ.le (cap_den_pos hρ v).le)]
  exact mul_le_of_le_one_left (norm_nonneg _) (cap_factor_le hρ v)

lemma continuous_cap {ρ : ℝ} (hρ : 0 < ρ) : Continuous (cap ρ : E → E) := by
  unfold cap
  exact (continuous_const.div ((continuous_norm.pow 2).add continuous_const).sqrt
    fun v => (cap_den_pos hρ v).ne').smul continuous_id

end Cap

section Readout
variable {κ δ π : Type*} [Fintype κ] [Fintype δ] [Fintype π] {M : ℕ}

/-- `r̂_j(z) = r̄_j + W_j (z - z̄_j)`. -/
noncomputable def Cell.rule (c : Cell κ δ π) (z : EuclideanSpace ℝ π) : EuclideanSpace ℝ δ :=
  c.mean + WithLp.toLp 2 (c.slope *ᵥ WithLp.ofLp (z - c.center))

variable (P : Par M) (c : Fin M → Cell κ δ π)

/-- `μ(a,z) = ∑_j w_j(a) r̂_j(z)`. -/
noncomputable def mu (a : EuclideanSpace ℝ κ) (z : EuclideanSpace ℝ π) : EuclideanSpace ℝ δ :=
  ∑ j, wt P (fun i => (c i).addr) a j • (c j).rule z

/-- `V_dis(a,z) = ∑_j w_j(a) ‖r̂_j(z) - μ(a,z)‖²`. -/
noncomputable def dis (a : EuclideanSpace ℝ κ) (z : EuclideanSpace ℝ π) : ℝ :=
  ∑ j, wt P (fun i => (c i).addr) a j * ‖(c j).rule z - mu P c a z‖ ^ 2

/-- `σ̄²(a) = ∑_j w_j(a) σ_j²`. -/
noncomputable def sbar (a : EuclideanSpace ℝ κ) : ℝ := ∑ j, wt P (fun i => (c i).addr) a j * (c j).var

/-- `α(a,z) = ‖μ‖² / (‖μ‖² + V_dis + σ̄² + η)`. -/
noncomputable def gate (a : EuclideanSpace ℝ κ) (z : EuclideanSpace ℝ π) : ℝ :=
  ‖mu P c a z‖ ^ 2 / (‖mu P c a z‖ ^ 2 + dis P c a z + sbar P c a + P.eta)

/-- `Δ(a,z) = α μ`. -/
noncomputable def raw (a : EuclideanSpace ℝ κ) (z : EuclideanSpace ℝ π) : EuclideanSpace ℝ δ :=
  gate P c a z • mu P c a z

/-- `Δ_safe(a,z) = Δ · ρ / √(‖Δ‖² + ρ²)`. -/
noncomputable def safe (a : EuclideanSpace ℝ κ) (z : EuclideanSpace ℝ π) : EuclideanSpace ℝ δ :=
  cap P.rho (raw P c a z)

variable {c}

lemma dis_nonneg (a : EuclideanSpace ℝ κ) (z : EuclideanSpace ℝ π) : 0 ≤ dis P c a z :=
  sum_nonneg fun j _ => mul_nonneg (wt_nonneg P _ a j) (sq_nonneg _)

lemma sbar_nonneg (hv : ∀ j, 0 ≤ (c j).var) (a : EuclideanSpace ℝ κ) : 0 ≤ sbar P c a :=
  sum_nonneg fun j _ => mul_nonneg (wt_nonneg P _ a j) (hv j)

lemma gate_den_pos (hv : ∀ j, 0 ≤ (c j).var) (a : EuclideanSpace ℝ κ) (z : EuclideanSpace ℝ π) :
    0 < ‖mu P c a z‖ ^ 2 + dis P c a z + sbar P c a + P.eta := by
  have := dis_nonneg P (c := c) a z
  have := sbar_nonneg P hv a
  have := P.eta_pos
  positivity

lemma gate_mem (hv : ∀ j, 0 ≤ (c j).var) (a : EuclideanSpace ℝ κ) (z : EuclideanSpace ℝ π) :
    0 ≤ gate P c a z ∧ gate P c a z < 1 := by
  have hd := gate_den_pos P hv a z
  refine ⟨div_nonneg (sq_nonneg _) hd.le, (div_lt_one hd).2 ?_⟩
  linarith [dis_nonneg P (c := c) a z, sbar_nonneg P hv a, P.eta_pos]

lemma continuous_rule (j : Fin M) : Continuous fun z : EuclideanSpace ℝ π => (c j).rule z := by
  unfold Cell.rule
  refine continuous_const.add ((PiLp.continuous_toLp 2 _).comp ?_)
  exact Continuous.matrix_mulVec continuous_const
    ((PiLp.continuous_ofLp 2 _).comp (continuous_id.sub continuous_const))

/-- **B.2 Global continuity** of weights, mean, gate and capped readout, jointly in `(a, z)`; every
neighbour-swap hyperplane is included. -/
theorem global_continuity (hp : Function.Injective fun j => (c j).addr) (hv : ∀ j, 0 ≤ (c j).var) :
    (∀ j, Continuous fun a => wt P (fun i => (c i).addr) a j) ∧
    (Continuous fun q : EuclideanSpace ℝ κ × EuclideanSpace ℝ π => mu P c q.1 q.2) ∧
    (Continuous fun q : EuclideanSpace ℝ κ × EuclideanSpace ℝ π => gate P c q.1 q.2) ∧
    Continuous fun q : EuclideanSpace ℝ κ × EuclideanSpace ℝ π => safe P c q.1 q.2 := by
  have hw := fun j => continuous_wt P hp j
  have hmu : Continuous fun q : EuclideanSpace ℝ κ × EuclideanSpace ℝ π => mu P c q.1 q.2 := by
    unfold mu
    exact continuous_finsetSum _ fun j _ =>
      ((hw j).comp continuous_fst).smul ((continuous_rule j).comp continuous_snd)
  have hdis : Continuous fun q : EuclideanSpace ℝ κ × EuclideanSpace ℝ π => dis P c q.1 q.2 := by
    unfold dis
    exact continuous_finsetSum _ fun j _ => ((hw j).comp continuous_fst).mul
      ((((continuous_rule j).comp continuous_snd).sub hmu).norm.pow 2)
  have hs : Continuous fun q : EuclideanSpace ℝ κ × EuclideanSpace ℝ π => sbar P c q.1 := by
    unfold sbar
    exact continuous_finsetSum _ fun j _ => ((hw j).comp continuous_fst).mul continuous_const
  have hg : Continuous fun q : EuclideanSpace ℝ κ × EuclideanSpace ℝ π => gate P c q.1 q.2 := by
    unfold gate
    exact (hmu.norm.pow 2).div ((((hmu.norm.pow 2).add hdis).add hs).add continuous_const)
      fun q => (gate_den_pos P hv q.1 q.2).ne'
  exact ⟨hw, hmu, hg, (continuous_cap P.rho_pos).comp (hg.smul hmu)⟩

/-- Continuity of the readout along continuous address and feature maps. -/
lemma continuous_safe_comp {α : Type*} [TopologicalSpace α]
    (hp : Function.Injective fun j => (c j).addr) (hv : ∀ j, 0 ≤ (c j).var)
    {f : α → EuclideanSpace ℝ κ} {g : α → EuclideanSpace ℝ π} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => safe P c (f x) (g x) := by
  have h := (global_continuity P hp hv).2.2.2
  exact h.comp₂ hf hg

/-- **B.3 Trust region**: `‖Δ_safe‖ < ρ` for every query. -/
theorem trust_region (a : EuclideanSpace ℝ κ) (z : EuclideanSpace ℝ π) :
    ‖safe P c a z‖ < P.rho := norm_cap_lt P.rho_pos _

/-- `‖Δ_safe‖ ≤ ‖μ‖³ / (‖μ‖² + V_dis + σ̄² + η)`. -/
theorem safe_le (hv : ∀ j, 0 ≤ (c j).var) (a : EuclideanSpace ℝ κ) (z : EuclideanSpace ℝ π) :
    ‖safe P c a z‖ ≤
      ‖mu P c a z‖ ^ 3 / (‖mu P c a z‖ ^ 2 + dis P c a z + sbar P c a + P.eta) := by
  refine (norm_cap_le P.rho_pos _).trans (le_of_eq ?_)
  rw [raw, norm_smul, Real.norm_of_nonneg (gate_mem P hv a z).1, gate]; ring

lemma safe_le_mu (hv : ∀ j, 0 ≤ (c j).var) (a : EuclideanSpace ℝ κ) (z : EuclideanSpace ℝ π) :
    ‖safe P c a z‖ ≤ ‖mu P c a z‖ := by
  refine (norm_cap_le P.rho_pos _).trans ?_
  rw [raw, norm_smul, Real.norm_of_nonneg (gate_mem P hv a z).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (gate_mem P hv a z).2.le

/-- **B.3 Fade-out, quantitative**: if every prototype is at distance `≥ R_max - t`, then
`‖Δ_safe‖ ≤ (t/R_max)²/ε · ∑_j ‖r̂_j(z)‖`. -/
theorem safe_far_rate (hp : Function.Injective fun j => (c j).addr) (hv : ∀ j, 0 ≤ (c j).var)
    {a : EuclideanSpace ℝ κ} {t : ℝ} (ht : 0 ≤ t) (h : ∀ j, P.R - t ≤ ‖a - (c j).addr‖)
    (z : EuclideanSpace ℝ π) :
    ‖safe P c a z‖ ≤ (t / P.R) ^ 2 / P.eps * ∑ j, ‖(c j).rule z‖ := by
  refine (safe_le_mu P hv a z).trans ((norm_sum_le _ _).trans ?_)
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [norm_smul, Real.norm_of_nonneg (wt_nonneg P _ a j)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact div_le_div₀ (sq_nonneg _) (bump_le_far P hp ht (h j)) P.eps_pos
    (le_add_of_nonneg_right (sum_nonneg fun l _ => bump_nonneg P _ a l))

/-- **B.3 Fade-out, exact**: beyond `R_max` of every prototype the correction is `0`. -/
theorem safe_eq_zero_of_far (hp : Function.Injective fun j => (c j).addr)
    (hv : ∀ j, 0 ≤ (c j).var) {a : EuclideanSpace ℝ κ} (h : ∀ j, P.R ≤ ‖a - (c j).addr‖)
    (z : EuclideanSpace ℝ π) : safe P c a z = 0 := by
  have := safe_far_rate P hp hv (t := 0) le_rfl (fun j => by simpa using h j) z
  simpa using this

/-- **B.3 Fade-out under divergence**: if `V_dis + σ̄² → ∞` while `‖μ‖` stays bounded, then
`Δ_safe → 0`. (Along any filter, with dictionary and query allowed to vary.) -/
theorem safe_tendsto_zero {ι : Type*} {l : Filter ι} (c : ι → Fin M → Cell κ δ π)
    (a : ι → EuclideanSpace ℝ κ) (z : ι → EuclideanSpace ℝ π) (hv : ∀ i j, 0 ≤ (c i j).var) {C : ℝ}
    (hb : ∀ᶠ i in l, ‖mu P (c i) (a i) (z i)‖ ≤ C)
    (hd : Tendsto (fun i => dis P (c i) (a i) (z i) + sbar P (c i) (a i)) l atTop) :
    Tendsto (fun i => safe P (c i) (a i) (z i)) l (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (Tendsto.const_div_atTop hd (C ^ 3))
  filter_upwards [hb, hd.eventually_gt_atTop 0] with i h1 h2
  refine (safe_le P (hv i) _ _).trans ?_
  refine div_le_div₀ (pow_nonneg ((norm_nonneg _).trans h1) 3)
    (pow_le_pow_left₀ (norm_nonneg _) h1 3) h2 ?_
  linarith [sq_nonneg ‖mu P (c i) (a i) (z i)‖, P.eta_pos]

end Readout

end Part2

section Part3
open Finset
open scoped RealInnerProductSpace


/-! ## 7. The collision gate -/

section HeldOut
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι]

/-- Squared error of the gated table vector `α t` on the held-out residuals `r_i` of one bucket.
`α = 0` is the pure core, `α = 1` the un-gated lookup. -/
def heldOut (t : E) (r : ι → E) (α : ℝ) : ℝ := ∑ i, ‖r i - α • t‖ ^ 2

/-- The best scalar gate for a stored vector `t`: `⟨t, r̄⟩ / ‖t‖²`. -/
noncomputable def bestGate (t : E) (r : ι → E) : ℝ :=
  ⟪t, ∑ i, r i⟫ / (Fintype.card ι * ‖t‖ ^ 2)

lemma heldOut_eq [Nonempty ι] {t : E} (ht : t ≠ 0) (r : ι → E) (α : ℝ) :
    heldOut t r α = heldOut t r (bestGate t r) +
      Fintype.card ι * ‖t‖ ^ 2 * (α - bestGate t r) ^ 2 := by
  have e : ∀ α : ℝ, heldOut t r α =
      ∑ i, ‖r i‖ ^ 2 - 2 * α * ⟪t, ∑ i, r i⟫ + Fintype.card ι * (α ^ 2 * ‖t‖ ^ 2) := by
    intro α
    simp only [heldOut, norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, sum_add_distrib, sum_sub_distrib, inner_sum, mul_sum, sum_const, card_univ,
      nsmul_eq_mul]
    congr 2
    exact sum_congr rfl fun i _ => by rw [real_inner_comm]; ring
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ht' : ‖t‖ ^ 2 ≠ 0 := by positivity
  have hs : ⟪t, ∑ i, r i⟫ = Fintype.card ι * ‖t‖ ^ 2 * bestGate t r := by
    rw [bestGate]; field_simp
  rw [e, e, hs]; ring

lemma heldOut_lt_iff [Nonempty ι] {t : E} (ht : t ≠ 0) (r : ι → E) (α γ : ℝ) :
    heldOut t r α < heldOut t r γ ↔ (α - bestGate t r) ^ 2 < (γ - bestGate t r) ^ 2 := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h : 0 < Fintype.card ι * ‖t‖ ^ 2 := by positivity
  rw [heldOut_eq ht r α, heldOut_eq ht r γ, add_lt_add_iff_left, mul_lt_mul_iff_right₀ h]

/-- **B.4 Exact interval**: a gate `α ∈ (0,1)` strictly beats both the pure core and the un-gated
lookup iff `2α° - 1 < α < 2α°`, where `α° = bestGate`. -/
theorem gate_beats_both_iff [Nonempty ι] {t : E} (ht : t ≠ 0) (r : ι → E) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) : (heldOut t r α < heldOut t r 0 ∧ heldOut t r α < heldOut t r 1) ↔
      2 * bestGate t r - 1 < α ∧ α < 2 * bestGate t r := by
  rw [heldOut_lt_iff ht, heldOut_lt_iff ht]
  generalize bestGate t r = w
  constructor
  · rintro ⟨a, b⟩; constructor <;> nlinarith
  · rintro ⟨a, b⟩; constructor <;> nlinarith

/-- The stored-statistics gate `‖t‖²/(‖t‖² + s)` beats both alternatives iff the held-out mean
satisfies these two inequalities. -/
theorem plugin_beats_both_iff [Nonempty ι] {t : E} (ht : t ≠ 0) (r : ι → E) {s : ℝ} (hs : 0 < s) :
    (heldOut t r (‖t‖ ^ 2 / (‖t‖ ^ 2 + s)) < heldOut t r 0 ∧
      heldOut t r (‖t‖ ^ 2 / (‖t‖ ^ 2 + s)) < heldOut t r 1) ↔
    (2 * bestGate t r - 1) * (‖t‖ ^ 2 + s) < ‖t‖ ^ 2 ∧
      ‖t‖ ^ 2 < 2 * bestGate t r * (‖t‖ ^ 2 + s) := by
  have h : 0 < ‖t‖ ^ 2 := by positivity
  rw [gate_beats_both_iff ht r (by positivity) ((div_lt_one (by positivity)).2 (by linarith)),
    lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]

/-- Some gate in `[0,1]` strictly beats both alternatives iff `0 < α° < 1`. -/
theorem exists_gate_iff [Nonempty ι] {t : E} (ht : t ≠ 0) (r : ι → E) :
    (∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧ heldOut t r α < heldOut t r 0 ∧ heldOut t r α < heldOut t r 1) ↔
      0 < bestGate t r ∧ bestGate t r < 1 := by
  simp only [heldOut_lt_iff ht]
  generalize bestGate t r = w
  constructor
  · rintro ⟨α, h0, h1, a, b⟩; constructor <;> nlinarith
  · rintro ⟨a, b⟩; exact ⟨w, a.le, b.le, by nlinarith, by nlinarith⟩

/-- **On the fitting samples themselves the un-gated table cannot be beaten**: if `t` is the bucket
mean of the very residuals used for evaluation, any `α ≠ 1` is strictly worse. Strict gains of a gate
are necessarily held-out gains. -/
theorem insample_ungated_optimal [Nonempty ι] {t : E} (r : ι → E)
    (hm : ∑ i, r i = (Fintype.card ι : ℝ) • t) (α : ℝ) :
    heldOut t r α = heldOut t r 1 + Fintype.card ι * ‖t‖ ^ 2 * (α - 1) ^ 2 := by
  by_cases ht : t = 0
  · simp [heldOut, ht]
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ht' : ‖t‖ ^ 2 ≠ 0 := by positivity
  have hb : bestGate t r = 1 := by
    rw [bestGate, hm, inner_smul_right, real_inner_self_eq_norm_sq]
    exact div_self (mul_ne_zero hc ht')
  rw [heldOut_eq ht r α, hb]

/-- **No free lunch, sign form**: for any nonzero correction `c` and any truth `r`, the correction
is strictly worse than the pure core on at least one of the two worlds `r`, `-r`. -/
theorem sign_no_free_lunch {c : E} (hc : c ≠ 0) (r : E) :
    ‖r‖ ^ 2 < ‖r - c‖ ^ 2 ∨ ‖-r‖ ^ 2 < ‖-r - c‖ ^ 2 := by
  by_contra h
  push Not at h
  have h1 := norm_sub_sq_real r c
  have h2 := norm_sub_sq_real (-r) c
  rw [inner_neg_left] at h2
  have : 0 < ‖c‖ ^ 2 := by positivity
  linarith [h.1, h.2]

end HeldOut

section IID
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : Type*} [Fintype S] {n : ℕ}

/-- A finite probability distribution. -/
structure IsDist (p : S → ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ p s
  sum_one : ∑ s, p s = 1

/-- Population mean of the residual in a bucket. -/
def popMean (p : S → ℝ) (u : S → E) : E := ∑ s, p s • u s

/-- Population within-bucket (collision) variance. -/
def popVar (p : S → ℝ) (u : S → E) : ℝ := ∑ s, p s * ‖u s - popMean p u‖ ^ 2

/-- Probability of an i.i.d. training sample. -/
def prodP (p : S → ℝ) (s : Fin n → S) : ℝ := ∏ k, p (s k)

/-- The stored bucket mean. -/
noncomputable def sampleMean (u : S → E) (s : Fin n → S) : E := (n : ℝ)⁻¹ • ∑ k, u (s k)

/-- Expected squared error on a fresh draw when the prediction `g s` is computed from the training
sample `s`; both expectations are exact finite sums. -/
def risk (p : S → ℝ) (u : S → E) (g : (Fin n → S) → E) : ℝ :=
  ∑ s, prodP p s * ∑ q, p q * ‖u q - g s‖ ^ 2

lemma sum_cons {F : Type*} [AddCommMonoid F] (f : (Fin (n + 1) → S) → F) :
    ∑ s, f s = ∑ a, ∑ t : Fin n → S, f (Fin.cons a t) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => S).sum_comp, Fintype.sum_prod_type]; rfl

lemma prodP_cons (p : S → ℝ) (a : S) (t : Fin n → S) :
    prodP p (Fin.cons a t : Fin (n + 1) → S) = p a * prodP p t := by
  simp [prodP, Fin.prod_univ_succ]

lemma IsDist.prodP_nonneg {p : S → ℝ} (h : IsDist p) (s : Fin n → S) : 0 ≤ prodP p s :=
  prod_nonneg fun _ _ => h.nonneg _

lemma IsDist.sum_prodP {p : S → ℝ} (h : IsDist p) : ∀ n, ∑ s : Fin n → S, prodP p s = 1
  | 0 => by simp [prodP]
  | n + 1 => by
    rw [sum_cons]; simp only [prodP_cons, ← mul_sum, h.sum_prodP n, mul_one, h.sum_one]

lemma IsDist.sum_dev {p : S → ℝ} (h : IsDist p) (u : S → E) :
    ∑ s, p s • (u s - popMean p u) = 0 := by
  simp only [smul_sub, sum_sub_distrib, ← sum_smul, h.sum_one, one_smul]
  exact sub_self _

/-- First and second moments of a sum of `n` i.i.d. centred vectors. -/
lemma IsDist.moments {p : S → ℝ} (h : IsDist p) {c : S → E} (hc : ∑ s, p s • c s = 0) :
    ∀ n, ∑ s : Fin n → S, prodP p s • ∑ k, c (s k) = 0 ∧
      ∑ s : Fin n → S, prodP p s * ‖∑ k, c (s k)‖ ^ 2 = n * ∑ a, p a * ‖c a‖ ^ 2
  | 0 => by simp
  | n + 1 => by
    obtain ⟨h1, h2⟩ := h.moments hc n
    have hs := h.sum_prodP n
    constructor
    · rw [sum_cons]
      simp only [prodP_cons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, smul_add,
        sum_add_distrib, mul_smul, ← smul_sum, h1, smul_zero, add_zero]
      simp only [← sum_smul, hs, one_smul, hc]
    · rw [sum_cons]
      have e : ∀ a : S, ∑ t : Fin n → S, prodP p (Fin.cons a t : Fin (n + 1) → S) *
          ‖∑ k, c ((Fin.cons a t : Fin (n + 1) → S) k)‖ ^ 2 =
          p a * ‖c a‖ ^ 2 + p a * (n * ∑ a, p a * ‖c a‖ ^ 2) := by
        intro a
        have e1 : ∀ t : Fin n → S, prodP p (Fin.cons a t : Fin (n + 1) → S) *
            ‖∑ k, c ((Fin.cons a t : Fin (n + 1) → S) k)‖ ^ 2 =
            p a * (‖c a‖ ^ 2 * prodP p t) + 2 * p a * ⟪c a, prodP p t • ∑ k, c (t k)⟫ +
              p a * (prodP p t * ‖∑ k, c (t k)‖ ^ 2) := by
          intro t
          simp only [prodP_cons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
          rw [norm_add_sq_real, inner_smul_right]; ring
        simp only [e1, sum_add_distrib, ← mul_sum, ← inner_sum, h1, inner_zero_right, mul_zero,
          add_zero, hs, mul_one, h2]
      simp only [e, sum_add_distrib, ← sum_mul, h.sum_one, one_mul]
      push_cast; ring

/-- Bias–variance split for any estimator computed from the training sample. -/
theorem risk_eq {p : S → ℝ} (h : IsDist p) (u : S → E) (g : (Fin n → S) → E) :
    risk p u g = popVar p u + ∑ s, prodP p s * ‖popMean p u - g s‖ ^ 2 := by
  have e : ∀ x : E, ∑ q, p q * ‖u q - x‖ ^ 2 = popVar p u + ‖popMean p u - x‖ ^ 2 := by
    intro x
    have e1 : ∀ q, p q * ‖u q - x‖ ^ 2 = p q * ‖u q - popMean p u‖ ^ 2 +
        2 * ⟪p q • (u q - popMean p u), popMean p u - x⟫ + p q * ‖popMean p u - x‖ ^ 2 := by
      intro q
      rw [show u q - x = (u q - popMean p u) + (popMean p u - x) by abel, norm_add_sq_real,
        real_inner_smul_left]; ring
    simp only [e1, sum_add_distrib, ← mul_sum, ← sum_inner, h.sum_dev, inner_zero_left, mul_zero,
      add_zero, ← sum_mul, h.sum_one, one_mul]
    rfl
  simp only [risk, e, mul_add, sum_add_distrib, ← sum_mul, h.sum_prodP, one_mul]

/-- **Exact risk of the gated table**:
`E‖r - α r̄‖² = σ² + (1-α)²‖m‖² + α² σ²/n`. -/
theorem risk_gate {p : S → ℝ} (h : IsDist p) (u : S → E) (hn : 0 < n) (α : ℝ) :
    risk p u (fun s : Fin n → S => α • sampleMean u s) =
      popVar p u + ((1 - α) ^ 2 * ‖popMean p u‖ ^ 2 + α ^ 2 * (popVar p u / n)) := by
  rw [risk_eq h]
  congr 1
  obtain ⟨h1, h2⟩ := h.moments (h.sum_dev u) n
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set m := popMean p u
  obtain ⟨D, hD⟩ : ∃ D : (Fin n → S) → E, ∀ s, ∑ k, (u (s k) - m) = D s := ⟨_, fun _ => rfl⟩
  simp only [hD] at h1 h2
  have e : ∀ s : Fin n → S, prodP p s * ‖m - α • sampleMean u s‖ ^ 2 =
      (1 - α) ^ 2 * ‖m‖ ^ 2 * prodP p s -
        2 * ((1 - α) * (α * (n : ℝ)⁻¹)) * ⟪m, prodP p s • D s⟫ +
        (α * (n : ℝ)⁻¹) ^ 2 * (prodP p s * ‖D s‖ ^ 2) := by
    intro s
    have e1 : m - α • sampleMean u s = (1 - α) • m - (α * (n : ℝ)⁻¹) • D s := by
      rw [← hD, sampleMean, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, smul_sub,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hn', mul_one,
        sub_smul, one_smul]
      abel
    rw [e1, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, inner_smul_right,
      inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← inner_sum, h1, inner_zero_right,
    mul_zero, sub_zero, h.sum_prodP, mul_one, h2]
  change _ + _ * (_ * popVar p u) = _
  field_simp

/-- The Wiener / James–Stein gate `‖m‖² / (‖m‖² + σ²/n)`. -/
noncomputable def wiener (n : ℕ) (p : S → ℝ) (u : S → E) : ℝ :=
  ‖popMean p u‖ ^ 2 / (‖popMean p u‖ ^ 2 + popVar p u / n)

lemma IsDist.popVar_nonneg {p : S → ℝ} (h : IsDist p) (u : S → E) : 0 ≤ popVar p u :=
  sum_nonneg fun s _ => mul_nonneg (h.nonneg s) (sq_nonneg _)

lemma wiener_mem {p : S → ℝ} (h : IsDist p) (u : S → E) :
    0 ≤ wiener n p u ∧ wiener n p u ≤ 1 := by
  have := h.popVar_nonneg u
  exact ⟨by unfold wiener; positivity,
    div_le_one_of_le₀ (le_add_of_nonneg_right (by positivity)) (by positivity)⟩

/-- The risk is a parabola with vertex at the Wiener gate. -/
theorem risk_gate_eq_wiener {p : S → ℝ} (h : IsDist p) (u : S → E) (hn : 0 < n) (α : ℝ) :
    risk p u (fun s : Fin n → S => α • sampleMean u s) =
      risk p u (fun s : Fin n → S => wiener n p u • sampleMean u s) +
        (‖popMean p u‖ ^ 2 + popVar p u / n) * (α - wiener n p u) ^ 2 := by
  rw [risk_gate h u hn, risk_gate h u hn]
  have hv := h.popVar_nonneg u
  by_cases h0 : ‖popMean p u‖ ^ 2 + popVar p u / n = 0
  · have h1 : popVar p u / n = 0 := by nlinarith [sq_nonneg ‖popMean p u‖, div_nonneg hv n.cast_nonneg]
    have h2 : ‖popMean p u‖ ^ 2 = 0 := by linarith
    rw [h1, h2]; ring
  · have hw : wiener n p u * (‖popMean p u‖ ^ 2 + popVar p u / n) = ‖popMean p u‖ ^ 2 := by
      rw [wiener, div_mul_cancel₀ _ h0]
    linear_combination (2 * α - 2 * wiener n p u) * hw

/-- **B.4 Non-harm, and exact strictness**: the Wiener gate is never worse than any other gate; it
strictly beats both the pure core and the un-gated table iff the bucket carries signal (`m ≠ 0`) and
collision noise (`σ² > 0`). -/
theorem wiener_optimal {p : S → ℝ} (h : IsDist p) (u : S → E) (hn : 0 < n) :
    (∀ α : ℝ, risk p u (fun s : Fin n → S => wiener n p u • sampleMean u s) ≤
      risk p u (fun s : Fin n → S => α • sampleMean u s)) ∧
    ((risk p u (fun s : Fin n → S => wiener n p u • sampleMean u s) <
        risk p u (fun s : Fin n → S => (0 : ℝ) • sampleMean u s) ∧
      risk p u (fun s : Fin n → S => wiener n p u • sampleMean u s) <
        risk p u (fun s : Fin n → S => (1 : ℝ) • sampleMean u s)) ↔
      popMean p u ≠ 0 ∧ 0 < popVar p u) := by
  have hv := h.popVar_nonneg u
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun α => ?_, ?_⟩
  · rw [risk_gate_eq_wiener h u hn α]
    exact le_add_of_nonneg_right (by positivity)
  rw [risk_gate_eq_wiener h u hn 0, risk_gate_eq_wiener h u hn 1, lt_add_iff_pos_right,
    lt_add_iff_pos_right]
  constructor
  · rintro ⟨h0, h1⟩
    constructor
    · intro hm; simp [wiener, hm] at h0
    · refine lt_of_le_of_ne hv fun hv0 => ?_
      by_cases hm : popMean p u = 0
      · simp [wiener, hm] at h0
      · have : ‖popMean p u‖ ^ 2 ≠ 0 := by positivity
        rw [wiener, ← hv0, zero_div, add_zero, div_self this] at h1
        simp at h1
  · rintro ⟨hm, hv0⟩
    have h2 : 0 < ‖popMean p u‖ ^ 2 := by positivity
    have h3 : 0 < popVar p u / n := by positivity
    have h4 : 0 < wiener n p u := by unfold wiener; positivity
    have h5 : wiener n p u < 1 := by rw [wiener, div_lt_one (by positivity)]; linarith
    constructor
    · have : 0 < (0 - wiener n p u) ^ 2 := by nlinarith
      positivity
    · have : 0 < (1 - wiener n p u) ^ 2 := by nlinarith
      positivity

/-- **The raw-variance gate over-shrinks large buckets.** With `σ²` in place of `σ²/n`, i.e.
`α = ‖m‖²/(‖m‖² + σ²)`, the gated table still always beats the pure core, but it beats the un-gated
table iff `n < 2 + σ²/‖m‖²`. -/
theorem raw_variance_gate {p : S → ℝ} (h : IsDist p) (u : S → E) (hn : 0 < n)
    (hm : popMean p u ≠ 0) (hv : 0 < popVar p u) :
    risk p u (fun s : Fin n → S =>
        (‖popMean p u‖ ^ 2 / (‖popMean p u‖ ^ 2 + popVar p u)) • sampleMean u s) <
      risk p u (fun s : Fin n → S => (0 : ℝ) • sampleMean u s) ∧
    (risk p u (fun s : Fin n → S =>
        (‖popMean p u‖ ^ 2 / (‖popMean p u‖ ^ 2 + popVar p u)) • sampleMean u s) <
      risk p u (fun s : Fin n → S => (1 : ℝ) • sampleMean u s) ↔
        (n : ℝ) < 2 + popVar p u / ‖popMean p u‖ ^ 2) := by
  have hM : 0 < ‖popMean p u‖ ^ 2 := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  simp only [risk_gate h u hn]
  generalize ‖popMean p u‖ ^ 2 = M at *
  generalize popVar p u = v at *
  generalize (n : ℝ) = k at *
  constructor
  · have e : v + ((1 - 0) ^ 2 * M + 0 ^ 2 * (v / k)) -
        (v + ((1 - M / (M + v)) ^ 2 * M + (M / (M + v)) ^ 2 * (v / k))) =
        M ^ 2 / (k * (M + v) ^ 2) * (k * M + (2 * k - 1) * v) := by field_simp; ring
    have : 0 < M ^ 2 / (k * (M + v) ^ 2) * (k * M + (2 * k - 1) * v) := by
      have : 0 < 2 * k - 1 := by linarith
      positivity
    linarith
  · have e : v + ((1 - 1) ^ 2 * M + 1 ^ 2 * (v / k)) -
        (v + ((1 - M / (M + v)) ^ 2 * M + (M / (M + v)) ^ 2 * (v / k))) =
        v ^ 2 / (k * (M + v) ^ 2) * (2 * M + v - k * M) := by field_simp; ring
    have hc : 0 < v ^ 2 / (k * (M + v) ^ 2) := by positivity
    have e2 : 2 + v / M = (2 * M + v) / M := by field_simp
    rw [← sub_pos, e, mul_pos_iff_of_pos_left hc, sub_pos, e2, lt_div_iff₀ hM]

/-- In a zero-mean bucket nothing computed from training data beats the pure core. -/
theorem core_unbeatable {p : S → ℝ} (h : IsDist p) {u : S → E} (hm : popMean p u = 0)
    (g : (Fin n → S) → E) : risk p u (fun _ : Fin n → S => (0 : E)) ≤ risk p u g := by
  rw [risk_eq h, risk_eq h]
  simp only [hm, sub_zero, norm_zero]
  have : 0 ≤ ∑ s : Fin n → S, prodP p s * ‖0 - g s‖ ^ 2 :=
    sum_nonneg fun s _ => mul_nonneg (h.prodP_nonneg s) (sq_nonneg _)
  simpa using this

/-- **B.4 No universal strict win.** Whatever rule `g` turns training samples into a prediction,
(i) some distribution with genuine collision noise makes the pure core at least as good, and
(ii) some distribution makes the un-gated table at least as good. -/
theorem no_universal_win {e : E} (he : e ≠ 0) (hn : 0 < n) (g : (Fin n → E) → E) :
    (∃ (p : Bool → ℝ) (u : Bool → E), IsDist p ∧ 0 < popVar p u ∧
      risk p u (fun _ : Fin n → Bool => (0 : E)) ≤ risk p u fun s : Fin n → Bool => g (u ∘ s)) ∧
    ∃ (p : Bool → ℝ) (u : Bool → E), IsDist p ∧
      risk p u (fun s : Fin n → Bool => sampleMean u s) ≤
        risk p u fun s : Fin n → Bool => g (u ∘ s) := by
  have hp : IsDist fun _ : Bool => (1 / 2 : ℝ) := ⟨fun _ => by norm_num, by simp⟩
  constructor
  · have hm : popMean (fun _ : Bool => (1 / 2 : ℝ)) (fun b => if b then e else -e) = 0 := by
      simp [popMean]
    refine ⟨_, fun b => if b then e else -e, hp, ?_, core_unbeatable hp hm _⟩
    have : 0 < ‖e‖ ^ 2 := by positivity
    simp only [popVar, hm, sub_zero, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false,
      norm_neg]
    linarith
  · refine ⟨_, fun _ => e, hp, ?_⟩
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have h0 : ∀ s : Fin n → Bool, sampleMean (fun _ : Bool => e) s = e := fun s => by
      rw [sampleMean, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ hn', one_smul]
    have h1 : risk (fun _ : Bool => (1 / 2 : ℝ)) (fun _ => e)
        (fun s : Fin n → Bool => sampleMean (fun _ : Bool => e) s) = 0 := by
      simp only [risk, h0, sub_self, norm_zero]; simp
    rw [h1]
    exact sum_nonneg fun s _ => mul_nonneg (hp.prodP_nonneg s)
      (sum_nonneg fun q _ => mul_nonneg (hp.nonneg q) (sq_nonneg _))

end IID

end Part3

section Part4
open Matrix Finset Filter Topology


/-! ## 8. Standard Top-K softmax jumps where the truncated bump is continuous -/

section Weights
variable {κ : Type*} [Fintype κ] {M : ℕ} (P : Par M) {p : Fin M → EuclideanSpace ℝ κ}

/-- If at most `K` prototypes are closer than `t`, then `d_{(K+1)} ≥ t`. -/
lemma le_dnext {a : EuclideanSpace ℝ κ} {t : ℝ}
    (h : (univ.filter fun j => ‖a - p j‖ < t).card ≤ P.K) : t ≤ dnext P p a :=
  not_lt.1 fun h' => absurd ((kth_lt_iff _ P.K_lt t).1 h') (not_lt.2 h)

lemma rcut_eq {a : EuclideanSpace ℝ κ}
    (h : (univ.filter fun j => ‖a - p j‖ < P.R).card ≤ P.K) : rcut P p a = P.R :=
  min_eq_right (le_dnext P h)

end Weights

lemma card3 (q : Fin 3 → Prop) [DecidablePred q] : (univ.filter q).card =
    (if q 0 then 1 else 0) + (if q 1 then 1 else 0) + (if q 2 then 1 else 0) := by
  rw [card_filter, Fin.sum_univ_three]

/-- Rank of `j` in the ordering by distance, ties broken by index (0 = nearest). -/
noncomputable def rk {M : ℕ} (f : Fin M → ℝ) (j : Fin M) : ℕ :=
  (univ.filter fun i => f i < f j ∨ (f i = f j ∧ i < j)).card

/-- Standard Top-K softmax weights for the distance vector `f` at inverse temperature `β`. -/
noncomputable def softTopK {M : ℕ} (β : ℝ) (K : ℕ) (f : Fin M → ℝ) (j : Fin M) : ℝ :=
  if rk f j < K then
    Real.exp (-β * f j) / ∑ i ∈ univ.filter (fun i => rk f i < K), Real.exp (-β * f i)
  else 0

/-- The point `(t, 0)` of the plane. -/
def pt (t : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, 0]

lemma pt_sub (s t : ℝ) : pt s - pt t = pt (s - t) := by
  ext i; fin_cases i <;> simp [pt]

lemma norm_pt (t : ℝ) : ‖pt t‖ = |t| := by
  rw [← abs_of_nonneg (norm_nonneg (pt t)), ← sq_eq_sq_iff_abs_eq_abs,
    EuclideanSpace.real_norm_sq_eq]
  simp [pt, Fin.sum_univ_two]

lemma continuous_pt : Continuous pt := by
  unfold pt
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_id
  · exact continuous_const

/-- Three prototypes `(0,0), (-1,0), (1,0)`. -/
def swapP (j : Fin 3) : EuclideanSpace ℝ (Fin 2) := pt (![0, -1, 1] j)

lemma swapP_injective : Function.Injective swapP := by
  intro i j h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  fin_cases i <;> fin_cases j <;> simp [swapP, pt] at h1 ⊢ <;> norm_num at h1

/-- Distances from `(t,0)` to the three prototypes. -/
noncomputable def swapD (a : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ := fun j => ‖a - swapP j‖

lemma swapD_pt (t : ℝ) : swapD (pt t) = ![|t|, |t + 1|, |t - 1|] := by
  ext j; fin_cases j <;> simp [swapD, swapP, pt_sub, norm_pt]

lemma soft_right {β t : ℝ} (h0 : 0 < t) (h1 : t < 1 / 2) : softTopK β 2 (swapD (pt t)) 2 =
    Real.exp (-β * (1 - t)) / (Real.exp (-β * t) + Real.exp (-β * (1 - t))) := by
  have e : swapD (pt t) = ![t, t + 1, 1 - t] := by
    rw [swapD_pt, abs_of_pos h0, abs_of_pos (by linarith), abs_of_neg (by linarith), neg_sub]
  have a1 : ¬ t + 1 < 1 - t := by linarith
  have a2 : t < 1 - t := by linarith
  have a3 : ¬ 1 - t < t := by linarith
  have a4 : 1 - t < t + 1 := by linarith
  have a5 : ¬ t + 1 = 1 - t := fun h => by linarith
  have r0 : rk (swapD (pt t)) 0 = 0 := by
    rw [e, rk, card3]; simp [a3]
  have r1 : rk (swapD (pt t)) 1 = 2 := by
    rw [e, rk, card3]; simp [a4]
  have r2 : rk (swapD (pt t)) 2 = 1 := by
    rw [e, rk, card3]; simp [a1, a2, a5]
  rw [softTopK, ite_eq_left (by rw [r2]; norm_num), sum_filter, Fin.sum_univ_three, r0, r1, r2, e]
  simp

lemma soft_left {β t : ℝ} (h0 : t < 0) (h1 : -(1 / 2) < t) : softTopK β 2 (swapD (pt t)) 2 = 0 := by
  have e : swapD (pt t) = ![-t, t + 1, 1 - t] := by
    rw [swapD_pt, abs_of_neg h0, abs_of_pos (by linarith), abs_of_neg (by linarith), neg_sub]
  have a1 : t + 1 < 1 - t := by linarith
  have a2 : -t < 1 - t := by linarith
  have r2 : rk (swapD (pt t)) 2 = 2 := by
    rw [e, rk, card3]; simp [a1, a2]
  rw [softTopK, r2, ite_eq_right (lt_irrefl 2)]

lemma swap_tie : kth (swapD (pt 0)) (K := 1) (by norm_num) = 1 ∧
    kth (swapD (pt 0)) (K := 2) (by norm_num) = 1 := by
  have e : swapD (pt 0) = ![0, 1, 1] := by rw [swapD_pt]; norm_num
  constructor <;> refine le_antisymm ((kth_le_iff _ _ _).2 ?_)
    (not_lt.1 fun h => absurd ((kth_lt_iff _ _ _).1 h) ?_) <;> rw [e] <;>
    simp [card3]

/-- **Anti-jump witness.** At `a₀ = (0,0)`, with `K = 2` and prototypes `(0,0), (-1,0), (1,0)`, the
2nd and 3rd neighbours tie. For every inverse temperature `β`, the Top-2 softmax weight of prototype
`(1,0)` has left limit `0` and right limit `e^{-β}/(1+e^{-β}) > 0`, so it is discontinuous (whatever
the tie-breaking at `a₀`). For every choice of hyperparameters with `K = 2`, the truncated-bump
weights are continuous there, and both tied prototypes have weight `0`. -/
theorem anti_jump (β : ℝ) (P : Par 3) :
    (kth (swapD (pt 0)) (K := 1) (by norm_num) = kth (swapD (pt 0)) (K := 2) (by norm_num)) ∧
    Tendsto (fun t => softTopK β 2 (swapD (pt t)) 2) (𝓝[<] 0) (𝓝 0) ∧
    Tendsto (fun t => softTopK β 2 (swapD (pt t)) 2) (𝓝[>] 0)
      (𝓝 (Real.exp (-β) / (1 + Real.exp (-β)))) ∧
    0 < Real.exp (-β) / (1 + Real.exp (-β)) ∧
    ¬ ContinuousAt (fun a => softTopK β 2 (swapD a) 2) (pt 0) ∧
    (∀ j, ContinuousAt (fun a => wt P swapP a j) (pt 0)) ∧
    (P.K = 2 → wt P swapP (pt 0) 1 = 0 ∧ wt P swapP (pt 0) 2 = 0) := by
  have hL : Tendsto (fun t => softTopK β 2 (swapD (pt t)) 2) (𝓝[<] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (-(1 / 2) : ℝ) < 0 by norm_num)] with t ht
    exact (soft_left ht.2 ht.1).symm
  have hR : Tendsto (fun t => softTopK β 2 (swapD (pt t)) 2) (𝓝[>] 0)
      (𝓝 (Real.exp (-β) / (1 + Real.exp (-β)))) := by
    have hc : Continuous fun t : ℝ =>
        Real.exp (-β * (1 - t)) / (Real.exp (-β * t) + Real.exp (-β * (1 - t))) := by
      have c1 : Continuous fun t : ℝ => Real.exp (-β * (1 - t)) := by fun_prop
      have c2 : Continuous fun t : ℝ => Real.exp (-β * t) := by fun_prop
      exact c1.div (c2.add c1) fun t => (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
    have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simp only [sub_zero, mul_one, mul_zero, Real.exp_zero] at h0
    refine h0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
    exact (soft_right ht.1 ht.2).symm
  have hpos : 0 < Real.exp (-β) / (1 + Real.exp (-β)) := by positivity
  refine ⟨swap_tie.1.trans swap_tie.2.symm, hL, hR, hpos, fun hc => ?_,
    fun j => (continuous_wt P swapP_injective j).continuousAt, fun hK => ?_⟩
  · have h1 : Tendsto (fun t => softTopK β 2 (swapD (pt t)) 2) (𝓝 0)
        (𝓝 (softTopK β 2 (swapD (pt 0)) 2)) :=
      Tendsto.comp (g := fun a => softTopK β 2 (swapD a) 2) hc (continuous_pt.tendsto 0)
    have h2 := tendsto_nhds_unique (h1.mono_left nhdsWithin_le_nhds) hL
    have h3 := tendsto_nhds_unique (h1.mono_left nhdsWithin_le_nhds) hR
    rw [← h3, h2] at hpos; exact lt_irrefl _ hpos
  · have h1 : dnext P swapP (pt 0) = 1 := by
      have := swap_tie.2
      obtain ⟨K, _, hK', _⟩ := P
      dsimp at hK; subst hK
      exact this
    have h2 : ∀ j, swapD (pt 0) j = 1 → wt P swapP (pt 0) j = 0 := fun j hj =>
      wt_eq_zero_of_dnext_le P swapP_injective (by rw [h1]; exact hj.ge)
    exact ⟨h2 1 (by rw [swapD_pt]; norm_num), h2 2 (by rw [swapD_pt]; norm_num)⟩

/-! ### Two limits of the construction -/

lemma not_differentiableAt_abs : ¬ DifferentiableAt ℝ (fun t : ℝ => |t|) 0 := by
  intro h
  have hr : HasDerivWithinAt (fun t : ℝ => |t|) 1 (Set.Ici 0) 0 :=
    (hasDerivWithinAt_id _ _).congr (fun _ h => abs_of_nonneg h) abs_zero
  have hl : HasDerivWithinAt (fun t : ℝ => |t|) (-1) (Set.Iic 0) 0 :=
    (hasDerivWithinAt_neg _ _).congr (fun _ h => abs_of_nonpos h) (by simp)
  have a := (uniqueDiffOn_Ici (0 : ℝ) 0 Set.self_mem_Ici).eq_deriv _ h.hasDerivAt.hasDerivWithinAt hr
  have b := (uniqueDiffOn_Iic (0 : ℝ) 0 Set.self_mem_Iic).eq_deriv _ h.hasDerivAt.hasDerivWithinAt hl
  linarith

/-- **The readout is `C⁰`, not `C¹`**: the weights have a cone point at the prototypes. -/
theorem weights_not_C1 : ∃ P : Par 3, ¬ DifferentiableAt ℝ (fun a => wt P swapP a 0) (pt 0) := by
  refine ⟨⟨2, by norm_num, by norm_num, 1 / 2, by norm_num, 1, one_pos, 1, one_pos, 1, one_pos⟩,
    fun hd => ?_⟩
  set P : Par 3 :=
    ⟨2, by norm_num, by norm_num, 1 / 2, by norm_num, 1, one_pos, 1, one_pos, 1, one_pos⟩ with hP
  have hpt : DifferentiableAt ℝ pt 0 := by
    have : pt = fun t => t • pt 1 := by
      ext t i; fin_cases i <;> simp [pt]
    rw [this]; exact differentiableAt_id.smul_const _
  have hg : DifferentiableAt ℝ (fun t => wt P swapP (pt t) 0) 0 :=
    DifferentiableAt.comp (g := fun a => wt P swapP a 0) (0 : ℝ) hd hpt
  have hval : ∀ t : ℝ, |t| < 1 / 2 →
      wt P swapP (pt t) 0 = (1 - 2 * |t|) ^ 2 / (1 + (1 - 2 * |t|) ^ 2) := by
    intro t ht
    obtain ⟨h1, h2⟩ := abs_lt.1 ht
    have d0 : ‖pt t - swapP 0‖ = |t| := congrFun (swapD_pt t) 0
    have d1 : ‖pt t - swapP 1‖ = t + 1 :=
      (congrFun (swapD_pt t) 1).trans (abs_of_pos (by linarith))
    have d2 : ‖pt t - swapP 2‖ = 1 - t :=
      (congrFun (swapD_pt t) 2).trans ((abs_of_neg (by linarith)).trans (neg_sub _ _))
    have hc : rcut P swapP (pt t) = 1 / 2 := by
      refine rcut_eq P ?_
      rw [card3, d0, d1, d2]
      rw [ite_eq_right (show ¬ t + 1 < P.R by simp only [hP]; linarith),
        ite_eq_right (show ¬ 1 - t < P.R by simp only [hP]; linarith)]
      split_ifs <;> simp [hP]
    have b0 : bump P swapP (pt t) 0 = (1 - 2 * |t|) ^ 2 := by
      rw [bump, hc, d0, max_eq_right (by linarith)]; ring
    have b1 : bump P swapP (pt t) 1 = 0 :=
      bump_eq_zero P swapP_injective (by rw [hc, d1]; linarith)
    have b2 : bump P swapP (pt t) 2 = 0 :=
      bump_eq_zero P swapP_injective (by rw [hc, d2]; linarith)
    rw [wt, Fin.sum_univ_three, b0, b1, b2, add_zero, add_zero]
  have h0 : wt P swapP (pt 0) 0 = 1 / 2 := by rw [hval 0 (by norm_num)]; norm_num
  refine not_differentiableAt_abs ?_
  have hG : DifferentiableAt ℝ (fun t => (1 - √(wt P swapP (pt t) 0 /
      (1 - wt P swapP (pt t) 0))) / 2) 0 := by
    refine ((differentiableAt_const _).sub (DifferentiableAt.sqrt
      (hg.div ((differentiableAt_const _).sub hg) ?_) ?_)).div_const _
    · change 1 - wt P swapP (pt 0) 0 ≠ 0
      rw [h0]; norm_num
    · change wt P swapP (pt 0) 0 / (1 - wt P swapP (pt 0) 0) ≠ 0
      rw [h0]; norm_num
  refine hG.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (show (-(1 / 2) : ℝ) < 0 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
  have ht' : |t| < 1 / 2 := abs_lt.2 ht
  have hx : 0 < 1 - 2 * |t| := by linarith
  rw [hval t ht']
  have : (1 - 2 * |t|) ^ 2 / (1 + (1 - 2 * |t|) ^ 2) /
      (1 - (1 - 2 * |t|) ^ 2 / (1 + (1 - 2 * |t|) ^ 2)) = (1 - 2 * |t|) ^ 2 := by
    have : 1 + (1 - 2 * |t|) ^ 2 ≠ 0 := by positivity
    field_simp; ring
  rw [this, Real.sqrt_sq hx.le]; ring

/-- Dictionary whose two active rules disagree more and more: means `(3s,0)`, `(s,0)`. -/
def divCell (s : ℝ) (j : Fin 3) : Cell (Fin 2) (Fin 2) (Fin 2) :=
  ⟨pt (![-1, 1, 3] j), pt (![3 * s, s, 0] j), 0, 0, 0⟩

/-- **Divergent disagreement alone does not switch the correction off**: here `V_dis → ∞`, but
`‖μ‖` grows with it and `‖Δ_safe‖ ≥ 3/10` throughout. The boundedness hypothesis of
`safe_tendsto_zero` cannot be dropped. -/
theorem divergence_needs_bounded_mean : ∃ P : Par 3,
    Tendsto (fun n : ℕ => dis P (divCell n) (pt 0) (pt 0)) atTop atTop ∧
    (∀ n : ℕ, 1 ≤ n → 3 / 10 ≤ ‖safe P (divCell n) (pt 0) (pt 0)‖) ∧
    ¬ Tendsto (fun n : ℕ => safe P (divCell n) (pt 0) (pt 0)) atTop (𝓝 0) := by
  refine ⟨⟨2, by norm_num, by norm_num, 2, by norm_num, 1 / 2, by norm_num, 1, one_pos, 1, one_pos⟩,
    ?_⟩
  set P : Par 3 :=
    ⟨2, by norm_num, by norm_num, 2, by norm_num, 1 / 2, by norm_num, 1, one_pos, 1, one_pos⟩ with hP
  let q : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun j => pt (![-1, 1, 3] j)
  have hq : Function.Injective q := by
    intro i j h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    fin_cases i <;> fin_cases j <;> simp [q, pt] at h1 ⊢ <;> norm_num at h1
  have d0 : ‖pt 0 - q 0‖ = 1 := by simp [q, pt_sub, norm_pt]
  have d1 : ‖pt 0 - q 1‖ = 1 := by simp [q, pt_sub, norm_pt]
  have d2 : ‖pt 0 - q 2‖ = 3 := by simp [q, pt_sub, norm_pt]
  have hc : rcut P q (pt 0) = 2 := by
    refine rcut_eq P ?_
    rw [card3, d0, d1, d2]; simp only [hP]; norm_num
  have b0 : bump P q (pt 0) 0 = 1 / 4 := by rw [bump, hc, d0, max_eq_right] <;> norm_num
  have b1 : bump P q (pt 0) 1 = 1 / 4 := by rw [bump, hc, d1, max_eq_right] <;> norm_num
  have b2 : bump P q (pt 0) 2 = 0 := bump_eq_zero P hq (by rw [hc, d2]; norm_num)
  have hS : P.eps + ∑ l, bump P q (pt 0) l = 1 := by
    rw [Fin.sum_univ_three, b0, b1, b2]; simp only [hP]; norm_num
  have w0 : wt P q (pt 0) 0 = 1 / 4 := by rw [wt, hS, b0]; norm_num
  have w1 : wt P q (pt 0) 1 = 1 / 4 := by rw [wt, hS, b1]; norm_num
  have w2 : wt P q (pt 0) 2 = 0 := by rw [wt, b2, zero_div]
  have hrule : ∀ (s : ℝ) j, (divCell s j).rule (pt 0) = pt (![3 * s, s, 0] j) := by
    intro s j; simp [Cell.rule, divCell]
  have hsm : ∀ x y : ℝ, x • pt y = pt (x * y) := by
    intro x y; ext i; fin_cases i <;> simp [pt]
  have hadd : ∀ x y : ℝ, pt x + pt y = pt (x + y) := by
    intro x y; ext i; fin_cases i <;> simp [pt]
  have hmu : ∀ s : ℝ, mu P (divCell s) (pt 0) (pt 0) = pt s := by
    intro s
    change ∑ j, wt P q (pt 0) j • (divCell s j).rule (pt 0) = _
    simp only [hrule, Fin.sum_univ_three, w0, w1, w2, hsm, hadd]
    congr 1; simp; ring
  have hdis : ∀ s : ℝ, dis P (divCell s) (pt 0) (pt 0) = s ^ 2 := by
    intro s
    change ∑ j, wt P q (pt 0) j * ‖(divCell s j).rule (pt 0) - mu P (divCell s) (pt 0) (pt 0)‖ ^ 2 = _
    simp only [hmu, hrule, Fin.sum_univ_three, w0, w1, w2, pt_sub, norm_pt, sq_abs]
    simp; ring
  have hsb : ∀ s : ℝ, sbar P (divCell s) (pt 0) = 0 := by
    intro s; simp [sbar, divCell]
  have hlow : ∀ n : ℕ, 1 ≤ n → 3 / 10 ≤ ‖safe P (divCell n) (pt 0) (pt 0)‖ := by
    intro n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hraw : raw P (divCell n) (pt 0) (pt 0) = pt ((n : ℝ) ^ 3 / (2 * (n : ℝ) ^ 2 + 1)) := by
      rw [raw, gate, hmu, hdis, hsb, hsm, norm_pt, sq_abs]
      congr 1; simp only [hP]; ring
    have hx : 1 / 3 ≤ (n : ℝ) ^ 3 / (2 * (n : ℝ) ^ 2 + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (sub_nonneg.2 hn'), sq_nonneg ((n : ℝ) - 1)]
    rw [safe, hraw, norm_cap P.rho_pos, norm_pt, abs_of_nonneg (by linarith)]
    generalize (n : ℝ) ^ 3 / (2 * (n : ℝ) ^ 2 + 1) = x at hx
    simp only [hP]
    rw [le_div_iff₀ (Real.sqrt_pos.2 (by positivity)), one_mul]
    have h1 : √(x ^ 2 + 1 ^ 2) ≤ 10 / 3 * x := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    linarith
  refine ⟨?_, hlow, fun h => ?_⟩
  · simp only [hdis]
    exact (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
  · have h1 := h.norm
    rw [norm_zero] at h1
    have h2 := ge_of_tendsto h1 (eventually_atTop.2 ⟨1, hlow⟩)
    norm_num at h2

end Part4

section Part5
open Matrix Finset Filter Topology


/-! ## 9. The assembled closed-form pipeline -/

section Pipeline
variable {n M : ℕ} {δ ν : Type*} [Fintype δ] [DecidableEq δ] [Fintype ν] [DecidableEq ν]

/-- Vector in Euclidean space from its coordinates. -/
abbrev vec {ι : Type*} (f : ι → ℝ) : EuclideanSpace ℝ ι := WithLp.toLp 2 f

/-- The dictionary fitted from the training data `(X, Y, H)`: addresses and centres are the bucket
centroids of `φ(x)`, means are the columns of the optimal table `T*`, slopes are the rank-one ridge
rules, and `σ_j²` is the empirical within-bucket variance around the local rule. -/
noncomputable def fitCells (Y : Matrix δ ν ℝ) (X : Matrix (Fin n) ν ℝ) (H : Matrix (Fin M) ν ℝ)
    (r : ℕ) (lam : ℝ) (j : Fin M) : Cell (LiftIdx n) δ (LiftIdx n) where
  addr := vec fun s => bucketMean (liftMat X) H s j
  mean := vec fun s => table Y X H (core Y X H r) s j
  slope := localSlope (Y - core Y X H r * X) (liftMat X) H lam j
  center := vec fun s => bucketMean (liftMat X) H s j
  var := frobSq (bucketDev (Y - core Y X H r * X) H j -
    localSlope (Y - core Y X H r * X) (liftMat X) H lam j * bucketDev (liftMat X) H j) / size H j

/-- `F̃(x) = L* x + Δ_safe(φ(x), φ(x))`. Everything is fixed by the training data. -/
noncomputable def hybrid (P : Par M) (Y : Matrix δ ν ℝ) (X : Matrix (Fin n) ν ℝ)
    (H : Matrix (Fin M) ν ℝ) (r : ℕ) (lam : ℝ) (x : Fin n → ℝ) : EuclideanSpace ℝ δ :=
  vec (core Y X H r *ᵥ x) + safe P (fitCells Y X H r lam) (vec (lift x)) (vec (lift x))

/-- The same pipeline with the gate forced to `α = 1` and the norm cap kept. -/
noncomputable def ungated (P : Par M) (Y : Matrix δ ν ℝ) (X : Matrix (Fin n) ν ℝ)
    (H : Matrix (Fin M) ν ℝ) (r : ℕ) (lam : ℝ) (x : Fin n → ℝ) : EuclideanSpace ℝ δ :=
  vec (core Y X H r *ᵥ x) + cap P.rho (mu P (fitCells Y X H r lam) (vec (lift x)) (vec (lift x)))

/-- The same pipeline with `α = 1` and no cap. -/
noncomputable def ungatedRaw (P : Par M) (Y : Matrix δ ν ℝ) (X : Matrix (Fin n) ν ℝ)
    (H : Matrix (Fin M) ν ℝ) (r : ℕ) (lam : ℝ) (x : Fin n → ℝ) : EuclideanSpace ℝ δ :=
  vec (core Y X H r *ᵥ x) + mu P (fitCells Y X H r lam) (vec (lift x)) (vec (lift x))

/-- Total squared error of a predictor on evaluation data. -/
noncomputable def evalErr {ι : Type*} [Fintype ι] (F : (Fin n → ℝ) → EuclideanSpace ℝ δ) (U : Matrix (Fin n) ι ℝ)
    (G : Matrix δ ι ℝ) : ℝ := ∑ i, ‖vec (fun s => G s i) - F (fun a => U a i)‖ ^ 2

lemma fitCells_var_nonneg {H : Matrix (Fin M) ν ℝ} (h : IsPartition H) (Y : Matrix δ ν ℝ)
    (X : Matrix (Fin n) ν ℝ) (r : ℕ) (lam : ℝ) (j : Fin M) : 0 ≤ (fitCells Y X H r lam j).var :=
  div_nonneg (frobSq_nonneg _) (h.size_pos j).le

lemma continuous_lift : Continuous (lift : (Fin n → ℝ) → LiftIdx n → ℝ) := by
  refine continuous_pi fun s => ?_
  rcases s with i | q
  · exact continuous_apply i
  · exact (continuous_apply _).mul (continuous_apply _)

/-- **Guarantees of the assembled map** for any training data whose bucket centroids are pairwise
distinct: rank bounds, sparsity, continuity in the raw input, and the trust region around the core. -/
theorem hybrid_guarantees (P : Par M) {H : Matrix (Fin M) ν ℝ} (h : IsPartition H)
    (Y : Matrix δ ν ℝ) (X : Matrix (Fin n) ν ℝ) (r : ℕ) (lam : ℝ)
    (hp : Function.Injective fun j => (fitCells Y X H r lam j).addr) :
    (core Y X H r).rank ≤ r ∧ (∀ j, (fitCells Y X H r lam j).slope.rank ≤ 1) ∧
    (∀ a, (univ.filter fun j => 0 < wt P (fun i => (fitCells Y X H r lam i).addr) a j).card ≤ P.K) ∧
    Continuous (hybrid P Y X H r lam) ∧
    ∀ x, ‖hybrid P Y X H r lam x - vec (core Y X H r *ᵥ x)‖ < P.rho := by
  refine ⟨rank_core_le Y X H r, fun j => rank_localSlope_le _ _ _ _ _, sparsity P hp, ?_, fun x => ?_⟩
  · have hl : Continuous fun x : Fin n → ℝ => (vec (lift x) : EuclideanSpace ℝ (LiftIdx n)) :=
      (PiLp.continuous_toLp 2 _).comp continuous_lift
    have h1 : Continuous fun x : Fin n → ℝ =>
        (vec (core Y X H r *ᵥ x) : EuclideanSpace ℝ δ) :=
      (PiLp.continuous_toLp 2 _).comp (Continuous.matrix_mulVec continuous_const continuous_id)
    exact h1.add (continuous_safe_comp P hp (fitCells_var_nonneg h Y X r lam) hl hl)
  · rw [hybrid, add_sub_cancel_left]; exact trust_region P _ _

end Pipeline

/-! ## 10. Quadratic blind-spot witness -/

/-- Symmetric ensemble `{-2,-1,0,1,2}`. -/
def bsX : Matrix (Fin 1) (Fin 5) ℝ := !![-2, -1, 0, 1, 2]
/-- `r(x) = x²` on it. -/
def bsR : Matrix (Fin 1) (Fin 5) ℝ := of fun _ i => bsX 0 i ^ 2
/-- The lifted ensemble `φ(x) = (x, x²)`. -/
def bsPhi : Matrix (Fin 2) (Fin 5) ℝ := of ![fun i => bsX 0 i, fun i => bsX 0 i ^ 2]

/-- The exact lifted rule `(0, 1)`. -/
def bsM : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]

/-- **Blind-spot witness**: zero cross-covariance, zero least-squares slope (also when an intercept
is allowed), nothing explained by any linear map; the degree-2 lift is exact in closed form. -/
theorem blind_spot :
    bsR * bsXᵀ = 0 ∧ lsq bsR bsX = 0 ∧
    (∀ s c : ℝ, ∑ i, (bsR 0 i - (0 * bsX 0 i + 2)) ^ 2 + 10 * s ^ 2 ≤
      ∑ i, (bsR 0 i - (s * bsX 0 i + c)) ^ 2) ∧
    (∀ L : Matrix (Fin 1) (Fin 1) ℝ, frobSq bsR ≤ frobSq (bsR - L * bsX)) ∧ frobSq bsR = 34 ∧
    frobSq (bsR - refit bsR bsPhi 1 * bsPhi) = 0 ∧ refit bsR bsPhi 1 = bsM := by
  have h := even_rule_invisible (X := bsX) (R := bsR) Fin.revPerm
    (by intro a i; fin_cases a; fin_cases i <;> simp [bsX, Fin.rev])
    (by intro a i; fin_cases a; fin_cases i <;> simp [bsR, bsX, Fin.rev])
  have hex : bsR - bsM * bsPhi = 0 := by
    ext i j; fin_cases i; simp [bsR, bsPhi, bsM]
  have hu : refit bsR bsPhi 1 = bsM := by
    refine refit_unique ((rank_le_card_height _).trans (by simp)) (by rw [hex, Matrix.zero_mul]) ?_
    intro D hD
    have h1 := congrFun (congrFun hD 0) 3
    have h2 := congrFun (congrFun hD 0) 1
    simp [bsPhi, bsX, Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
    ext i j; fin_cases i; fin_cases j <;> simp <;> linarith
  refine ⟨h.1, h.2, fun s c => ?_, fun L => ?_, ?_, ?_, hu⟩
  · simp [bsR, bsX, Fin.sum_univ_succ]; nlinarith [sq_nonneg (c - 2)]
  · have := frobSq_of_normal (Y := bsR) (Φ := bsX) (C := 0) (by simpa using h.1) L
    simp only [Matrix.zero_mul, sub_zero] at this
    rw [this]; exact le_add_of_nonneg_right (frobSq_nonneg _)
  · simp [frobSq, bsR, bsX, Fin.sum_univ_succ]; norm_num
  · rw [hu, hex]; simp [frobSq]

end Part5

section Part6
open Matrix Finset


/-! ## 11. Concrete witness: `n = d = 2`, `r = 1`, `N = 9` samples in `B = 4` buckets -/

/-- Any surjective assignment of samples to buckets gives a bucket indicator matrix. -/
lemma isPartition_of_surjective {β ν : Type*} [Fintype β] [DecidableEq β] [Fintype ν]
    [DecidableEq ν] {f : ν → β} (hf : Function.Surjective f) :
    IsPartition (of fun b i => if f i = b then (1 : ℝ) else 0) where
  zero_one b i := by by_cases h : f i = b <;> simp [h]
  one_bucket i := ⟨f i, by simp, fun b hb => by
    by_contra h
    have : f i ≠ b := fun h' => h h'.symm
    simp [this] at hb⟩
  nonempty b := by obtain ⟨i, hi⟩ := hf b; exact ⟨i, by simp [hi]⟩

lemma sum9 {F : Type*} [AddCommMonoid F] (f : Fin 9 → F) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight]; rfl

/-- Training inputs. -/
def wX : Matrix (Fin 2) (Fin 9) ℝ := !![3, -3, 0, 0, 0, 0, 1, 1, -1; 0, 0, 1, -1, 3, -3, 0, 0, 0]
/-- Training targets `(2x₁, x₁² + x₂²)`, plus a spike `+20` on one of the two samples at `(1,0)`. -/
def wY : Matrix (Fin 2) (Fin 9) ℝ :=
  !![6, -6, 0, 0, 0, 0, 2, 2, -2; 9, 9, 1, 1, 9, 9, 21, 1, 1]
/-- Bucket of each training sample. -/
def wb : Fin 9 → Fin 4 := ![0, 0, 1, 1, 1, 1, 2, 2, 3]
/-- Bucket indicator matrix. -/
def wH : Matrix (Fin 4) (Fin 9) ℝ := of fun b i => if wb i = b then 1 else 0
/-- The core that the closed form returns. -/
def wL : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 0]

lemma wH_part : IsPartition wH := isPartition_of_surjective (by decide)

lemma w_size : size wH = ![2, 4, 2, 1] := by
  ext b; fin_cases b <;> simp [size, sum9, wH, wb] <;> norm_num

lemma w_mean {α : Type*} (A : Matrix α (Fin 9) ℝ) (s : α) (j : Fin 4) :
    bucketMean A wH s j = ![(A s 0 + A s 1) / 2, (A s 2 + A s 3 + A s 4 + A s 5) / 4,
      (A s 6 + A s 7) / 2, A s 8] j := by
  rw [bucketMean_apply wH_part, w_size, sum9]
  fin_cases j <;> simp [wH, wb]

/-- Projected inputs `X P_H^⊥`. -/
def wXp : Matrix (Fin 2) (Fin 9) ℝ := !![3, -3, 0, 0, 0, 0, 0, 0, 0; 0, 0, 1, -1, 3, -3, 0, 0, 0]
/-- Projected targets `Y P_H^⊥`. -/
def wYp : Matrix (Fin 2) (Fin 9) ℝ :=
  !![6, -6, 0, 0, 0, 0, 0, 0, 0; 0, 0, -4, -4, 4, 4, 10, -10, 0]

lemma perp_apply {α : Type*} (A : Matrix α (Fin 9) ℝ) (s : α) (i : Fin 9) :
    (A * bucketPerp wH) s i = A s i - bucketMean A wH s (wb i) := by
  rw [mul_perp_apply, Matrix.sub_apply, Matrix.mul_apply]
  congr 1
  simp [wH]

lemma w_Xp : wX * bucketPerp wH = wXp := by
  ext s i
  rw [perp_apply, w_mean]
  fin_cases s <;> fin_cases i <;> simp [wb, wX, wXp]

lemma w_Yp : wY * bucketPerp wH = wYp := by
  ext s i
  rw [perp_apply, w_mean]
  fin_cases s <;> fin_cases i <;> simp [wb, wY, wYp] <;> norm_num

lemma wL_rank : wL.rank ≤ 1 := by
  have : wL = vecMulVec ![2, 0] ![1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [wL, vecMulVec_apply]
  rw [this]; exact rank_vecMulVec_le _ _

lemma w_normal : (wY * bucketPerp wH - wL * (wX * bucketPerp wH)) * (wX * bucketPerp wH)ᵀ = 0 := by
  rw [w_Xp, w_Yp]
  ext s t
  rw [Matrix.mul_apply, sum9]
  fin_cases s <;> fin_cases t <;>
    simp [wXp, wYp, wL] ; norm_num

lemma w_inj (D : Matrix (Fin 2) (Fin 2) ℝ) (hD : D * (wX * bucketPerp wH) = 0) : D = 0 := by
  rw [w_Xp] at hD
  ext i j
  have h0 := congrFun (congrFun hD i) 0
  have h2 := congrFun (congrFun hD i) 2
  simp [wXp, Matrix.mul_apply, Fin.sum_univ_two] at h0 h2
  fin_cases j <;> simp [h0, h2]

/-- The closed form returns exactly the trend `2 e₁ e₁ᵀ`: no leakage. -/
lemma w_core : core wY wX wH 1 = wL := refit_unique wL_rank w_normal w_inj

/-- Residual after the core. -/
def wR : Matrix (Fin 2) (Fin 9) ℝ := of ![0, ![9, 9, 1, 1, 9, 9, 21, 1, 1]]

lemma w_resid : wY - wL * wX = wR := by
  ext s i; fin_cases s <;> fin_cases i <;>
    simp [wY, wL, wX, wR] <;> norm_num

/-- A leaky core: it fits the raw data better by absorbing part of the spike. -/
def wL' : Matrix (Fin 2) (Fin 2) ℝ := vecMulVec ![2, 1] ![1, 0]

lemma wL'_rank : wL'.rank ≤ 1 := rank_vecMulVec_le _ _

lemma wL'_better : frobSq (wY - wL' * wX) < frobSq (wY - wL * wX) := by
  have h1 : wY - wL' * wX = of ![0, ![6, 12, 1, 1, 9, 9, 20, 0, 2]] := by
    ext s i
    rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases s <;> fin_cases i <;> simp [wY, wX, wL', vecMulVec_apply] <;> norm_num
  have h2 : frobSq (of ![0, ![6, 12, 1, 1, 9, 9, 20, 0, 2]] : Matrix (Fin 2) (Fin 9) ℝ) = 748 := by
    simp [frobSq, sum9]; norm_num
  have h3 : frobSq wR = 769 := by simp [frobSq, sum9, wR]; norm_num
  rw [h1, w_resid, h2, h3]; norm_num

seal jointErr frobSq in
/-- **Anti-leakage witness**: every sequential core is strictly beaten. -/
theorem w_decoupled_beats_seq (Ls : Matrix (Fin 2) (Fin 2) ℝ) (hs : IsSeqCore wY wX 1 Ls) :
    jointErr wY wX wH (core wY wX wH 1) (table wY wX wH (core wY wX wH 1)) <
      jointErr wY wX wH Ls (table wY wX wH Ls) := by
  exact decoupled_lt_of_unique wH_part w_core w_normal w_inj wL'_rank wL'_better hs

lemma w_decoupled_value :
    jointErr wY wX wH (core wY wX wH 1) (table wY wX wH (core wY wX wH 1)) = 264 := by
  rw [w_core, jointErr_table wH_part, w_Xp, w_Yp]
  simp [frobSq, sum9, wXp, wYp, wL, Fin.sum_univ_two]; norm_num

/-! ### The fitted dictionary, evaluated -/

/-- Lifted vector `(x₁, x₂; x₁², x₁x₂, x₂²)`. -/
def lf (a b c d e : ℝ) : LiftIdx 2 → ℝ := Sum.elim ![a, b] fun q => !![c, d; 0, e] q.1.1 q.1.2

lemma lift_two (x : Fin 2 → ℝ) : lift x = lf (x 0) (x 1) (x 0 ^ 2) (x 0 * x 1) (x 1 ^ 2) := by
  ext s
  rcases s with i | ⟨⟨i, j⟩, h⟩
  · fin_cases i <;> simp [lift, lf]
  · fin_cases i <;> fin_cases j <;> simp [lift, lf, pow_two] at h ⊢

lemma sum_lift (f : LiftIdx 2 → ℝ) : ∑ s, f s = f (Sum.inl 0) + f (Sum.inl 1) +
    (f (Sum.inr ⟨(0, 0), le_rfl⟩) + f (Sum.inr ⟨(0, 1), by decide⟩) +
      f (Sum.inr ⟨(1, 1), le_rfl⟩)) := by
  have hu : (univ : Finset {q : Fin 2 × Fin 2 // q.1 ≤ q.2}) =
      {⟨(0, 0), le_rfl⟩, ⟨(0, 1), by decide⟩, ⟨(1, 1), le_rfl⟩} := by decide
  rw [Fintype.sum_sum_type, Fin.sum_univ_two, hu, sum_insert (by decide), sum_insert (by decide),
    sum_singleton, add_assoc (f (Sum.inr _))]

lemma forall_lift {q : LiftIdx 2 → Prop} (h0 : q (Sum.inl 0)) (h1 : q (Sum.inl 1))
    (h2 : q (Sum.inr ⟨(0, 0), le_rfl⟩)) (h3 : q (Sum.inr ⟨(0, 1), by decide⟩))
    (h4 : q (Sum.inr ⟨(1, 1), le_rfl⟩)) : ∀ s, q s := by
  rintro (i | ⟨⟨i, j⟩, h⟩)
  · fin_cases i; exacts [h0, h1]
  · fin_cases i <;> fin_cases j
    exacts [h2, h3, absurd h (by decide), h4]

/-- Bucket centroids in the lifted space. -/
def wcent (j : Fin 4) : LiftIdx 2 → ℝ :=
  lf (![0, 0, 1, -1] j) 0 (![9, 0, 1, 1] j) 0 (![0, 5, 0, 0] j)
/-- Bucket means of the residual (second output). -/
def wt2 : Fin 4 → ℝ := ![9, 5, 11, 1]
/-- Stored collision variances. -/
noncomputable def wvar : Fin 4 → ℝ := ![0, 16 / 4225, 100, 0]
/-- The only nonzero local slope: output 2 against `x₂²`, in the second bucket. -/
noncomputable def wS (j : Fin 4) : Matrix (Fin 2) (LiftIdx 2) ℝ :=
  vecMulVec ![0, 1] (lf 0 0 0 0 (![0, 64 / 65, 0, 0] j))
lemma w_table (s : Fin 2) (j : Fin 4) : table wY wX wH wL s j = ![0, wt2 j] s := by
  change bucketMean (wY - wL * wX) wH s j = _
  rw [w_resid, w_mean]
  fin_cases s <;> fin_cases j <;> simp [wR, wt2] <;> norm_num

lemma w_centroid (s : LiftIdx 2) (j : Fin 4) : bucketMean (liftMat wX) wH s j = wcent j s := by
  rw [w_mean]
  revert s
  refine forall_lift ?_ ?_ ?_ ?_ ?_ <;> fin_cases j <;>
    simp [liftMat, lift, wX, wcent, lf] <;> norm_num

end Part6

section Part7
open Matrix Finset
open scoped RealInnerProductSpace


/-- Slope coefficient per bucket. -/
noncomputable def wk : Fin 4 → ℝ := ![0, 64 / 65, 0, 0]
/-- Within-bucket deviations of the residual (output 2). -/
def dR : Fin 4 → Fin 9 → ℝ :=
  ![0, ![0, 0, -4, -4, 4, 4, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 10, -10, 0], 0]
/-- Within-bucket deviations of `x₁`, `x₂`, `x₂²`. -/
def dx1 : Fin 4 → Fin 9 → ℝ := ![![3, -3, 0, 0, 0, 0, 0, 0, 0], 0, 0, 0]
@[inherit_doc dx1] def dx2 : Fin 4 → Fin 9 → ℝ := ![0, ![0, 0, 1, -1, 3, -3, 0, 0, 0], 0, 0]
@[inherit_doc dx1] def dq : Fin 4 → Fin 9 → ℝ := ![0, ![0, 0, -4, -4, 4, 4, 0, 0, 0], 0, 0]

lemma w_devR (j : Fin 4) : bucketDev wR wH j = vecMulVec ![0, 1] (dR j) := by
  ext s i
  rw [bucketDev, of_apply, w_mean, vecMulVec_apply]
  fin_cases s <;> fin_cases j <;> fin_cases i <;> simp [wR, wH, wb, dR] <;> norm_num

lemma w_devZ (j : Fin 4) (s : LiftIdx 2) (i : Fin 9) :
    bucketDev (liftMat wX) wH j s i = lf (dx1 j i) (dx2 j i) 0 0 (dq j i) s := by
  rw [bucketDev, of_apply, w_mean]
  revert s
  refine forall_lift ?_ ?_ ?_ ?_ ?_ <;> fin_cases j <;> fin_cases i <;>
    simp [liftMat, lift, wX, wH, wb, lf, dx1, dx2, dq] <;> norm_num

lemma w_WZ (j : Fin 4) : wS j * bucketDev (liftMat wX) wH j =
    vecMulVec ![0, 1] fun i => wk j * dq j i := by
  ext s i
  rw [Matrix.mul_apply, sum_lift]
  simp only [w_devZ, wS, vecMulVec_apply, lf, Sum.elim_inl, Sum.elim_inr]
  simp [wk]; ring

lemma w_slope (j : Fin 4) : localSlope wR (liftMat wX) wH 1 j = wS j := by
  refine localSlope_unique one_pos (rank_vecMulVec_le _ _) ?_
  rw [w_WZ, w_devR, one_smul]
  ext s t
  rw [Matrix.mul_apply, sum9]
  simp only [transpose_apply, w_devZ, Matrix.sub_apply, vecMulVec_apply, wS]
  fin_cases s
  · simp
  revert t
  refine forall_lift ?_ ?_ ?_ ?_ ?_ <;> fin_cases j <;>
    simp [lf, dx1, dx2, dq, dR, wk]; norm_num

lemma w_var (j : Fin 4) : frobSq (bucketDev wR wH j - wS j * bucketDev (liftMat wX) wH j) /
    size wH j = wvar j := by
  rw [w_WZ, w_devR, w_size]
  simp only [frobSq, Fin.sum_univ_two, sum9, Matrix.sub_apply, vecMulVec_apply]
  fin_cases j <;> simp [dR, dq, wk, wvar] <;> norm_num

/-- The fitted dictionary in closed form. -/
lemma w_cells (j : Fin 4) : fitCells wY wX wH 1 1 j =
    ⟨vec (wcent j), vec ![0, wt2 j], wS j, vec (wcent j), wvar j⟩ := by
  have hc : (fun s => bucketMean (liftMat wX) wH s j) = wcent j := funext fun s => w_centroid s j
  have ht : (fun s => table wY wX wH wL s j) = ![0, wt2 j] := funext fun s => w_table s j
  simp only [fitCells, w_core, w_resid, w_slope, w_var, hc, ht]

/-! ### Readout along the second output axis -/

/-- `(0, y)`. -/
abbrev ax (y : ℝ) : EuclideanSpace ℝ (Fin 2) := vec ![0, y]

lemma norm_ax (y : ℝ) : ‖ax y‖ = |y| := by
  rw [← abs_of_nonneg (norm_nonneg (ax y)), ← sq_eq_sq_iff_abs_eq_abs,
    EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_two]

lemma smul_ax (c y : ℝ) : c • ax y = ax (c * y) := by ext i; fin_cases i <;> simp
lemma sub_ax (x y : ℝ) : ax x - ax y = ax (x - y) := by ext i; fin_cases i <;> simp
lemma sum_ax (f : Fin 4 → ℝ) : ∑ j, ax (f j) = ax (∑ j, f j) := by
  ext i; fin_cases i <;> simp [Fin.sum_univ_four]

lemma cap_ax (y : ℝ) : ∃ c, 1 - y ^ 2 / 20000 ≤ c ∧ c ≤ 1 ∧ cap 100 (ax y) = ax (c * y) := by
  have hp := cap_den_pos (E := EuclideanSpace ℝ (Fin 2)) (show (0 : ℝ) < 100 by norm_num) (ax y)
  refine ⟨_, ?_, cap_factor_le (show (0 : ℝ) < 100 by norm_num) (ax y), by rw [cap, smul_ax]⟩
  rw [le_div_iff₀ hp]
  rw [norm_ax, sq_abs] at hp ⊢
  have h1 : √(y ^ 2 + 100 ^ 2) ≤ 100 + y ^ 2 / 200 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg (y ^ 2)]⟩
  rcases le_or_gt (1 - y ^ 2 / 20000) 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h hp.le).trans (by norm_num)
  · refine (mul_le_mul_of_nonneg_left h1 h.le).trans ?_
    nlinarith [sq_nonneg (y ^ 2)]

/-- Hyperparameters of the witness: `K = 2, R_max = 7/2, ε = η = 10⁻⁴, ρ = 100`. -/
noncomputable def wP : Par 4 :=
  ⟨2, by norm_num, by norm_num, 7 / 2, by norm_num, 1 / 10000, by norm_num, 1 / 10000, by norm_num,
    100, by norm_num⟩

/-- Prototype addresses. -/
noncomputable def wp (j : Fin 4) : EuclideanSpace ℝ (LiftIdx 2) := vec (wcent j)

lemma w_addr : (fun j => (fitCells wY wX wH 1 1 j).addr) = wp := by
  funext j; rw [w_cells]; rfl

lemma wp_injective : Function.Injective wp := by
  intro i j h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (LiftIdx 2) => v (Sum.inl 0)) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (LiftIdx 2) => v (Sum.inr ⟨(0, 0), le_rfl⟩)) h
  fin_cases i <;> fin_cases j <;> simp [wp, wcent, lf] at h1 h2 ⊢ <;> norm_num at h1

/-- Squared address distance from `φ(x)` to prototype `j`. -/
def sqd (x : Fin 2 → ℝ) (j : Fin 4) : ℝ :=
  (x 0 - ![0, 0, 1, -1] j) ^ 2 + x 1 ^ 2 + ((x 0 ^ 2 - ![9, 0, 1, 1] j) ^ 2 + (x 0 * x 1) ^ 2 +
    (x 1 ^ 2 - ![0, 5, 0, 0] j) ^ 2)

lemma norm_sqd (x : Fin 2 → ℝ) (j : Fin 4) : ‖vec (lift x) - wp j‖ ^ 2 = sqd x j := by
  rw [EuclideanSpace.real_norm_sq_eq, sum_lift, lift_two]
  simp [wp, wcent, lf, sqd]

lemma card4 (q : Fin 4 → Prop) [DecidablePred q] : (univ.filter q).card = (if q 0 then 1 else 0) +
    (if q 1 then 1 else 0) + (if q 2 then 1 else 0) + (if q 3 then 1 else 0) := by
  rw [card_filter, Fin.sum_univ_four]

/-- Bump values from a table `d` of distances (entries `7/2` stand for "out of range"). -/
lemma w_bump {x : Fin 2 → ℝ} {d : Fin 4 → ℝ} (hd : ∀ j, 0 ≤ d j)
    (hD : ∀ j, sqd x j = d j ^ 2 ∨ d j = 7 / 2 ∧ (7 / 2) ^ 2 ≤ sqd x j)
    (hc : (univ.filter fun j => d j < 7 / 2).card ≤ 2) (j : Fin 4) :
    bump wP wp (vec (lift x)) j = max 0 (1 - d j / (7 / 2)) ^ 2 := by
  have hn : ∀ j, ‖vec (lift x) - wp j‖ = d j ∨ d j = 7 / 2 ∧ 7 / 2 ≤ ‖vec (lift x) - wp j‖ := by
    intro j
    rcases hD j with h | ⟨h1, h2⟩
    · left
      exact (pow_left_inj₀ (norm_nonneg _) (hd j) two_ne_zero).1 ((norm_sqd x j).trans h)
    · right
      exact ⟨h1, (pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) two_ne_zero).1
        (h2.trans_eq (norm_sqd x j).symm)⟩
  have hr : rcut wP wp (vec (lift x)) = 7 / 2 := by
    refine rcut_eq wP ((card_le_card fun i hi => ?_).trans hc)
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    change ‖vec (lift x) - wp i‖ < 7 / 2 at hi
    rcases hn i with h | ⟨h1, h2⟩
    · rwa [← h]
    · exact absurd hi (not_lt.2 h2)
  rcases hn j with h | ⟨h1, h2⟩
  · rw [bump, hr, h]
  · rw [bump_eq_zero wP wp_injective (by rw [hr]; exact h2), h1]; norm_num

/-- Local prediction (output 2) of bucket `j` at `x`. -/
noncomputable def wv (x : Fin 2 → ℝ) (j : Fin 4) : ℝ :=
  wt2 j + wk j * (x 1 ^ 2 - ![0, 5, 0, 0] j)

lemma w_rule (x : Fin 2 → ℝ) (j : Fin 4) :
    (fitCells wY wX wH 1 1 j).rule (vec (lift x)) = ax (wv x j) := by
  rw [w_cells, lift_two]
  ext s
  have : ∀ s, (wS j *ᵥ (lf (x 0) (x 1) (x 0 ^ 2) (x 0 * x 1) (x 1 ^ 2) - wcent j)) s =
      ![0, wk j * (x 1 ^ 2 - ![0, 5, 0, 0] j)] s := by
    intro s
    rw [mulVec, dotProduct, sum_lift]
    simp only [wS, vecMulVec_apply, Pi.sub_apply, wcent, lf, Sum.elim_inl, Sum.elim_inr]
    fin_cases s <;> simp [wk]
  simp only [Cell.rule, PiLp.add_apply, WithLp.ofLp_sub, this]
  fin_cases s <;> simp [wv]

/-- Everything the readout computes at `x`, given the bump values `b`. -/
lemma w_read {x : Fin 2 → ℝ} {b : Fin 4 → ℝ} {m D V y : ℝ}
    (hb : ∀ j, bump wP wp (vec (lift x)) j = b j)
    (hm : ∑ j, b j / (1 / 10000 + ∑ l, b l) * wv x j = m)
    (hD : ∑ j, b j / (1 / 10000 + ∑ l, b l) * (wv x j - m) ^ 2 = D)
    (hV : ∑ j, b j / (1 / 10000 + ∑ l, b l) * wvar j = V)
    (hy : m ^ 2 / (m ^ 2 + D + V + 1 / 10000) * m = y) :
    mu wP (fitCells wY wX wH 1 1) (vec (lift x)) (vec (lift x)) = ax m ∧
    raw wP (fitCells wY wX wH 1 1) (vec (lift x)) (vec (lift x)) = ax y := by
  have hw : ∀ j, wt wP (fun i => (fitCells wY wX wH 1 1 i).addr) (vec (lift x)) j =
      b j / (1 / 10000 + ∑ l, b l) := by
    intro j; rw [w_addr, wt]; simp only [hb]; rfl
  have h1 : mu wP (fitCells wY wX wH 1 1) (vec (lift x)) (vec (lift x)) = ax m := by
    simp only [mu, hw, w_rule, smul_ax]
    rw [sum_ax fun j => b j / (1 / 10000 + ∑ l, b l) * wv x j, hm]
  have h2 : dis wP (fitCells wY wX wH 1 1) (vec (lift x)) (vec (lift x)) = D := by
    simp only [dis, hw, w_rule, h1, sub_ax, norm_ax, sq_abs, hD]
  have h3 : sbar wP (fitCells wY wX wH 1 1) (vec (lift x)) = V := by
    simp only [sbar, hw, ← hV]
    exact sum_congr rfl fun j _ => by rw [w_cells]
  refine ⟨h1, ?_⟩
  rw [raw, gate, h1, h2, h3, norm_ax, sq_abs, smul_ax, ← hy]; rfl

lemma w_pred {x : Fin 2 → ℝ} {m y : ℝ}
    (h : mu wP (fitCells wY wX wH 1 1) (vec (lift x)) (vec (lift x)) = ax m ∧
      raw wP (fitCells wY wX wH 1 1) (vec (lift x)) (vec (lift x)) = ax y) :
    (∃ c, 1 - y ^ 2 / 20000 ≤ c ∧ c ≤ 1 ∧ hybrid wP wY wX wH 1 1 x = vec ![2 * x 0, c * y]) ∧
    (∃ c, 1 - m ^ 2 / 20000 ≤ c ∧ c ≤ 1 ∧ ungated wP wY wX wH 1 1 x = vec ![2 * x 0, c * m]) ∧
    ungatedRaw wP wY wX wH 1 1 x = vec ![2 * x 0, m] := by
  have hL : ∀ t : ℝ, vec (wL *ᵥ x) + ax t = vec ![2 * x 0, t] := by
    intro t; ext s; fin_cases s <;> simp [wL, vecHead]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨c, h1, h2, h3⟩ := cap_ax y
    refine ⟨c, h1, h2, ?_⟩
    rw [hybrid, w_core, safe, h.2]; change _ + cap 100 (ax y) = _; rw [h3, hL]
  · obtain ⟨c, h1, h2, h3⟩ := cap_ax m
    refine ⟨c, h1, h2, ?_⟩
    rw [ungated, w_core, h.1]; change _ + cap 100 (ax m) = _; rw [h3, hL]
  · rw [ungatedRaw, w_core, h.1, hL]

end Part7

section Part8
open Matrix Finset
open scoped RealInnerProductSpace


/-! ### Predictions at the held-out inputs -/

/-- Query `(1,0)`: the colliding bucket, blended with its neighbour. -/
lemma q1 : (∃ p, 9 / 2 ≤ p ∧ p ≤ 113 / 25 ∧ hybrid wP wY wX wH 1 1 ![1, 0] = vec ![2, p]) ∧
    (∃ p, 47 / 5 ≤ p ∧ ungated wP wY wX wH 1 1 ![1, 0] = vec ![2, p]) ∧
    ∃ p, 47 / 5 ≤ p ∧ ungatedRaw wP wY wX wH 1 1 ![1, 0] = vec ![2, p] := by
  have hb : ∀ j, bump wP wp (vec (lift ![1, 0])) j = (![0, 0, 1, 9 / 49] : Fin 4 → ℝ) j := by
    intro j
    rw [w_bump (d := ![7 / 2, 7 / 2, 0, 2]) ?_ ?_ ?_]
    · fin_cases j <;> norm_num
    · intro j; fin_cases j <;> norm_num
    · intro j; fin_cases j
      · right; exact ⟨rfl, by norm_num [sqd]⟩
      · right; exact ⟨rfl, by norm_num [sqd]⟩
      · left; norm_num [sqd]
      · left; norm_num [sqd]
    · rw [card4]; norm_num
  have h := w_pred (w_read (m := 5480000 / 580049) (D := 2558232322571380000 / 195161454977857649)
    (V := 49000000 / 580049) (y := 1645665920000000000000000 / 364637406059658777857649) hb
    (by simp only [Fin.sum_univ_four, wv, wt2, wk]; norm_num)
    (by simp only [Fin.sum_univ_four, wv, wt2, wk]; norm_num)
    (by simp only [Fin.sum_univ_four, wvar]; norm_num) (by norm_num))
  have e0 : 2 * (![1, 0] : Fin 2 → ℝ) 0 = 2 := by norm_num
  rw [e0] at h
  obtain ⟨⟨c, h1, h2, h3⟩, ⟨c', h1', h2', h3'⟩, h4⟩ := h
  norm_num at h1 h1'
  exact ⟨⟨_, by linarith, by linarith, h3⟩, ⟨_, by linarith, h3'⟩, ⟨_, by norm_num, h4⟩⟩

/-- Query `(-1,0)`: a clean bucket next to the spike. -/
lemma q2 : (∃ p, 23 / 50 ≤ p ∧ p ≤ 12 / 25 ∧ hybrid wP wY wX wH 1 1 ![-1, 0] = vec ![-2, p]) ∧
    (∃ p, 5 / 2 ≤ p ∧ ungated wP wY wX wH 1 1 ![-1, 0] = vec ![-2, p]) ∧
    ∃ p, 5 / 2 ≤ p ∧ ungatedRaw wP wY wX wH 1 1 ![-1, 0] = vec ![-2, p] := by
  have hb : ∀ j, bump wP wp (vec (lift ![-1, 0])) j = (![0, 0, 9 / 49, 1] : Fin 4 → ℝ) j := by
    intro j
    rw [w_bump (d := ![7 / 2, 7 / 2, 2, 0]) ?_ ?_ ?_]
    · fin_cases j <;> norm_num
    · intro j; fin_cases j <;> norm_num
    · intro j; fin_cases j
      · right; exact ⟨rfl, by norm_num [sqd]⟩
      · right; exact ⟨rfl, by norm_num [sqd]⟩
      · left; norm_num [sqd]
      · left; norm_num [sqd]
    · rw [card4]; norm_num
  have h := w_pred (w_read (m := 40000 / 15677) (D := 1868686784020000 / 142557673468121)
    (V := 9000000 / 580049) (y := 23680000000000000000 / 50086944007873468121) hb
    (by simp only [Fin.sum_univ_four, wv, wt2, wk]; norm_num)
    (by simp only [Fin.sum_univ_four, wv, wt2, wk]; norm_num)
    (by simp only [Fin.sum_univ_four, wvar]; norm_num) (by norm_num))
  have e0 : 2 * (![-1, 0] : Fin 2 → ℝ) 0 = -2 := by norm_num
  rw [e0] at h
  obtain ⟨⟨c, h1, h2, h3⟩, ⟨c', h1', h2', h3'⟩, h4⟩ := h
  norm_num at h1 h1'
  exact ⟨⟨_, by linarith, by linarith, h3⟩, ⟨_, by linarith, h3'⟩, ⟨_, by norm_num, h4⟩⟩

/-- Query `(3,0)`. -/
lemma q3 : (∃ p, 89 / 10 ≤ p ∧ p ≤ 9 ∧ hybrid wP wY wX wH 1 1 ![3, 0] = vec ![6, p]) ∧
    (∃ p, 89 / 10 ≤ p ∧ ungated wP wY wX wH 1 1 ![3, 0] = vec ![6, p]) ∧
    ∃ p, 89 / 10 ≤ p ∧ ungatedRaw wP wY wX wH 1 1 ![3, 0] = vec ![6, p] := by
  have hb : ∀ j, bump wP wp (vec (lift ![3, 0])) j = (![1 / 49, 0, 0, 0] : Fin 4 → ℝ) j := by
    intro j
    rw [w_bump (d := ![3, 7 / 2, 7 / 2, 7 / 2]) ?_ ?_ ?_]
    · fin_cases j <;> norm_num
    · intro j; fin_cases j <;> norm_num
    · intro j; fin_cases j
      · left; norm_num [sqd]
      · right; exact ⟨rfl, by norm_num [sqd]⟩
      · right; exact ⟨rfl, by norm_num [sqd]⟩
      · right; exact ⟨rfl, by norm_num [sqd]⟩
    · rw [card4]; norm_num
  have h := w_pred (w_read (m := 90000 / 10049) (D := 1944810000 / 1014772147649)
    (V := 0) (y := 7290000000000000000 / 813989462872147649) hb
    (by simp only [Fin.sum_univ_four, wv, wt2, wk]; norm_num)
    (by simp only [Fin.sum_univ_four, wv, wt2, wk]; norm_num)
    (by simp only [Fin.sum_univ_four, wvar]; norm_num) (by norm_num))
  have e0 : 2 * (![3, 0] : Fin 2 → ℝ) 0 = 6 := by norm_num
  rw [e0] at h
  obtain ⟨⟨c, h1, h2, h3⟩, ⟨c', h1', h2', h3'⟩, h4⟩ := h
  norm_num at h1 h1'
  exact ⟨⟨_, by linarith, by linarith, h3⟩, ⟨_, by linarith, h3'⟩, ⟨_, by norm_num, h4⟩⟩

/-- Query `(-3,0)`. -/
lemma q4 : (∃ p, 89 / 10 ≤ p ∧ p ≤ 9 ∧ hybrid wP wY wX wH 1 1 ![-3, 0] = vec ![-6, p]) ∧
    (∃ p, 89 / 10 ≤ p ∧ ungated wP wY wX wH 1 1 ![-3, 0] = vec ![-6, p]) ∧
    ∃ p, 89 / 10 ≤ p ∧ ungatedRaw wP wY wX wH 1 1 ![-3, 0] = vec ![-6, p] := by
  have hb : ∀ j, bump wP wp (vec (lift ![-3, 0])) j = (![1 / 49, 0, 0, 0] : Fin 4 → ℝ) j := by
    intro j
    rw [w_bump (d := ![3, 7 / 2, 7 / 2, 7 / 2]) ?_ ?_ ?_]
    · fin_cases j <;> norm_num
    · intro j; fin_cases j <;> norm_num
    · intro j; fin_cases j
      · left; norm_num [sqd]
      · right; exact ⟨rfl, by norm_num [sqd]⟩
      · right; exact ⟨rfl, by norm_num [sqd]⟩
      · right; exact ⟨rfl, by norm_num [sqd]⟩
    · rw [card4]; norm_num
  have h := w_pred (w_read (m := 90000 / 10049) (D := 1944810000 / 1014772147649)
    (V := 0) (y := 7290000000000000000 / 813989462872147649) hb
    (by simp only [Fin.sum_univ_four, wv, wt2, wk]; norm_num)
    (by simp only [Fin.sum_univ_four, wv, wt2, wk]; norm_num)
    (by simp only [Fin.sum_univ_four, wvar]; norm_num) (by norm_num))
  have e0 : 2 * (![-3, 0] : Fin 2 → ℝ) 0 = -6 := by norm_num
  rw [e0] at h
  obtain ⟨⟨c, h1, h2, h3⟩, ⟨c', h1', h2', h3'⟩, h4⟩ := h
  norm_num at h1 h1'
  exact ⟨⟨_, by linarith, by linarith, h3⟩, ⟨_, by linarith, h3'⟩, ⟨_, by norm_num, h4⟩⟩

/-- An input not in the training set, served by the affine rule of bucket 1. -/
lemma q5 : (∃ p, 139 / 50 ≤ p ∧ p ≤ 141 / 50 ∧ hybrid wP wY wX wH 1 1 ![0, 5 / 3] = vec ![0, p]) ∧
    (∃ p, 139 / 50 ≤ p ∧ ungated wP wY wX wH 1 1 ![0, 5 / 3] = vec ![0, p]) ∧
    ∃ p, 139 / 50 ≤ p ∧ ungatedRaw wP wY wX wH 1 1 ![0, 5 / 3] = vec ![0, p] := by
  have hb : ∀ j, bump wP wp (vec (lift ![0, 5 / 3])) j = (![0, 169 / 3969, 0, 0] : Fin 4 → ℝ) j := by
    intro j
    rw [w_bump (d := ![7 / 2, 25 / 9, 7 / 2, 7 / 2]) ?_ ?_ ?_]
    · fin_cases j <;> norm_num
    · intro j; fin_cases j <;> norm_num
    · intro j; fin_cases j
      · right; exact ⟨rfl, by norm_num [sqd]⟩
      · left; norm_num [sqd]
      · right; exact ⟨rfl, by norm_num [sqd]⟩
      · right; exact ⟨rfl, by norm_num [sqd]⟩
    · rw [card4]; norm_num
  have h := w_pred (w_read (m := 42770000 / 15245721) (D := 210508179210000 / 4860896512735772209)
    (V := 6400 / 1693969) (y := 782380019330000000000000000 / 279024801697867693693940361) hb
    (by simp only [Fin.sum_univ_four, wv, wt2, wk]; norm_num)
    (by simp only [Fin.sum_univ_four, wv, wt2, wk]; norm_num)
    (by simp only [Fin.sum_univ_four, wvar]; norm_num) (by norm_num))
  have e0 : 2 * (![0, 5 / 3] : Fin 2 → ℝ) 0 = 0 := by norm_num
  rw [e0] at h
  obtain ⟨⟨c, h1, h2, h3⟩, ⟨c', h1', h2', h3'⟩, h4⟩ := h
  norm_num at h1 h1'
  exact ⟨⟨_, by linarith, by linarith, h3⟩, ⟨_, by linarith, h3'⟩, ⟨_, by norm_num, h4⟩⟩

/-- An input not in the training set, served by the affine rule of bucket 1. -/
lemma q6 : (∃ p, 139 / 50 ≤ p ∧ p ≤ 141 / 50 ∧ hybrid wP wY wX wH 1 1 ![0, -5 / 3] = vec ![0, p]) ∧
    (∃ p, 139 / 50 ≤ p ∧ ungated wP wY wX wH 1 1 ![0, -5 / 3] = vec ![0, p]) ∧
    ∃ p, 139 / 50 ≤ p ∧ ungatedRaw wP wY wX wH 1 1 ![0, -5 / 3] = vec ![0, p] := by
  have hb : ∀ j, bump wP wp (vec (lift ![0, -5 / 3])) j = (![0, 169 / 3969, 0, 0] : Fin 4 → ℝ) j := by
    intro j
    rw [w_bump (d := ![7 / 2, 25 / 9, 7 / 2, 7 / 2]) ?_ ?_ ?_]
    · fin_cases j <;> norm_num
    · intro j; fin_cases j <;> norm_num
    · intro j; fin_cases j
      · right; exact ⟨rfl, by norm_num [sqd]⟩
      · left; norm_num [sqd]
      · right; exact ⟨rfl, by norm_num [sqd]⟩
      · right; exact ⟨rfl, by norm_num [sqd]⟩
    · rw [card4]; norm_num
  have h := w_pred (w_read (m := 42770000 / 15245721) (D := 210508179210000 / 4860896512735772209)
    (V := 6400 / 1693969) (y := 782380019330000000000000000 / 279024801697867693693940361) hb
    (by simp only [Fin.sum_univ_four, wv, wt2, wk]; norm_num)
    (by simp only [Fin.sum_univ_four, wv, wt2, wk]; norm_num)
    (by simp only [Fin.sum_univ_four, wvar]; norm_num) (by norm_num))
  have e0 : 2 * (![0, -5 / 3] : Fin 2 → ℝ) 0 = 0 := by norm_num
  rw [e0] at h
  obtain ⟨⟨c, h1, h2, h3⟩, ⟨c', h1', h2', h3'⟩, h4⟩ := h
  norm_num at h1 h1'
  exact ⟨⟨_, by linarith, by linarith, h3⟩, ⟨_, by linarith, h3'⟩, ⟨_, by norm_num, h4⟩⟩

end Part8

section Part9
open Matrix Finset Filter Topology
open scoped RealInnerProductSpace


/-! ### Held-out comparison -/

/-- Held-out inputs: four fresh draws at the colliding address `(1,0)`, its clean neighbour, the
even bucket, and two inputs `(0, ±5/3)` absent from the training set. -/
noncomputable def wU : Matrix (Fin 2) (Fin 9) ℝ :=
  !![1, 1, 1, 1, -1, 3, -3, 0, 0; 0, 0, 0, 0, 0, 0, 0, 5 / 3, -5 / 3]
/-- Held-out targets of the same rule `(2x₁, x₁² + x₂²)`; the spike `+20` now hits one draw in
four (one in two during training). -/
noncomputable def wG : Matrix (Fin 2) (Fin 9) ℝ :=
  !![2, 2, 2, 2, -2, 6, -6, 0, 0; 21, 1, 1, 1, 1, 9, 9, 25 / 9, 25 / 9]

lemma wU_col : (fun a => wU a 0) = ![1, 0] ∧ (fun a => wU a 1) = ![1, 0] ∧
    (fun a => wU a 2) = ![1, 0] ∧ (fun a => wU a 3) = ![1, 0] ∧ (fun a => wU a 4) = ![-1, 0] ∧
    (fun a => wU a 5) = ![3, 0] ∧ (fun a => wU a 6) = ![-3, 0] ∧ (fun a => wU a 7) = ![0, 5 / 3] ∧
    (fun a => wU a 8) = ![0, -5 / 3] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext a <;> fin_cases a <;> simp [wU]

lemma sq_dist2 (f g : Fin 2 → ℝ) : ‖vec f - vec g‖ ^ 2 = (f 0 - g 0) ^ 2 + (f 1 - g 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl

/-- Held-out error of a predictor that is right on output 1, from its values on output 2. -/
lemma eval_of {T : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)} {p1 p2 p3 p4 p5 p6 : ℝ}
    (h1 : T ![1, 0] = vec ![2, p1]) (h2 : T ![-1, 0] = vec ![-2, p2])
    (h3 : T ![3, 0] = vec ![6, p3]) (h4 : T ![-3, 0] = vec ![-6, p4])
    (h5 : T ![0, 5 / 3] = vec ![0, p5]) (h6 : T ![0, -5 / 3] = vec ![0, p6]) :
    evalErr T wU wG = (21 - p1) ^ 2 + 3 * (1 - p1) ^ 2 + (1 - p2) ^ 2 + (9 - p3) ^ 2 +
      (9 - p4) ^ 2 + (25 / 9 - p5) ^ 2 + (25 / 9 - p6) ^ 2 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := wU_col
  rw [evalErr, sum9, c0, c1, c2, c3, c4, c5, c6, c7, c8, h1, h2, h3, h4, h5, h6]
  simp only [sq_dist2]
  simp [wG]; ring

lemma w_hybrid_err : evalErr (hybrid wP wY wX wH 1 1) wU wG < 310 := by
  obtain ⟨p1, a1, b1, h1⟩ := q1.1
  obtain ⟨p2, a2, b2, h2⟩ := q2.1
  obtain ⟨p3, a3, b3, h3⟩ := q3.1
  obtain ⟨p4, a4, b4, h4⟩ := q4.1
  obtain ⟨p5, a5, b5, h5⟩ := q5.1
  obtain ⟨p6, a6, b6, h6⟩ := q6.1
  rw [eval_of h1 h2 h3 h4 h5 h6]
  nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b1),
    mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 b2), mul_nonneg (sub_nonneg.2 a3) (sub_nonneg.2 b3),
    mul_nonneg (sub_nonneg.2 a4) (sub_nonneg.2 b4), mul_nonneg (sub_nonneg.2 a5) (sub_nonneg.2 b5),
    mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 b6)]

lemma w_ungated_err : 345 < evalErr (ungated wP wY wX wH 1 1) wU wG := by
  obtain ⟨p1, a1, h1⟩ := q1.2.1
  obtain ⟨p2, a2, h2⟩ := q2.2.1
  obtain ⟨p3, a3, h3⟩ := q3.2.1
  obtain ⟨p4, a4, h4⟩ := q4.2.1
  obtain ⟨p5, a5, h5⟩ := q5.2.1
  obtain ⟨p6, a6, h6⟩ := q6.2.1
  rw [eval_of h1 h2 h3 h4 h5 h6]
  nlinarith [sq_nonneg (1 - p2), sq_nonneg (9 - p3), sq_nonneg (9 - p4), sq_nonneg (25 / 9 - p5),
    sq_nonneg (25 / 9 - p6), sq_nonneg (p1 - 47 / 5)]

lemma w_ungatedRaw_err : 345 < evalErr (ungatedRaw wP wY wX wH 1 1) wU wG := by
  obtain ⟨p1, a1, h1⟩ := q1.2.2
  obtain ⟨p2, a2, h2⟩ := q2.2.2
  obtain ⟨p3, a3, h3⟩ := q3.2.2
  obtain ⟨p4, a4, h4⟩ := q4.2.2
  obtain ⟨p5, a5, h5⟩ := q5.2.2
  obtain ⟨p6, a6, h6⟩ := q6.2.2
  rw [eval_of h1 h2 h3 h4 h5 h6]
  nlinarith [sq_nonneg (1 - p2), sq_nonneg (9 - p3), sq_nonneg (9 - p4), sq_nonneg (25 / 9 - p5),
    sq_nonneg (25 / 9 - p6), sq_nonneg (p1 - 47 / 5)]

/-- On the colliding bucket alone the gate wins as well. -/
lemma w_bucket_err :
    ‖vec ![2, 21] - hybrid wP wY wX wH 1 1 ![1, 0]‖ ^ 2 +
        3 * ‖vec ![2, 1] - hybrid wP wY wX wH 1 1 ![1, 0]‖ ^ 2 < 310 ∧
    345 < ‖vec ![2, 21] - ungated wP wY wX wH 1 1 ![1, 0]‖ ^ 2 +
        3 * ‖vec ![2, 1] - ungated wP wY wX wH 1 1 ![1, 0]‖ ^ 2 := by
  obtain ⟨p1, a1, b1, h1⟩ := q1.1
  obtain ⟨p2, a2, h2⟩ := q1.2.1
  rw [h1, h2]
  simp only [sq_dist2]
  constructor
  · simp; nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b1)]
  · simp; nlinarith [sq_nonneg (p2 - 47 / 5)]

/-- **Baseline B, best case**: *every* affine map of the degree-2 features, even one fitted on the
held-out set itself, has error above `316`. -/
lemma w_lifted_err (B : Matrix (Fin 2) (LiftIdx 2) ℝ) (b : Fin 2 → ℝ) :
    316 < evalErr (fun x => vec (b + B *ᵥ lift x)) wU wG := by
  have hf : ∀ x0 x1 : ℝ, (b + B *ᵥ lift ![x0, x1]) 1 = b 1 + (B 1 (Sum.inl 0) * x0 +
      B 1 (Sum.inl 1) * x1 + (B 1 (Sum.inr ⟨(0, 0), le_rfl⟩) * x0 ^ 2 +
      B 1 (Sum.inr ⟨(0, 1), by decide⟩) * (x0 * x1) +
      B 1 (Sum.inr ⟨(1, 1), le_rfl⟩) * x1 ^ 2)) := by
    intro x0 x1
    rw [Pi.add_apply, mulVec, dotProduct, sum_lift, lift_two]
    simp [lf]
  have ht : ∀ (g : Fin 2 → ℝ) (x0 x1 : ℝ), (g 1 - (b + B *ᵥ lift ![x0, x1]) 1) ^ 2 ≤
      ‖vec g - vec (b + B *ᵥ lift ![x0, x1])‖ ^ 2 := by
    intro g x0 x1; rw [sq_dist2]; exact le_add_of_nonneg_left (sq_nonneg _)
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ := wU_col
  rw [evalErr, sum9, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  have t0 := ht (fun s => wG s 0) 1 0
  have t1 := ht (fun s => wG s 1) 1 0
  have t2 := ht (fun s => wG s 2) 1 0
  have t3 := ht (fun s => wG s 3) 1 0
  have t4 := ht (fun s => wG s 4) (-1) 0
  have t5 := ht (fun s => wG s 5) 3 0
  have t6 := ht (fun s => wG s 6) (-3) 0
  have t7 := (sq_nonneg _).trans (ht (fun s => wG s 7) 0 (5 / 3))
  have t8 := (sq_nonneg _).trans (ht (fun s => wG s 8) 0 (-5 / 3))
  rw [hf] at t0 t1 t2 t3 t4 t5 t6
  have g0 : wG 1 0 = 21 := by simp [wG]
  have g1 : wG 1 1 = 1 := by simp [wG]
  have g2 : wG 1 2 = 1 := by simp [wG]
  have g3 : wG 1 3 = 1 := by simp [wG]
  have g4 : wG 1 4 = 1 := by simp [wG]
  have g5 : wG 1 5 = 9 := by simp [wG]
  have g6 : wG 1 6 = 9 := by simp [wG]
  simp only [g0, g1, g2, g3, g4, g5, g6] at t0 t1 t2 t3 t4 t5 t6
  refine lt_of_lt_of_le ?_ (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add t0 t1) t2) t3) t4) t5) t6) t7) t8)
  generalize B 1 (Sum.inl 0) = u
  generalize B 1 (Sum.inr ⟨(0, 0), le_rfl⟩) = v
  generalize b 1 = w
  nlinarith [sq_nonneg (6 - (w + u + v) - 45 / 53), sq_nonneg (1 - (w - u + v) + 180 / 53),
    sq_nonneg (9 - (w + 3 * u + 9 * v) + 60 / 53), sq_nonneg (9 - (w - 3 * u + 9 * v) - 60 / 53)]

/-- **Pure low-rank core, best case**: every linear map, of any rank. -/
lemma w_linear_err (L : Matrix (Fin 2) (Fin 2) ℝ) : 316 < evalErr (fun x => vec (L *ᵥ x)) wU wG := by
  have h := w_lifted_err (fromCols L 0) 0
  have e : ∀ x : Fin 2 → ℝ, (0 : Fin 2 → ℝ) + fromCols L 0 *ᵥ lift x = L *ᵥ x := by
    intro x; rw [zero_add, lift, fromCols_mulVec]; simp [Function.comp_def]
  simpa only [e] using h

/-- The colliding bucket in the notation of section 7: stored mean `11`, stored variance `100`,
held-out residuals `21, 1, 1, 1`. The gate `‖t‖²/(‖t‖²+σ²)` strictly beats `α = 0` and `α = 1`. -/
lemma w_gate_bucket :
    let r : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i => ax (![21, 1, 1, 1] i)
    heldOut (ax 11) r (‖ax 11‖ ^ 2 / (‖ax 11‖ ^ 2 + 100)) < heldOut (ax 11) r 0 ∧
    heldOut (ax 11) r (‖ax 11‖ ^ 2 / (‖ax 11‖ ^ 2 + 100)) < heldOut (ax 11) r 1 := by
  intro r
  have hn : ‖ax 11‖ ^ 2 = 121 := by rw [norm_ax]; norm_num
  have h0 : ax 11 ≠ 0 := fun h => by rw [h] at hn; norm_num at hn
  have hs : ∑ i, r i = ax 24 := by
    rw [show (∑ i, r i) = ∑ i, ax (![21, 1, 1, 1] i) from rfl, sum_ax]
    congr 2; simp [Fin.sum_univ_four]; norm_num
  have hb : bestGate (ax 11) r = 6 / 11 := by
    have hi : ⟪ax 11, ax 24⟫ = 264 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two]; norm_num
    rw [bestGate, hs, hi, hn]; norm_num
  rw [plugin_beats_both_iff h0 r (by norm_num), hb, hn]; norm_num

end Part9

section Main
open Matrix Finset Filter Topology
open scoped RealInnerProductSpace

/-! ## 12. Main theorem -/

seal jointErr frobSq in
/-- **Main theorem.** General statements for Parts A and B, then the three concrete witnesses. -/
theorem smooth_table_main :
    -- Part A: decoupled split, for every partition with fewer buckets than samples
    (∀ (n d B N r : ℕ) (Y : Matrix (Fin d) (Fin N) ℝ) (X : Matrix (Fin n) (Fin N) ℝ)
      (H : Matrix (Fin B) (Fin N) ℝ), IsPartition H → B < N →
      (core Y X H r).rank ≤ r ∧
      (∃ i j, i ≠ j ∧ ∃ b, H b i = 1 ∧ H b j = 1) ∧
      (∀ (L : Matrix (Fin d) (Fin n) ℝ) (T : Matrix (Fin d) (Fin B) ℝ), L.rank ≤ r →
        jointErr Y X H (core Y X H r) (table Y X H (core Y X H r)) ≤ jointErr Y X H L T) ∧
      ∀ Ls : Matrix (Fin d) (Fin n) ℝ, IsSeqCore Y X r Ls →
        jointErr Y X H (core Y X H r) (table Y X H (core Y X H r)) ≤
          jointErr Y X H Ls (table Y X H Ls) ∧
        (jointErr Y X H (core Y X H r) (table Y X H (core Y X H r)) <
            jointErr Y X H Ls (table Y X H Ls) ↔
          ¬ ∃ Q : Matrix (Fin d) (Fin d) ℝ, IsProj Q ∧ trace Q ≤ r ∧
            trace (Q * capGram (Y * bucketPerp H) (X * bucketPerp H)) =
              topSum (capGram (Y * bucketPerp H) (X * bucketPerp H)) r ∧
            Ls * (X * bucketPerp H) =
              Q * (lsq (Y * bucketPerp H) (X * bucketPerp H) * (X * bucketPerp H))) ∧
        (table Y X H Ls * H * (Ls * X)ᵀ ≠ 0 ∨ Lsᵀ * (table Y X H Ls * H) * Xᵀ ≠ 0 →
          jointErr Y X H (core Y X H r) (table Y X H (core Y X H r)) <
            jointErr Y X H Ls (table Y X H Ls))) ∧
    -- Part B.1–B.3: sparse, globally continuous, trust-region-bounded readout
    (∀ (k d p M : ℕ) (P : Par M) (c : Fin M → Cell (Fin k) (Fin d) (Fin p)),
      (Function.Injective fun j => (c j).addr) → (∀ j, 0 ≤ (c j).var) →
      (∀ a, (univ.filter fun j => 0 < wt P (fun i => (c i).addr) a j).card ≤ P.K) ∧
      (∀ j, Continuous fun a => wt P (fun i => (c i).addr) a j) ∧
      (Continuous fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin p) => mu P c q.1 q.2) ∧
      (Continuous fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin p) =>
        gate P c q.1 q.2) ∧
      (Continuous fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin p) =>
        safe P c q.1 q.2) ∧
      (∀ a z, ‖safe P c a z‖ < P.rho) ∧
      ∀ a z, (∀ j, P.R ≤ ‖a - (c j).addr‖) → safe P c a z = 0) ∧
    -- Part B.4: optimal gate, exact strictness condition
    (∀ (d n S : ℕ) (p : Fin S → ℝ) (u : Fin S → EuclideanSpace ℝ (Fin d)), IsDist p → 0 < n →
      (0 ≤ wiener n p u ∧ wiener n p u ≤ 1) ∧
      (∀ α : ℝ, risk p u (fun s : Fin n → Fin S => wiener n p u • sampleMean u s) ≤
        risk p u (fun s : Fin n → Fin S => α • sampleMean u s)) ∧
      ((risk p u (fun s : Fin n → Fin S => wiener n p u • sampleMean u s) <
          risk p u (fun s : Fin n → Fin S => (0 : ℝ) • sampleMean u s) ∧
        risk p u (fun s : Fin n → Fin S => wiener n p u • sampleMean u s) <
          risk p u (fun s : Fin n → Fin S => (1 : ℝ) • sampleMean u s)) ↔
        popMean p u ≠ 0 ∧ 0 < popVar p u)) ∧
    -- Part B.4: no universal strict win
    (∀ (d n : ℕ) (e : EuclideanSpace ℝ (Fin d)), e ≠ 0 → 0 < n →
      ∀ g : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d),
        (∃ (p : Bool → ℝ) (u : Bool → EuclideanSpace ℝ (Fin d)), IsDist p ∧ 0 < popVar p u ∧
          risk p u (fun _ : Fin n → Bool => (0 : EuclideanSpace ℝ (Fin d))) ≤
            risk p u fun s : Fin n → Bool => g (u ∘ s)) ∧
        ∃ (p : Bool → ℝ) (u : Bool → EuclideanSpace ℝ (Fin d)), IsDist p ∧
          risk p u (fun s : Fin n → Bool => sampleMean u s) ≤
            risk p u fun s : Fin n → Bool => g (u ∘ s)) ∧
    -- Witness 1: quadratic blind spot
    (bsR * bsXᵀ = 0 ∧ lsq bsR bsX = 0 ∧
      (∀ L : Matrix (Fin 1) (Fin 1) ℝ, frobSq bsR ≤ frobSq (bsR - L * bsX)) ∧ frobSq bsR = 34 ∧
      frobSq (bsR - refit bsR bsPhi 1 * bsPhi) = 0) ∧
    -- Witness 2: anti-leakage, and the gated table against every baseline on held-out data
    (IsPartition wH ∧ (core wY wX wH 1).rank ≤ 1 ∧
      (∀ j, (fitCells wY wX wH 1 1 j).slope.rank ≤ 1) ∧ (fitCells wY wX wH 1 1 1).slope ≠ 0 ∧
      (∀ Ls : Matrix (Fin 2) (Fin 2) ℝ, IsSeqCore wY wX 1 Ls →
        jointErr wY wX wH (core wY wX wH 1) (table wY wX wH (core wY wX wH 1)) <
          jointErr wY wX wH Ls (table wY wX wH Ls)) ∧
      Continuous (hybrid wP wY wX wH 1 1) ∧
      (∀ x, ‖hybrid wP wY wX wH 1 1 x - vec (core wY wX wH 1 *ᵥ x)‖ < 100) ∧
      (∀ L : Matrix (Fin 2) (Fin 2) ℝ,
        evalErr (hybrid wP wY wX wH 1 1) wU wG < evalErr (fun x => vec (L *ᵥ x)) wU wG) ∧
      (∀ (B : Matrix (Fin 2) (LiftIdx 2) ℝ) (b : Fin 2 → ℝ),
        evalErr (hybrid wP wY wX wH 1 1) wU wG <
          evalErr (fun x => vec (b + B *ᵥ lift x)) wU wG) ∧
      evalErr (hybrid wP wY wX wH 1 1) wU wG < evalErr (ungated wP wY wX wH 1 1) wU wG ∧
      evalErr (hybrid wP wY wX wH 1 1) wU wG < evalErr (ungatedRaw wP wY wX wH 1 1) wU wG ∧
      ‖vec ![2, 21] - hybrid wP wY wX wH 1 1 ![1, 0]‖ ^ 2 +
          3 * ‖vec ![2, 1] - hybrid wP wY wX wH 1 1 ![1, 0]‖ ^ 2 <
        ‖vec ![2, 21] - ungated wP wY wX wH 1 1 ![1, 0]‖ ^ 2 +
          3 * ‖vec ![2, 1] - ungated wP wY wX wH 1 1 ![1, 0]‖ ^ 2) ∧
    -- Witness 3: neighbour swap, `d_2 = d_3` at the origin of the plane
    ∀ (β : ℝ) (P : Par 3),
      (kth (swapD (pt 0)) (K := 1) (by norm_num) = kth (swapD (pt 0)) (K := 2) (by norm_num)) ∧
      Tendsto (fun t => softTopK β 2 (swapD (pt t)) 2) (𝓝[<] 0) (𝓝 0) ∧
      Tendsto (fun t => softTopK β 2 (swapD (pt t)) 2) (𝓝[>] 0)
        (𝓝 (Real.exp (-β) / (1 + Real.exp (-β)))) ∧
      0 < Real.exp (-β) / (1 + Real.exp (-β)) ∧
      ¬ ContinuousAt (fun a => softTopK β 2 (swapD a) 2) (pt 0) ∧
      (∀ j, ContinuousAt (fun a => wt P swapP a j) (pt 0)) ∧
      (P.K = 2 → wt P swapP (pt 0) 1 = 0 ∧ wt P swapP (pt 0) 2 = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, anti_jump⟩
  · intro n d B N r Y X H h hBN
    exact ⟨rank_core_le Y X H r, h.collision (by simpa using hBN), (decoupled_optimal h Y X r).1,
      fun Ls hs => ⟨decoupled_le_seq h hs, decoupled_lt_iff h hs, decoupled_lt_of_leakage h hs⟩⟩
  · intro k d p M P c hp hv
    obtain ⟨h1, h2, h3, h4⟩ := global_continuity P hp hv
    exact ⟨sparsity P hp, h1, h2, h3, h4, trust_region P,
      fun a z h => safe_eq_zero_of_far P hp hv h z⟩
  · intro d n S p u h hn
    exact ⟨wiener_mem h u, wiener_optimal h u hn⟩
  · intro d n e he hn g
    exact no_universal_win he hn g
  · exact ⟨blind_spot.1, blind_spot.2.1, blind_spot.2.2.2.1, blind_spot.2.2.2.2.1,
      blind_spot.2.2.2.2.2.1⟩
  · have hp : Function.Injective fun j => (fitCells wY wX wH 1 1 j).addr := by
      rw [w_addr]; exact wp_injective
    obtain ⟨g1, g2, -, g4, g5⟩ := hybrid_guarantees wP wH_part wY wX 1 1 hp
    refine ⟨wH_part, g1, g2, fun h => ?_, w_decoupled_beats_seq, g4, g5,
      fun L => w_hybrid_err.trans (lt_trans (by norm_num) (w_linear_err L)),
      fun B b => w_hybrid_err.trans (lt_trans (by norm_num) (w_lifted_err B b)),
      w_hybrid_err.trans (lt_trans (by norm_num) w_ungated_err),
      w_hybrid_err.trans (lt_trans (by norm_num) w_ungatedRaw_err),
      w_bucket_err.1.trans (lt_trans (by norm_num) w_bucket_err.2)⟩
    rw [w_cells] at h
    have h1 := congrFun (congrFun h 1) (Sum.inr ⟨(1, 1), le_rfl⟩)
    simp [wS, vecMulVec_apply, lf] at h1

end Main

end SmoothTable

#print axioms SmoothTable.smooth_table_main
#print axioms SmoothTable.decoupled_lt_iff_full
#print axioms SmoothTable.localSlope_optimal
#print axioms SmoothTable.localSlope_shrinks
#print axioms SmoothTable.even_rule_invisible
#print axioms SmoothTable.safe_far_rate
#print axioms SmoothTable.safe_tendsto_zero
#print axioms SmoothTable.divergence_needs_bounded_mean
#print axioms SmoothTable.weights_not_C1
#print axioms SmoothTable.gate_beats_both_iff
#print axioms SmoothTable.exists_gate_iff
#print axioms SmoothTable.insample_ungated_optimal
#print axioms SmoothTable.sign_no_free_lunch
#print axioms SmoothTable.risk_gate
#print axioms SmoothTable.raw_variance_gate
#print axioms SmoothTable.w_gate_bucket
