import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

/-!
# Joint closed-form low-rank compression of `H(x) = W (g(Ux) ⊙ Vx)`

`g(t) = t / √(1+t²)`.  Everything is built from two primitives, both read off from one symmetric
eigendecomposition: `topPinv K r` (inverse of `K` on its `r` leading eigenvectors) and `topSum K r`
(sum of its `r` largest eigenvalues).

* sequential baseline : row-space truncation with metric `UᵀU` (resp. `VᵀV`), then optimal refit;
* joint construction  : row-space truncation with metric `Uᵀ((WᵀW) ⊙ (VΣVᵀ))U`
  (resp. `Vᵀ((WᵀW) ⊙ (UΣUᵀ))V`), i.e. the mode Grams of the third-order tensor
  `T(x,y) = W(Ux ⊙ Vy)`, then optimal refit.

Part I (`joint_lowrank_main`): the joint construction, its small-activation bound, exact criterion.
Part II (`joint_lowrank_strong`): a solver that never loses to the baseline, a bound without Taylor
remainder valid at every activation scale, and guarantees against the global optimum.
-/

set_option autoImplicit false

open Matrix Finset
open scoped Kronecker

namespace JointLowRank

/-! ## 1. The concrete nonlinearity -/

/-- The concrete nonlinearity. -/
noncomputable def g (t : ℝ) : ℝ := t / √(1 + t ^ 2)

/-- Its first derivative (see `hasDerivAt_g`). -/
noncomputable def g' (t : ℝ) : ℝ := 1 / ((1 + t ^ 2) * √(1 + t ^ 2))

/-- Its second derivative (see `hasDerivAt_g'`). -/
noncomputable def g'' (t : ℝ) : ℝ := -(3 * t) / ((1 + t ^ 2) ^ 2 * √(1 + t ^ 2))

lemma one_add_sq_pos (t : ℝ) : 0 < 1 + t ^ 2 := by positivity

lemma sqrt_pos' (t : ℝ) : 0 < √(1 + t ^ 2) := Real.sqrt_pos.2 (one_add_sq_pos t)

lemma sq_sqrt' (t : ℝ) : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (one_add_sq_pos t).le

lemma one_le_sqrt' (t : ℝ) : 1 ≤ √(1 + t ^ 2) := by
  rw [Real.one_le_sqrt]; nlinarith [sq_nonneg t]

@[simp] lemma g_zero : g 0 = 0 := by simp [g]

lemma hasDerivAt_sqrt' (t : ℝ) : HasDerivAt (fun s : ℝ => √(1 + s ^ 2)) (t / √(1 + t ^ 2)) t := by
  have h : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add 1
  have := h.sqrt (one_add_sq_pos t).ne'
  convert this using 1
  have := (sqrt_pos' t).ne'
  field_simp

lemma hasDerivAt_g (t : ℝ) : HasDerivAt g (g' t) t := by
  have := (hasDerivAt_id t).div (hasDerivAt_sqrt' t) (sqrt_pos' t).ne'
  refine this.congr_deriv ?_
  have h1 := (sqrt_pos' t).ne'
  have h2 := sq_sqrt' t
  have h3 := (one_add_sq_pos t).ne'
  simp only [g', id]
  rw [h2]
  field_simp
  rw [h2]; ring

lemma hasDerivAt_g' (t : ℝ) : HasDerivAt g' (g'' t) t := by
  have h : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add 1
  have hm := h.mul (hasDerivAt_sqrt' t)
  have h1 := (sqrt_pos' t).ne'
  have h3 := (one_add_sq_pos t).ne'
  have := (hasDerivAt_const t (1 : ℝ)).div hm (mul_ne_zero h3 h1)
  refine this.congr_deriv ?_
  have h2 := sq_sqrt' t
  simp only [g'', Pi.mul_apply]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  rw [h2]; ring

lemma g'_zero_ne : g' 0 ≠ 0 := by simp [g']

lemma g'_zero : g' 0 = 1 := by simp [g']

lemma contDiff_g : ContDiff ℝ 2 g := by
  unfold g
  exact contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt
    fun x => (one_add_sq_pos x).ne') fun x => (sqrt_pos' x).ne'

lemma abs_g'_le (t : ℝ) : |g' t| ≤ 1 := by
  have h1 := one_le_sqrt' t
  have h : 1 ≤ (1 + t ^ 2) * √(1 + t ^ 2) := by nlinarith [sq_nonneg t]
  rw [g', abs_of_nonneg (by positivity)]
  exact (div_le_one (by positivity)).2 h

lemma abs_g''_le (t : ℝ) : |g'' t| ≤ 3 / 2 := by
  have h1 := one_le_sqrt' t
  have h0 : 0 < (1 + t ^ 2) ^ 2 * √(1 + t ^ 2) := by positivity
  rw [g'', abs_div, abs_of_pos h0, div_le_iff₀ h0, abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
  have h2 : 2 * |t| ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (|t| - 1), sq_abs t]
  have h3 : 1 + t ^ 2 ≤ (1 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  have h4 : (1 + t ^ 2) ^ 2 ≤ (1 + t ^ 2) ^ 2 * √(1 + t ^ 2) :=
    le_mul_of_one_le_right (by positivity) h1
  linarith

/-- Taylor remainder of `g` at `0` (recall `g'(0) = 1`). -/
noncomputable def rho (t : ℝ) : ℝ := t - g t

lemma abs_rho_le (t : ℝ) : |rho t| ≤ |t| ^ 3 / 2 := by
  have hs := sqrt_pos' t
  have h1 := one_le_sqrt' t
  have h2 := sq_sqrt' t
  have e : rho t = t * ((√(1 + t ^ 2) - 1) / √(1 + t ^ 2)) := by
    unfold rho g; field_simp
  have h3 : (√(1 + t ^ 2) - 1) / √(1 + t ^ 2) ≤ t ^ 2 / 2 := by
    rw [div_le_iff₀ hs]
    nlinarith [sq_nonneg (√(1 + t ^ 2) - 1), mul_nonneg (sq_nonneg t) (sub_nonneg.2 h1)]
  have h4 : 0 ≤ (√(1 + t ^ 2) - 1) / √(1 + t ^ 2) := div_nonneg (by linarith) hs.le
  rw [e, abs_mul, abs_of_nonneg h4]
  calc |t| * _ ≤ |t| * (t ^ 2 / 2) := mul_le_mul_of_nonneg_left h3 (abs_nonneg t)
    _ = |t| ^ 3 / 2 := by rw [← sq_abs t]; ring

/-! ## 2. Frobenius norm and orthogonal projections -/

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

/-- Error of a simultaneous three-mode projection is at most the sum of the one-mode errors. -/
lemma frobSq_three_mode {Q : Matrix ι ι ℝ} {A B : Matrix κ κ ℝ} (hQ : IsProj Q) (hA : IsProj A)
    (_hB : IsProj B) (hAB : A * B = B * A) (T : Matrix ι κ ℝ) :
    frobSq (T - Q * (T * A * B)) ≤
      frobSq (T - T * A) + frobSq (T - T * B) + frobSq (T - Q * T) := by
  have h1 := hQ.frobSq_left (T - Q * (T * A * B))
  have e1 : Q * (T - Q * (T * A * B)) = Q * (T - T * A * B) := by
    rw [Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc Q Q, hQ.idem]
  have e2 : T - Q * (T * A * B) - Q * (T - Q * (T * A * B)) = T - Q * T := by
    rw [e1, Matrix.mul_sub]; abel
  have h2 := hA.frobSq_right (T - T * A * B)
  have e3 : (T - T * A * B) * A = (T - T * B) * A := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc T A B, hAB, ← Matrix.mul_assoc,
      Matrix.mul_assoc (T * B) A A, hA.idem]
  have e4 : T - T * A * B - (T - T * A * B) * A = T - T * A := by
    rw [e3, Matrix.sub_mul, Matrix.mul_assoc T A B, hAB, ← Matrix.mul_assoc]; abel
  rw [e2, e1] at h1
  rw [e4, e3] at h2
  linarith [hQ.frobSq_mul_le' (T - T * A * B), hA.frobSq_mul_le (T - T * B)]

end Frob

/-! ## 3. Spectral truncation (one symmetric eigendecomposition) -/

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

/-! ## 4. The operator, the ensemble error, and the closed-form building blocks -/

variable {m n N : ℕ}

/-- `H(x) = W (g(Ux) ⊙ (Vx))`. -/
noncomputable def H (U V : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  W *ᵥ (fun k => g ((U *ᵥ x) k) * (V *ᵥ x) k)

/-- Ensemble reconstruction error `E(Ũ,Ṽ,W̃) = ∑ᵢ ‖H(xᵢ) - H̃(xᵢ)‖₂²`; `xᵢ` is column `i` of `X`. -/
noncomputable def E (U V : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ)
    (U₁ V₁ : Matrix (Fin m) (Fin n) ℝ) (W₁ : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ∑ i, ‖(WithLp.toLp 2 (H U V W (fun a => X a i) - H U₁ V₁ W₁ (fun a => X a i)) :
    EuclideanSpace ℝ (Fin n))‖ ^ 2

/-- Hidden features on the ensemble, `g(UX) ⊙ (VX)`. -/
noncomputable def feat (U V : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin N) ℝ) :
    Matrix (Fin m) (Fin N) ℝ := (U * X).map g ⊙ (V * X)

lemma E_eq (U V : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (U₁ V₁ : Matrix (Fin m) (Fin n) ℝ)
    (W₁ : Matrix (Fin n) (Fin m) ℝ) :
    E U V W X U₁ V₁ W₁ = frobSq (W * feat U V X - W₁ * feat U₁ V₁ X) := by
  unfold E frobSq
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun a _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  rfl

/-- Row-space truncation of `A` on the data `X` in the metric `M`:
`A X (XᵀMX)⁺ᵣ Xᵀ M`.  One eigendecomposition; no invertibility of `X Xᵀ` is needed. -/
noncomputable def rowTrunc (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin N) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  A * X * topPinv (Xᵀ * M * X) r * (Xᵀ * M)

lemma rowTrunc_mul (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin N) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) :
    rowTrunc A X M r * X = A * X * topProj (Xᵀ * M * X) r := by
  simp only [rowTrunc, topProj, Matrix.mul_assoc]

lemma rank_rowTrunc_le (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin N) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (hK : (Xᵀ * M * X).PosSemidef) :
    (rowTrunc A X M r).rank ≤ r :=
  (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (rank_topPinv_le hK r))

/-- `Y Φᵀ (ΦΦᵀ)⁺`: the unconstrained least-squares solution. -/
noncomputable def lsq (Y : Matrix (Fin n) (Fin N) ℝ) (Φ : Matrix (Fin m) (Fin N) ℝ) :
    Matrix (Fin n) (Fin m) ℝ := Y * Φᵀ * topPinv (Φ * Φᵀ) m

/-- `Y Π_Φ Yᵀ`, where `Π_Φ` is the orthogonal projection onto the row space of `Φ`. -/
noncomputable def capGram (Y : Matrix (Fin n) (Fin N) ℝ) (Φ : Matrix (Fin m) (Fin N) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := lsq Y Φ * Φ * Yᵀ

/-- Closed-form rank-`≤ r` least-squares refit. -/
noncomputable def refit (Y : Matrix (Fin n) (Fin N) ℝ) (Φ : Matrix (Fin m) (Fin N) ℝ) (r : ℕ) :
    Matrix (Fin n) (Fin m) ℝ := topProj (capGram Y Φ) r * lsq Y Φ

/-- Energy of the target captured by rank-`r` readouts of the features `Φ`. -/
noncomputable def captured (Y : Matrix (Fin n) (Fin N) ℝ) (Φ : Matrix (Fin m) (Fin N) ℝ)
    (r : ℕ) : ℝ := topSum (capGram Y Φ) r

lemma refit_core (Y : Matrix (Fin n) (Fin N) ℝ) (Φ : Matrix (Fin m) (Fin N) ℝ) :
    ∃ P : Matrix (Fin N) (Fin N) ℝ, IsProj P ∧ Φ * P = Φ ∧ lsq Y Φ * Φ = Y * P ∧
      capGram Y Φ = (Y * P) * (Y * P)ᵀ := by
  obtain ⟨h1, h2, h3, h4, -⟩ := pinv_facts Φ (r := m) (by simp)
  set Z := topPinv (Φ * Φᵀ) m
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

lemma capGram_posSemidef (Y : Matrix (Fin n) (Fin N) ℝ) (Φ : Matrix (Fin m) (Fin N) ℝ) :
    (capGram Y Φ).PosSemidef := by
  obtain ⟨P, -, -, -, h⟩ := refit_core Y Φ
  rw [h]; exact posSemidef_mul_transpose _

lemma rank_refit_le (Y : Matrix (Fin n) (Fin N) ℝ) (Φ : Matrix (Fin m) (Fin N) ℝ) (r : ℕ) :
    (refit Y Φ r).rank ≤ r :=
  (rank_mul_le_left _ _).trans ((rank_mul_le_left _ _).trans
    (rank_topPinv_le (capGram_posSemidef Y Φ) r))

/-- Exact residual of the refit. -/
lemma refit_error (Y : Matrix (Fin n) (Fin N) ℝ) (Φ : Matrix (Fin m) (Fin N) ℝ) (r : ℕ) :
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
lemma refit_optimal (Y : Matrix (Fin n) (Fin N) ℝ) (Φ : Matrix (Fin m) (Fin N) ℝ) {r : ℕ}
    (C : Matrix (Fin n) (Fin m) ℝ) (hC : C.rank ≤ r) :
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

/-! ## 5. The sequential baseline -/

/-- `(Us, Vs, Ws)` is an output of the sequential method: `Us`, `Vs` are Σ-weighted best rank-`≤ r`
approximations, chosen independently, and `Ws` is an exact rank-`≤ r` minimiser of the ensemble
error given `Us, Vs`.  A predicate, so ties are covered: results below hold for *every* baseline. -/
structure IsSeqBaseline (U V : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ)
    (Us Vs : Matrix (Fin m) (Fin n) ℝ) (Ws : Matrix (Fin n) (Fin m) ℝ) : Prop where
  rankU : Us.rank ≤ r
  rankV : Vs.rank ≤ r
  rankW : Ws.rank ≤ r
  bestU : ∀ A : Matrix (Fin m) (Fin n) ℝ, A.rank ≤ r →
    frobSq ((U - Us) * X) ≤ frobSq ((U - A) * X)
  bestV : ∀ A : Matrix (Fin m) (Fin n) ℝ, A.rank ≤ r →
    frobSq ((V - Vs) * X) ≤ frobSq ((V - A) * X)
  bestW : ∀ C : Matrix (Fin n) (Fin m) ℝ, C.rank ≤ r →
    E U V W X Us Vs Ws ≤ E U V W X Us Vs C

/-- Closed-form Σ-weighted rank-`≤ r` truncation used by the baseline. -/
noncomputable def seqTrunc (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) :=
  rowTrunc A X (Aᵀ * A) r

noncomputable def seqW (U V : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) : Matrix (Fin n) (Fin m) ℝ :=
  refit (W * feat U V X) (feat (seqTrunc U X r) (seqTrunc V X r) X) r

lemma seqGram (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin N) ℝ) :
    Xᵀ * (Aᵀ * A) * X = (A * X)ᵀ * (A * X) := by
  simp only [transpose_mul, Matrix.mul_assoc]

lemma rank_seqTrunc_le (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) :
    (seqTrunc A X r).rank ≤ r :=
  rank_rowTrunc_le _ _ _ _ (by rw [seqGram]; exact posSemidef_transpose_mul _)

lemma seqTrunc_best (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ)
    (B : Matrix (Fin m) (Fin n) ℝ) (hB : B.rank ≤ r) :
    frobSq ((A - seqTrunc A X r) * X) ≤ frobSq ((A - B) * X) := by
  have hK := posSemidef_transpose_mul (A * X)
  rw [Matrix.sub_mul, Matrix.sub_mul, seqTrunc, rowTrunc_mul, seqGram,
    (isProj_topProj hK r).frobSq_sub_right, trace_topProj_mul hK, ← frobSq_eq_trace']
  exact eckartYoung' _ _ ((rank_mul_le_left _ _).trans hB)

/-- The closed-form baseline satisfies its variational specification. -/
theorem seq_isSeqBaseline (U V : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) :
    IsSeqBaseline U V W X r (seqTrunc U X r) (seqTrunc V X r) (seqW U V W X r) where
  rankU := rank_seqTrunc_le _ _ _
  rankV := rank_seqTrunc_le _ _ _
  rankW := rank_refit_le _ _ _
  bestU := seqTrunc_best _ _ _
  bestV := seqTrunc_best _ _ _
  bestW C hC := by
    rw [E_eq, E_eq, seqW, refit_error]
    exact refit_optimal _ _ C hC

/-- Exact error of *every* sequential baseline. -/
lemma IsSeqBaseline.error {U V : Matrix (Fin m) (Fin n) ℝ} {W : Matrix (Fin n) (Fin m) ℝ}
    {X : Matrix (Fin n) (Fin N) ℝ} {r : ℕ} {Us Vs : Matrix (Fin m) (Fin n) ℝ}
    {Ws : Matrix (Fin n) (Fin m) ℝ} (h : IsSeqBaseline U V W X r Us Vs Ws) :
    E U V W X Us Vs Ws = frobSq (W * feat U V X) - captured (W * feat U V X) (feat Us Vs X) r := by
  refine le_antisymm ?_ ?_
  · refine (h.bestW _ (rank_refit_le (W * feat U V X) (feat Us Vs X) r)).trans ?_
    rw [E_eq, refit_error]
  · rw [E_eq]; exact refit_optimal _ _ Ws h.rankW

/-! ## 6. The joint construction -/

/-- Data Gram matrix `Σ = X Xᵀ`. -/
def Sig (X : Matrix (Fin n) (Fin N) ℝ) : Matrix (Fin n) (Fin n) ℝ := X * Xᵀ

/-- Metric for one input factor `A`, weighted by the readout `W` and the partner factor `B`:
`Aᵀ ((WᵀW) ⊙ (B Σ Bᵀ)) A`. -/
def modeGram (A B : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Aᵀ * ((Wᵀ * W) ⊙ (B * Sig X * Bᵀ)) * A

/-- Output-mode Gram `W ((UΣUᵀ) ⊙ (VΣVᵀ)) Wᵀ`. -/
def outGram (U V : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  W * ((U * Sig X * Uᵀ) ⊙ (V * Sig X * Vᵀ)) * Wᵀ

noncomputable def jointU (U V : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  rowTrunc U X (modeGram U V W X) r

noncomputable def jointV (U V : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  rowTrunc V X (modeGram V U W X) r

noncomputable def jointW (U V : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) : Matrix (Fin n) (Fin m) ℝ :=
  refit (W * feat U V X) (feat (jointU U V W X r) (jointV U V W X r) X) r

/-- Leading-order (tensor) truncation error: discarded eigenvalues of the three mode Grams. -/
noncomputable def tau (U V : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) : ℝ :=
  tail (Xᵀ * modeGram U V W X * X) r + tail (Xᵀ * modeGram V U W X * X) r +
    tail (outGram U V W X) r

/-! ### The third-order tensor and its unfoldings -/

/-- Face-splitting product: `face A B k (i,j) = A k i * B k j`. -/
def face (A B : Matrix (Fin m) (Fin N) ℝ) : Matrix (Fin m) (Fin N × Fin N) ℝ :=
  of fun k p => A k p.1 * B k p.2

lemma face_mul (A B : Matrix (Fin m) (Fin N) ℝ) (P Q : Matrix (Fin N) (Fin N) ℝ) :
    face A B * (P ⊗ₖ Q) = face (A * P) (B * Q) := by
  ext k ⟨i, j⟩
  simp only [face, Matrix.mul_apply, of_apply, kroneckerMap_apply, Fintype.sum_prod_type]
  rw [sum_mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

/-- Unfolding along the first data index. -/
def unfL (T : Matrix (Fin n) (Fin N × Fin N) ℝ) : Matrix (Fin n × Fin N) (Fin N) ℝ :=
  of fun p i => T p.1 (i, p.2)

/-- Unfolding along the second data index. -/
def unfR (T : Matrix (Fin n) (Fin N × Fin N) ℝ) : Matrix (Fin n × Fin N) (Fin N) ℝ :=
  of fun p j => T p.1 (p.2, j)

lemma frobSq_unfL (T : Matrix (Fin n) (Fin N × Fin N) ℝ) : frobSq (unfL T) = frobSq T := by
  simp only [frobSq, unfL, of_apply, Fintype.sum_prod_type]
  exact sum_congr rfl fun a _ => sum_comm

lemma frobSq_unfR (T : Matrix (Fin n) (Fin N × Fin N) ℝ) : frobSq (unfR T) = frobSq T := by
  simp only [frobSq, unfR, of_apply, Fintype.sum_prod_type]

lemma unfL_mul (T : Matrix (Fin n) (Fin N × Fin N) ℝ) (P : Matrix (Fin N) (Fin N) ℝ) :
    unfL (T * (P ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ))) = unfL T * P := by
  ext ⟨a, j⟩ i
  simp [unfL, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]

lemma unfR_mul (T : Matrix (Fin n) (Fin N × Fin N) ℝ) (P : Matrix (Fin N) (Fin N) ℝ) :
    unfR (T * ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ P)) = unfR T * P := by
  ext ⟨a, i⟩ j
  simp [unfR, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]

/-- `(A X) (A X)ᵀ = A Σ Aᵀ`, entrywise. -/
lemma sig_entry (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin N) ℝ) (k l : Fin m) :
    (A * Sig X * Aᵀ) k l = ∑ j, (A * X) k j * (A * X) l j := by
  have : A * Sig X * Aᵀ = (A * X) * (A * X)ᵀ := by
    simp only [Sig, transpose_mul, Matrix.mul_assoc]
  rw [this, Matrix.mul_apply]; rfl

lemma sum4_comm {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ c, ∑ a, ∑ b, f a b c d := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d =
      ∑ p : α × β, ∑ q : γ × δ, f p.1 p.2 q.1 q.2 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, sum_comm]
  simp only [Fintype.sum_prod_type]
  rw [sum_comm]

lemma unfL_gram (U V : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) :
    (unfL (W * face (U * X) (V * X)))ᵀ * unfL (W * face (U * X) (V * X)) =
      Xᵀ * modeGram U V W X * X := by
  have e : Xᵀ * modeGram U V W X * X =
      (U * X)ᵀ * ((Wᵀ * W) ⊙ (V * Sig X * Vᵀ)) * (U * X) := by
    simp only [modeGram, transpose_mul, Matrix.mul_assoc]
  rw [e]
  ext i i'
  have hR : ((U * X)ᵀ * ((Wᵀ * W) ⊙ (V * Sig X * Vᵀ)) * (U * X)) i i' =
      ∑ l, ∑ k, ∑ a, ∑ j, (W a k * ((U * X) k i * (V * X) k j)) *
        (W a l * ((U * X) l i' * (V * X) l j)) := by
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_apply, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [hadamard_apply, sig_entry, Matrix.mul_apply, sum_mul_sum, mul_sum, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    simp only [transpose_apply]; ring
  rw [hR, ← sum4_comm (fun a j k l => (W a k * ((U * X) k i * (V * X) k j)) *
        (W a l * ((U * X) l i' * (V * X) l j))), Matrix.mul_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun j _ => ?_
  rw [← sum_mul_sum]
  rfl

lemma unfR_eq_unfL (A B : Matrix (Fin m) (Fin N) ℝ) (W : Matrix (Fin n) (Fin m) ℝ) :
    unfR (W * face A B) = unfL (W * face B A) := by
  ext ⟨a, i⟩ j
  simp only [unfR, unfL, face, of_apply, Matrix.mul_apply]
  exact sum_congr rfl fun k _ => by ring

lemma unfR_gram (U V : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) :
    (unfR (W * face (U * X) (V * X)))ᵀ * unfR (W * face (U * X) (V * X)) =
      Xᵀ * modeGram V U W X * X := by
  rw [unfR_eq_unfL, unfL_gram]

lemma out_gram (U V : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) :
    (W * face (U * X) (V * X)) * (W * face (U * X) (V * X))ᵀ = outGram U V W X := by
  have : face (U * X) (V * X) * (face (U * X) (V * X))ᵀ =
      (U * Sig X * Uᵀ) ⊙ (V * Sig X * Vᵀ) := by
    ext k l
    rw [hadamard_apply, sig_entry, sig_entry, Matrix.mul_apply, Fintype.sum_prod_type, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [face, of_apply, transpose_apply]; ring
  rw [outGram, ← this]
  simp only [transpose_mul, Matrix.mul_assoc]

lemma psdL (U V : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) : (Xᵀ * modeGram U V W X * X).PosSemidef := by
  rw [← unfL_gram]; exact posSemidef_transpose_mul _

lemma psdO (U V : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) : (outGram U V W X).PosSemidef := by
  rw [← out_gram]; exact posSemidef_mul_transpose _

/-- Leading-order error of the simultaneous three-mode truncation. -/
lemma tensor_error (U V : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) :
    frobSq (W * face (U * X) (V * X) - topProj (outGram U V W X) r *
        (W * face (jointU U V W X r * X) (jointV U V W X r * X))) ≤ tau U V W X r := by
  have hL := isProj_topProj (psdL U V W X) r
  have hR := isProj_topProj (psdL V U W X) r
  have hO := isProj_topProj (psdO U V W X) r
  set P := topProj (Xᵀ * modeGram U V W X * X) r with hPdef
  set P' := topProj (Xᵀ * modeGram V U W X * X) r with hP'def
  set Q := topProj (outGram U V W X) r with hQdef
  set T := W * face (U * X) (V * X) with hT
  have kA : IsProj (P ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) :=
    ⟨by rw [← kroneckerMap_transpose, hL.symm, transpose_one],
      by rw [← mul_kronecker_mul, hL.idem, Matrix.one_mul]⟩
  have kB : IsProj ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ P') :=
    ⟨by rw [← kroneckerMap_transpose, hR.symm, transpose_one],
      by rw [← mul_kronecker_mul, hR.idem, Matrix.one_mul]⟩
  have kAB : (P ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) * ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ P') =
      ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ P') * (P ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul]; simp
  have hface : W * face (jointU U V W X r * X) (jointV U V W X r * X) =
      T * (P ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) * ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ P') := by
    rw [hT, Matrix.mul_assoc, Matrix.mul_assoc, ← mul_kronecker_mul, face_mul, Matrix.mul_one,
      Matrix.one_mul, jointU, jointV, rowTrunc_mul, rowTrunc_mul]
  have h1 := frobSq_three_mode hO kA kB kAB T
  have eL : frobSq (T - T * (P ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ))) =
      tail (Xᵀ * modeGram U V W X * X) r := by
    have : unfL (T - T * (P ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ))) = unfL T - unfL T * P := by
      rw [← unfL_mul]; rfl
    rw [← frobSq_unfL, this, hL.frobSq_sub_right, unfL_gram, hPdef, trace_topProj_mul (psdL U V W X)]
    rfl
  have eR : frobSq (T - T * ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ P')) =
      tail (Xᵀ * modeGram V U W X * X) r := by
    have : unfR (T - T * ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ P')) = unfR T - unfR T * P' := by
      rw [← unfR_mul]; rfl
    rw [← frobSq_unfR, this, hR.frobSq_sub_right, unfR_gram, hP'def,
      trace_topProj_mul (psdL V U W X)]
    rfl
  have eO : frobSq (T - Q * T) = tail (outGram U V W X) r := by
    rw [hO.frobSq_sub_left, out_gram, hQdef, trace_topProj_mul (psdO U V W X)]; rfl
  rw [eL, eR, eO] at h1
  rw [hface]
  exact h1

/-! ### Nonlinear remainder -/

/-- Diagonal `T(xᵢ,xᵢ)` of the tensor: the leading-order model on the ensemble. -/
def diagT (T : Matrix (Fin n) (Fin N × Fin N) ℝ) : Matrix (Fin n) (Fin N) ℝ :=
  of fun a i => T a (i, i)

lemma frobSq_diagT_le (T : Matrix (Fin n) (Fin N × Fin N) ℝ) : frobSq (diagT T) ≤ frobSq T := by
  simp only [frobSq, diagT, of_apply, Fintype.sum_prod_type]
  exact sum_le_sum fun a _ => sum_le_sum fun i _ =>
    single_le_sum (f := fun j => T a (i, j) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

/-- Remainder features `ρ(A) ⊙ B`. -/
noncomputable def rem (A B : Matrix (Fin m) (Fin N) ℝ) : Matrix (Fin m) (Fin N) ℝ :=
  A.map rho ⊙ B

lemma feat_split (U V : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin n) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) :
    C * feat U V X = diagT (C * face (U * X) (V * X)) - C * rem (U * X) (V * X) := by
  ext a i
  simp only [diagT, Matrix.sub_apply, Matrix.mul_apply (M := C), of_apply, feat, rem, face, hadamard_apply,
    Matrix.map_apply, rho, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by ring

lemma entry_sq_le (A : Matrix (Fin m) (Fin N) ℝ) (k : Fin m) (i : Fin N) :
    A k i ^ 2 ≤ frobSq A :=
  (single_le_sum (f := fun j => A k j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans
    (single_le_sum (f := fun k => ∑ j, A k j ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ k))

lemma frob_rem_le (A B : Matrix (Fin m) (Fin N) ℝ) :
    frob (rem A B) ≤ frob A ^ 3 * frob B / 2 := by
  have h : frobSq (rem A B) ≤ (frob A ^ 3 * frob B / 2) ^ 2 := by
    have e : (frob A ^ 3 * frob B / 2) ^ 2 = ∑ k, ∑ i, frobSq A ^ 3 / 4 * B k i ^ 2 := by
      have : (frob A ^ 3 * frob B / 2) ^ 2 = (frob A ^ 2) ^ 3 * frob B ^ 2 / 4 := by ring
      rw [this, frob_sq, frob_sq]
      simp only [← mul_sum]
      rw [show ∑ k, ∑ i, B k i ^ 2 = frobSq B from rfl]; ring
    rw [e]
    refine sum_le_sum fun k _ => sum_le_sum fun i _ => ?_
    simp only [rem, hadamard_apply, Matrix.map_apply, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h1 := abs_rho_le (A k i)
    have h2 : rho (A k i) ^ 2 ≤ (|A k i| ^ 3 / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : (|A k i| ^ 3 / 2) ^ 2 = (A k i ^ 2) ^ 3 / 4 := by rw [← sq_abs (A k i)]; ring
    have h4 : (A k i ^ 2) ^ 3 ≤ frobSq A ^ 3 :=
      pow_le_pow_left₀ (sq_nonneg _) (entry_sq_le A k i) 3
    linarith
  have h0 : 0 ≤ frob A ^ 3 * frob B / 2 := by
    have := frob_nonneg A; have := frob_nonneg B; positivity
  calc frob (rem A B) ≤ √((frob A ^ 3 * frob B / 2) ^ 2) := Real.sqrt_le_sqrt h
    _ = _ := Real.sqrt_sq h0

/-! ## 7. Main results -/

theorem rank_jointU_le (U V : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) : Matrix.rank (jointU U V W X r) ≤ r :=
  rank_rowTrunc_le _ _ _ _ (psdL U V W X)

theorem rank_jointV_le (U V : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) : Matrix.rank (jointV U V W X r) ≤ r :=
  rank_rowTrunc_le _ _ _ _ (psdL V U W X)

theorem rank_jointW_le (U V : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) : Matrix.rank (jointW U V W X r) ≤ r :=
  rank_refit_le _ _ _

/-- Exact error of the joint construction. -/
theorem joint_error (U V : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) :
    E U V W X (jointU U V W X r) (jointV U V W X r) (jointW U V W X r) =
      frobSq (W * feat U V X) - captured (W * feat U V X)
        (feat (jointU U V W X r) (jointV U V W X r) X) r := by
  rw [E_eq, jointW, refit_error]

/-- **A-priori bound**: discarded tensor energy plus the nonlinear remainder of `g`. -/
theorem joint_bound (U V : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) :
    √(E U V W X (jointU U V W X r) (jointV U V W X r) (jointW U V W X r)) ≤
      √(tau U V W X r) + frob W * frob (U * X) ^ 3 * frob (V * X) := by
  set Q := topProj (outGram U V W X) r
  have hQ : IsProj Q := isProj_topProj (psdO U V W X) r
  set U₁ := jointU U V W X r with hU₁
  set V₁ := jointV U V W X r with hV₁
  have hQr : (Q * W).rank ≤ r := (rank_mul_le_left _ _).trans
    ((rank_mul_le_left _ _).trans (rank_topPinv_le (psdO U V W X) r))
  -- the refit is at least as good as the projected readout `Q W`
  have h1 : E U V W X U₁ V₁ (jointW U V W X r) ≤
      frobSq (W * feat U V X - Q * W * feat U₁ V₁ X) := by
    rw [hU₁, hV₁, joint_error]
    exact refit_optimal _ _ _ hQr
  -- split into tensor truncation and two remainders
  have h2 : W * feat U V X - Q * W * feat U₁ V₁ X =
      diagT (W * face (U * X) (V * X) - Q * (W * face (U₁ * X) (V₁ * X))) +
        (-(W * rem (U * X) (V * X)) + Q * (W * rem (U₁ * X) (V₁ * X))) := by
    rw [feat_split U V W X, feat_split U₁ V₁ (Q * W) X, Matrix.mul_assoc Q W,
      Matrix.mul_assoc Q W]
    ext a i
    simp only [diagT, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, of_apply]; ring
  have h3 : frob (diagT (W * face (U * X) (V * X) - Q * (W * face (U₁ * X) (V₁ * X)))) ≤
      √(tau U V W X r) :=
    Real.sqrt_le_sqrt ((frobSq_diagT_le _).trans (tensor_error U V W X r))
  have hU : frob (U₁ * X) ≤ frob (U * X) := by
    rw [hU₁, jointU, rowTrunc_mul]
    exact Real.sqrt_le_sqrt ((isProj_topProj (psdL U V W X) r).frobSq_mul_le _)
  have hV : frob (V₁ * X) ≤ frob (V * X) := by
    rw [hV₁, jointV, rowTrunc_mul]
    exact Real.sqrt_le_sqrt ((isProj_topProj (psdL V U W X) r).frobSq_mul_le _)
  have h4 : frob (W * rem (U * X) (V * X)) ≤ frob W * (frob (U * X) ^ 3 * frob (V * X) / 2) :=
    (frob_mul_le _ _).trans (mul_le_mul_of_nonneg_left (frob_rem_le _ _) (frob_nonneg _))
  have h5 : frob (Q * (W * rem (U₁ * X) (V₁ * X))) ≤
      frob W * (frob (U * X) ^ 3 * frob (V * X) / 2) := by
    refine (Real.sqrt_le_sqrt (hQ.frobSq_mul_le' _)).trans ((frob_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left ((frob_rem_le _ _).trans ?_) (frob_nonneg _)))
    have := mul_le_mul (pow_le_pow_left₀ (frob_nonneg _) hU 3) hV (frob_nonneg _)
      (pow_nonneg (frob_nonneg _) 3)
    linarith
  calc √(E U V W X U₁ V₁ (jointW U V W X r))
      ≤ frob (W * feat U V X - Q * W * feat U₁ V₁ X) := Real.sqrt_le_sqrt h1
    _ ≤ _ := by
        rw [h2]
        refine (frob_add_le _ _).trans ?_
        have := frob_add_le (-(W * rem (U * X) (V * X))) (Q * (W * rem (U₁ * X) (V₁ * X)))
        rw [frob_neg] at this
        linarith

/-- **Exact criterion**: the joint construction beats a sequential baseline iff its features
capture strictly more rank-`r` target energy. -/
theorem joint_lt_iff {U V : Matrix (Fin m) (Fin n) ℝ} {W : Matrix (Fin n) (Fin m) ℝ}
    {X : Matrix (Fin n) (Fin N) ℝ} {r : ℕ} {Us Vs : Matrix (Fin m) (Fin n) ℝ}
    {Ws : Matrix (Fin n) (Fin m) ℝ} (h : IsSeqBaseline U V W X r Us Vs Ws) :
    E U V W X (jointU U V W X r) (jointV U V W X r) (jointW U V W X r) < E U V W X Us Vs Ws ↔
      captured (W * feat U V X) (feat Us Vs X) r <
        captured (W * feat U V X) (feat (jointU U V W X r) (jointV U V W X r) X) r := by
  rw [joint_error, h.error]; constructor <;> intro h <;> linarith

/-- **A-priori sufficient condition**: tensor tail + remainder below the baseline's exact error. -/
theorem joint_lt_of_bound {U V : Matrix (Fin m) (Fin n) ℝ} {W : Matrix (Fin n) (Fin m) ℝ}
    {X : Matrix (Fin n) (Fin N) ℝ} {r : ℕ} {Us Vs : Matrix (Fin m) (Fin n) ℝ}
    {Ws : Matrix (Fin n) (Fin m) ℝ} (h : IsSeqBaseline U V W X r Us Vs Ws)
    (hc : √(tau U V W X r) + frob W * frob (U * X) ^ 3 * frob (V * X) <
      √(frobSq (W * feat U V X) - captured (W * feat U V X) (feat Us Vs X) r)) :
    E U V W X (jointU U V W X r) (jointV U V W X r) (jointW U V W X r) < E U V W X Us Vs Ws := by
  rw [← h.error] at hc
  exact lt_of_not_ge fun hle =>
    absurd ((joint_bound U V W X r).trans_lt hc) (not_lt.2 (Real.sqrt_le_sqrt hle))

/-! ## 8. Explicit witness: `n = m = N = 2`, `r = 1`, all matrices invertible -/

def wU : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]
def wV : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]
noncomputable def wW : Matrix (Fin 2) (Fin 2) ℝ := !![1/20, 0; 0, 1]
noncomputable def wX : Matrix (Fin 2) (Fin 2) ℝ := !![1/10, 0; 0, 1/10]

/-- The only best rank-one approximation of `diag(1/5, 1/10)` is `diag(1/5, 0)`. -/
lemma best_rank_one {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.rank ≤ 1)
    (h : frobSq (!![1/5, 0; 0, 1/10] - B) ≤ 1/100) : B 0 1 = 0 ∧ B 1 1 = 0 := by
  have hdet : B.det = 0 := by
    by_contra hne
    have := rank_of_isUnit B ((isUnit_iff_isUnit_det B).2 (isUnit_iff_ne_zero.2 hne))
    simp at this; omega
  rw [det_fin_two] at hdet
  simp only [frobSq, Fin.sum_univ_two, Matrix.sub_apply, of_apply, cons_val', cons_val_zero, cons_val_one,
    cons_val_fin_one] at h
  generalize B 0 0 = a at *
  generalize B 0 1 = b at *
  generalize B 1 0 = c at *
  generalize B 1 1 = d at *
  have hd : d ≤ 0 := by nlinarith [sq_nonneg (a + d - 1/5), sq_nonneg (b - c)]
  have hd' : 0 ≤ d := by nlinarith [sq_nonneg (1/5 - a), sq_nonneg b, sq_nonneg c]
  have hd0 : d = 0 := le_antisymm hd hd'
  subst hd0
  refine ⟨?_, rfl⟩
  have : b ^ 2 ≤ 0 := by nlinarith [sq_nonneg (1/5 - a), sq_nonneg c]
  exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg b))

lemma wUX : wU * wX = !![1/5, 0; 0, 1/10] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [wU, wX, Matrix.mul_apply, Fin.sum_univ_two]

/-- Any Σ-weighted best rank-one approximation of `wU` annihilates the second sample. -/
lemma seq_kills {Us : Matrix (Fin 2) (Fin 2) ℝ} (hr : Us.rank ≤ 1)
    (hb : ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.rank ≤ 1 →
      frobSq ((wU - Us) * wX) ≤ frobSq ((wU - A) * wX)) (k : Fin 2) : (Us * wX) k 1 = 0 := by
  have hA : (!![2, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).rank ≤ 1 := by
    have : (!![2, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = vecMulVec ![2, 0] ![1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply]
    rw [this]; exact rank_vecMulVec_le _ _
  have h1 := hb _ hA
  have h2 : frobSq ((wU - !![2, 0; 0, 0]) * wX) = 1/100 := by
    norm_num [frobSq, wU, wX, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h2, Matrix.sub_mul, wUX] at h1
  have := best_rank_one ((rank_mul_le_left _ _).trans hr) h1
  fin_cases k
  · exact this.1
  · exact this.2

/-- Every sequential baseline has error at least `1/10100` on the witness. -/
lemma witness_seq_lower {Us Vs Ws : Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsSeqBaseline wU wV wW wX 1 Us Vs Ws) : 1/10100 ≤ E wU wV wW wX Us Vs Ws := by
  have hk := seq_kills h.rankU h.bestU
  have hz : (Ws * feat Us Vs wX) 1 1 = 0 := by
    rw [Matrix.mul_apply]
    exact sum_eq_zero fun k _ => by simp [feat, hk k]
  have hy : (wW * feat wU wV wX) 1 1 ^ 2 = 1/10100 := by
    have e : (wW * feat wU wV wX) 1 1 = g (1/10) * (1/10) := by
      simp [Matrix.mul_apply, feat, Fin.sum_univ_two, wW, wU, wV, wX]
    rw [e, g, mul_pow, div_pow, sq_sqrt']; norm_num
  rw [E_eq, ← hy]
  calc (wW * feat wU wV wX) 1 1 ^ 2
      = (wW * feat wU wV wX - Ws * feat Us Vs wX) 1 1 ^ 2 := by rw [Matrix.sub_apply, hz, sub_zero]
    _ ≤ _ := entry_sq_le _ 1 1

/-- Projection onto the second coordinate. -/
def e2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]

lemma isProj_e2 : IsProj e2 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [e2, Matrix.mul_apply]

lemma trace_e2 : trace e2 ≤ ((1 : ℕ) : ℝ) := by simp [e2, trace, Fin.sum_univ_two]

lemma witness_tau : tau wU wV wW wX 1 ≤ 12/1000000 := by
  have h1 := tail_le (psdL wU wV wW wX) isProj_e2 trace_e2
  have h2 := tail_le (psdL wV wU wW wX) isProj_e2 trace_e2
  have h3 := tail_le (psdO wU wV wW wX) isProj_e2 trace_e2
  have e1 : trace (wXᵀ * modeGram wU wV wW wX * wX) -
      trace (e2 * (wXᵀ * modeGram wU wV wW wX * wX)) = 4/1000000 := by
    simp only [trace, diag_apply, modeGram, Sig, Matrix.mul_apply, Fin.sum_univ_two, hadamard_apply,
      transpose_apply]
    norm_num [wU, wV, wW, wX, e2]
  have e1' : trace (wXᵀ * modeGram wV wU wW wX * wX) -
      trace (e2 * (wXᵀ * modeGram wV wU wW wX * wX)) = 4/1000000 := e1
  have e3 : trace (outGram wU wV wW wX) - trace (e2 * outGram wU wV wW wX) = 4/1000000 := by
    simp only [trace, diag_apply, outGram, Sig, Matrix.mul_apply, Fin.sum_univ_two, hadamard_apply,
      transpose_apply]
    norm_num [wU, wV, wW, wX, e2]
  unfold tau
  rw [e1] at h1; rw [e1'] at h2; rw [e3] at h3
  linarith

lemma witness_bound :
    √(tau wU wV wW wX 1) + frob wW * frob (wU * wX) ^ 3 * frob (wV * wX) < √(1/10100) := by
  have h1 : √(tau wU wV wW wX 1) ≤ 35/10000 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith [witness_tau]
  have hf : frobSq (wU * wX) = 1/20 := by
    rw [wUX]; norm_num [frobSq, Fin.sum_univ_two]
  have h2 : frob (wU * wX) ^ 3 * frob (wV * wX) = 1/400 := by
    have : frob (wU * wX) ^ 3 * frob (wV * wX) = (frob (wU * wX) ^ 2) ^ 2 := by
      change frob (wU * wX) ^ 3 * frob (wU * wX) = _; ring
    rw [this, frob_sq, hf]; norm_num
  have h3 : frob wW ≤ 11/10 := by
    unfold frob
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num [frobSq, Fin.sum_univ_two, wW]
  have h4 : (99/10000 : ℝ) < √(1/10100) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [mul_assoc, h2]
  linarith

/-- On the witness the a-priori hypothesis of `joint_lt_of_bound` holds for every baseline. -/
lemma witness_hyp {Us Vs Ws : Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsSeqBaseline wU wV wW wX 1 Us Vs Ws) :
    √(tau wU wV wW wX 1) + frob wW * frob (wU * wX) ^ 3 * frob (wV * wX) <
      √(frobSq (wW * feat wU wV wX) - captured (wW * feat wU wV wX) (feat Us Vs wX) 1) := by
  rw [← h.error]
  exact witness_bound.trans_le (Real.sqrt_le_sqrt (witness_seq_lower h))

/-- **Main theorem.**
For all dimensions, ranks, weights and data:
1. the joint factors have rank `≤ r`;
2. their ensemble error obeys the a-priori bound (tensor tail + nonlinear remainder of `g`);
3. the closed-form sequential baseline satisfies its variational definition;
4. against *every* sequential baseline, strict improvement holds iff the joint features capture
   more rank-`r` target energy, and
5. it is implied by the a-priori inequality.
6. All hypotheses are satisfiable: on an explicit `2×2`, `r = 1` instance with `U, V, W, X`
   invertible, the a-priori inequality and strict improvement hold for every baseline. -/
theorem joint_lowrank_main :
    (∀ (m n N r : ℕ) (U V : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
      (X : Matrix (Fin n) (Fin N) ℝ),
      Matrix.rank (jointU U V W X r) ≤ r ∧ Matrix.rank (jointV U V W X r) ≤ r ∧
      Matrix.rank (jointW U V W X r) ≤ r ∧
      √(E U V W X (jointU U V W X r) (jointV U V W X r) (jointW U V W X r)) ≤
        √(tau U V W X r) + frob W * frob (U * X) ^ 3 * frob (V * X) ∧
      IsSeqBaseline U V W X r (seqTrunc U X r) (seqTrunc V X r) (seqW U V W X r) ∧
      ∀ Us Vs Ws, IsSeqBaseline U V W X r Us Vs Ws →
        (E U V W X (jointU U V W X r) (jointV U V W X r) (jointW U V W X r) < E U V W X Us Vs Ws ↔
          captured (W * feat U V X) (feat Us Vs X) r <
            captured (W * feat U V X) (feat (jointU U V W X r) (jointV U V W X r) X) r) ∧
        (√(tau U V W X r) + frob W * frob (U * X) ^ 3 * frob (V * X) <
            √(frobSq (W * feat U V X) - captured (W * feat U V X) (feat Us Vs X) r) →
          E U V W X (jointU U V W X r) (jointV U V W X r) (jointW U V W X r) <
            E U V W X Us Vs Ws)) ∧
    (wU.det ≠ 0 ∧ wV.det ≠ 0 ∧ wW.det ≠ 0 ∧ wX.det ≠ 0 ∧
      ∀ Us Vs Ws, IsSeqBaseline wU wV wW wX 1 Us Vs Ws →
        √(tau wU wV wW wX 1) + frob wW * frob (wU * wX) ^ 3 * frob (wV * wX) <
          √(frobSq (wW * feat wU wV wX) - captured (wW * feat wU wV wX) (feat Us Vs wX) 1) ∧
        E wU wV wW wX (jointU wU wV wW wX 1) (jointV wU wV wW wX 1) (jointW wU wV wW wX 1) <
          E wU wV wW wX Us Vs Ws) := by
  refine ⟨fun m n N r U V W X => ⟨rank_jointU_le U V W X r, rank_jointV_le U V W X r,
    rank_jointW_le U V W X r, joint_bound U V W X r, seq_isSeqBaseline U V W X r,
    fun Us Vs Ws h => ⟨joint_lt_iff h, joint_lt_of_bound h⟩⟩, ?_, ?_, ?_, ?_,
    fun Us Vs Ws h => ⟨witness_hyp h, joint_lt_of_bound h (witness_hyp h)⟩⟩ <;>
  norm_num [wU, wV, wW, wX, det_fin_two]

/-- Strict improvement over the closed-form baseline itself on the witness. -/
theorem witness_strict :
    E wU wV wW wX (jointU wU wV wW wX 1) (jointV wU wV wW wX 1) (jointW wU wV wW wX 1) <
      E wU wV wW wX (seqTrunc wU wX 1) (seqTrunc wV wX 1) (seqW wU wV wW wX 1) :=
  (joint_lowrank_main.2.2.2.2.2 _ _ _ (seq_isSeqBaseline wU wV wW wX 1)).2

/-! # Part II: never worse than the baseline, valid at every activation scale, and measured against
the global optimum -/

/-! ## 9. Exact linear solves for the factor `Ṽ` -/

section Solve
variable {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

/-- The model is linear in `D` when `Ũ` (hence the gate `G`) and `W̃` are fixed:
`D ↦ W (G ⊙ (A D B))`. -/
def lin (W : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin m) (Fin N) ℝ) (A : Matrix (Fin m) p ℝ)
    (B : Matrix q (Fin N) ℝ) (D : Matrix p q ℝ) : Matrix (Fin n) (Fin N) ℝ := W * (G ⊙ (A * D * B))

/-- Design matrix of `lin`: row `(s,t)` is the response to the unit matrix `E_{st}`. -/
def design (W : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin m) (Fin N) ℝ) (A : Matrix (Fin m) p ℝ)
    (B : Matrix q (Fin N) ℝ) : Matrix (p × q) (Fin n × Fin N) ℝ :=
  of fun s t => lin W G A B (Matrix.single s.1 s.2 1) t.1 t.2

/-- Column vectorisation. -/
def vec1 {α β : Type*} (M : Matrix α β ℝ) : Matrix (α × β) Unit ℝ := of fun s _ => M s.1 s.2

/-- Negative half-gradient of `‖R - lin D‖²` at `D = 0`. -/
def grad (W : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin m) (Fin N) ℝ) (A : Matrix (Fin m) p ℝ)
    (B : Matrix q (Fin N) ℝ) (R : Matrix (Fin n) (Fin N) ℝ) : Matrix p q ℝ :=
  Aᵀ * ((Wᵀ * R) ⊙ G) * Bᵀ

/-- Closed-form least-squares solution of `min_D ‖R - lin D‖²` (one pseudo-inverse). -/
noncomputable def step (W : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin m) (Fin N) ℝ)
    (A : Matrix (Fin m) p ℝ) (B : Matrix q (Fin N) ℝ) (R : Matrix (Fin n) (Fin N) ℝ) :
    Matrix p q ℝ :=
  of fun s t => (topPinv (design W G A B * (design W G A B)ᵀ) (Fintype.card (p × q)) *
    vec1 (grad W G A B R)) (s, t) ()

lemma frobSq_vec1 {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) :
    frobSq (vec1 M) = frobSq M := by
  simp [frobSq, vec1, Fintype.sum_prod_type]

omit [Fintype q] [DecidableEq p] [DecidableEq q] in
lemma trace_lin (W : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin m) (Fin N) ℝ)
    (M : Matrix (Fin m) (Fin N) ℝ) (R : Matrix (Fin n) (Fin N) ℝ) :
    trace ((W * (G ⊙ M))ᵀ * R) = trace (Mᵀ * ((Wᵀ * R) ⊙ G)) := by
  rw [transpose_mul, Matrix.mul_assoc]
  simp only [trace, diag_apply, Matrix.mul_apply (M := (G ⊙ M)ᵀ), Matrix.mul_apply (M := Mᵀ),
    transpose_apply, hadamard_apply]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

lemma design_mul_vec (W : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin m) (Fin N) ℝ)
    (A : Matrix (Fin m) p ℝ) (B : Matrix q (Fin N) ℝ) (R : Matrix (Fin n) (Fin N) ℝ) :
    design W G A B * vec1 R = vec1 (grad W G A B R) := by
  ext ⟨s, t⟩ u
  have h1 : (design W G A B * vec1 R) (s, t) u =
      trace ((lin W G A B (Matrix.single s t 1))ᵀ * R) := by
    simp only [design, vec1, Matrix.mul_apply, of_apply, Fintype.sum_prod_type, trace, diag_apply,
      transpose_apply]
    rw [sum_comm]
  rw [h1, lin, trace_lin (W := W) (G := G)]
  have h2 : trace ((A * Matrix.single s t (1:ℝ) * B)ᵀ * ((Wᵀ * R) ⊙ G)) =
      trace ((Matrix.single s t (1:ℝ))ᵀ * grad W G A B R) := by
    rw [grad, transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h2]
  simp [vec1, trace, Matrix.mul_apply, Matrix.single_apply, ite_and]

omit [DecidableEq p] [DecidableEq q] in
lemma lin_sum {ι : Type*} (W : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin m) (Fin N) ℝ)
    (A : Matrix (Fin m) p ℝ) (B : Matrix q (Fin N) ℝ) (S : Finset ι) (f : ι → Matrix p q ℝ) :
    lin W G A B (∑ i ∈ S, f i) = ∑ i ∈ S, lin W G A B (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => ext; simp [lin, Matrix.mul_apply]
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha, ← ih]
    simp only [lin, Matrix.mul_add, Matrix.add_mul, hadamard_add]

lemma lin_vec (W : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin m) (Fin N) ℝ)
    (A : Matrix (Fin m) p ℝ) (B : Matrix q (Fin N) ℝ) (D : Matrix p q ℝ) :
    vec1 (lin W G A B D) = (design W G A B)ᵀ * vec1 D := by
  have hsm : ∀ s t, lin W G A B (Matrix.single s t (D s t)) =
      D s t • lin W G A B (Matrix.single s t 1) := by
    intro s t
    have : Matrix.single s t (D s t) = D s t • Matrix.single s t (1:ℝ) := by simp
    rw [this]
    simp only [lin, Matrix.mul_smul, Matrix.smul_mul, hadamard_smul]
  ext ⟨a, i⟩ u
  conv_lhs => rw [matrix_eq_sum_single D, lin_sum]
  simp only [lin_sum, hsm, vec1, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, transpose_apply, design, Fintype.sum_prod_type]
  exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => mul_comm _ _

/-- `step` solves the least-squares problem exactly, and strictly lowers the error
iff the gradient is nonzero. -/
lemma step_spec (W : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin m) (Fin N) ℝ)
    (A : Matrix (Fin m) p ℝ) (B : Matrix q (Fin N) ℝ) (R : Matrix (Fin n) (Fin N) ℝ) :
    (∀ D, frobSq (R - lin W G A B (step W G A B R)) ≤ frobSq (R - lin W G A B D)) ∧
    (frobSq (R - lin W G A B (step W G A B R)) < frobSq R ↔ grad W G A B R ≠ 0) ∧
    (grad W G A B R = 0 → step W G A B R = 0) := by
  set Φ := design W G A B with hΦdef
  obtain ⟨h1, h2, h3, h4, -⟩ := pinv_facts Φ (le_refl (Fintype.card (p × q)))
  set Z := topPinv (Φ * Φᵀ) (Fintype.card (p × q)) with hZ
  have hP : IsProj (Φᵀ * Z * Φ) := by
    refine ⟨by simp [transpose_mul, h1, Matrix.mul_assoc], ?_⟩
    calc Φᵀ * Z * Φ * (Φᵀ * Z * Φ) = Φᵀ * (Z * (Φ * Φᵀ) * Z) * Φ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h2]
  have hΦP : Φ * (Φᵀ * Z * Φ) = Φ := by
    calc Φ * (Φᵀ * Z * Φ) = Φ * Φᵀ * Z * Φ := by simp only [Matrix.mul_assoc]
      _ = Φ := by rw [h3, h4]
  have hPΦ : (Φᵀ * Z * Φ) * Φᵀ = Φᵀ := by
    have := congrArg transpose hΦP
    rwa [transpose_mul, hP.symm] at this
  have hv : vec1 (step W G A B R) = Z * vec1 (grad W G A B R) := by
    ext ⟨s, t⟩ u; rfl
  have hstep : vec1 (lin W G A B (step W G A B R)) = (Φᵀ * Z * Φ) * vec1 R := by
    rw [lin_vec, hv, ← design_mul_vec]; simp only [← hΦdef, Matrix.mul_assoc]
  have hsub : ∀ M M' : Matrix (Fin n) (Fin N) ℝ, vec1 (M - M') = vec1 M - vec1 M' := by
    intro M M'; ext; rfl
  have hpy := hP.frobSq_left (vec1 R)
  have he : frobSq (R - lin W G A B (step W G A B R)) =
      frobSq (vec1 R - (Φᵀ * Z * Φ) * vec1 R) := by
    rw [← frobSq_vec1, hsub, hstep]
  refine ⟨fun D => ?_, ?_, ?_⟩
  · have h5 := hP.frobSq_left (vec1 (R - lin W G A B D))
    have h6 : vec1 (R - lin W G A B D) - (Φᵀ * Z * Φ) * vec1 (R - lin W G A B D) =
        vec1 R - (Φᵀ * Z * Φ) * vec1 R := by
      rw [hsub, lin_vec, Matrix.mul_sub, ← Matrix.mul_assoc (Φᵀ * Z * Φ) Φᵀ, hPΦ]; abel
    rw [h6, frobSq_vec1] at h5
    rw [he, h5]; linarith [frobSq_nonneg ((Φᵀ * Z * Φ) * vec1 (R - lin W G A B D))]
  · rw [he, ← frobSq_vec1 R, hpy]
    constructor
    · intro hlt h0
      have : (Φᵀ * Z * Φ) * vec1 R = 0 := by
        rw [Matrix.mul_assoc, hΦdef, design_mul_vec, h0]
        ext; simp [vec1, Matrix.mul_apply]
      rw [this] at hlt; simp [frobSq] at hlt
    · intro hne
      have hpos : 0 < frobSq ((Φᵀ * Z * Φ) * vec1 R) := by
        refine lt_of_le_of_ne (frobSq_nonneg _) fun h0 => hne ?_
        have h7 : Φ * vec1 R = 0 := by
          rw [← hΦP, Matrix.mul_assoc, frobSq_eq_zero h0.symm, Matrix.mul_zero]
        rw [hΦdef, design_mul_vec] at h7
        ext s t; exact congrFun (congrFun h7 (s, t)) ()
      linarith
  · intro h0
    ext s t
    have := congrFun (congrFun hv (s, t)) ()
    rw [h0] at this
    simpa [vec1, Matrix.mul_apply] using this

end Solve

/-- A candidate student `(Ũ, Ṽ, W̃)`. -/
structure Student (m n : ℕ) where
  U : Matrix (Fin m) (Fin n) ℝ
  V : Matrix (Fin m) (Fin n) ℝ
  W : Matrix (Fin n) (Fin m) ℝ

/-- All three factors have rank `≤ r`. -/
def Student.RankLe (t : Student m n) (r : ℕ) : Prop :=
  Matrix.rank t.U ≤ r ∧ Matrix.rank t.V ≤ r ∧ Matrix.rank t.W ≤ r

/-- Ensemble error of the student `t` for the teacher `T`. -/
noncomputable def Err (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (t : Student m n) : ℝ :=
  E T.U T.V T.W X t.U t.V t.W

/-- Targets `Y = [H(x₁) … H(x_N)]`. -/
noncomputable def target (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) :
    Matrix (Fin n) (Fin N) ℝ := T.W * feat T.U T.V X

/-- Residual of `t`. -/
noncomputable def resid (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (t : Student m n) :
    Matrix (Fin n) (Fin N) ℝ := target T X - t.W * feat t.U t.V X

/-- Row-space gradient in `Ṽ`: directions `Ṽ ↦ Ṽ + Ṽ D`. -/
noncomputable def gradRow (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (t : Student m n) :
    Matrix (Fin n) (Fin n) ℝ := grad t.W ((t.U * X).map g) t.V X (resid T X t)

/-- Column-space gradient in `Ṽ`: directions `Ṽ ↦ Ṽ + C Ṽ`.  Together with `gradRow` these are all
tangent directions of the rank variety at `Ṽ`. -/
noncomputable def gradCol (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (t : Student m n) :
    Matrix (Fin m) (Fin m) ℝ :=
  grad t.W ((t.U * X).map g) (1 : Matrix (Fin m) (Fin m) ℝ) (t.V * X) (resid T X t)

/-- First exact solve: `Ṽ ↦ Ṽ (1 + D)`. -/
noncomputable def solveRow (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (t : Student m n) :
    Student m n :=
  ⟨t.U, t.V + t.V * step t.W ((t.U * X).map g) t.V X (resid T X t), t.W⟩

/-- Second exact solve: `Ṽ ↦ (1 + C) Ṽ`. -/
noncomputable def solveCol (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (t : Student m n) :
    Student m n :=
  ⟨t.U, t.V + step t.W ((t.U * X).map g) (1 : Matrix (Fin m) (Fin m) ℝ) (t.V * X) (resid T X t) *
    t.V, t.W⟩

/-- Exact rank-`≤ r` readout refit. -/
noncomputable def solveOut (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ)
    (t : Student m n) : Student m n :=
  ⟨t.U, t.V, refit (target T X) (feat t.U t.V X) r⟩

/-- Polish: three exact closed-form solves, once each. -/
noncomputable def polish (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ)
    (t : Student m n) : Student m n := solveOut T X r (solveCol T X (solveRow T X t))

lemma Err_eq (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (t : Student m n) :
    Err T X t = frobSq (resid T X t) := by rw [Err, E_eq]; rfl

lemma solveRow_spec (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (t : Student m n) :
    Err T X (solveRow T X t) ≤ Err T X t ∧
    (Err T X (solveRow T X t) < Err T X t ↔ gradRow T X t ≠ 0) ∧
    (gradRow T X t = 0 → solveRow T X t = t) := by
  obtain ⟨h1, h2, h3⟩ := step_spec t.W ((t.U * X).map g) t.V X (resid T X t)
  have e : resid T X (solveRow T X t) = resid T X t - lin t.W ((t.U * X).map g) t.V X
      (step t.W ((t.U * X).map g) t.V X (resid T X t)) := by
    simp only [resid, solveRow, feat, lin, Matrix.add_mul, hadamard_add, Matrix.mul_add]; abel
  rw [Err_eq, Err_eq, e]
  refine ⟨?_, h2, fun h => ?_⟩
  · have := h1 0
    simpa [lin] using this
  · simp only [solveRow]; rw [h3 h, Matrix.mul_zero, add_zero]

lemma solveCol_spec (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (t : Student m n) :
    Err T X (solveCol T X t) ≤ Err T X t ∧
    (Err T X (solveCol T X t) < Err T X t ↔ gradCol T X t ≠ 0) ∧
    (gradCol T X t = 0 → solveCol T X t = t) := by
  obtain ⟨h1, h2, h3⟩ := step_spec t.W ((t.U * X).map g) (1 : Matrix (Fin m) (Fin m) ℝ)
    (t.V * X) (resid T X t)
  have e : resid T X (solveCol T X t) = resid T X t - lin t.W ((t.U * X).map g)
      (1 : Matrix (Fin m) (Fin m) ℝ) (t.V * X)
      (step t.W ((t.U * X).map g) (1 : Matrix (Fin m) (Fin m) ℝ) (t.V * X) (resid T X t)) := by
    simp only [resid, solveCol, feat, lin, Matrix.add_mul, hadamard_add, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_assoc]; abel
  rw [Err_eq, Err_eq, e]
  refine ⟨?_, h2, fun h => ?_⟩
  · have := h1 0
    simpa [lin] using this
  · simp only [solveCol]; rw [h3 h, Matrix.zero_mul, add_zero]

lemma solveOut_err (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) (t : Student m n) :
    Err T X (solveOut T X r t) =
      frobSq (target T X) - captured (target T X) (feat t.U t.V X) r := by
  rw [Err_eq, resid, solveOut, refit_error]

lemma solveOut_le (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) (t : Student m n)
    (ht : Matrix.rank t.W ≤ r) : Err T X (solveOut T X r t) ≤ Err T X t := by
  rw [solveOut_err, Err_eq, resid]; exact refit_optimal _ _ _ ht

/-- Polishing never increases the error. -/
lemma polish_le (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) (t : Student m n)
    (ht : Matrix.rank t.W ≤ r) : Err T X (polish T X r t) ≤ Err T X t :=
  (solveOut_le T X r (solveCol T X (solveRow T X t)) ht).trans
    ((solveCol_spec T X _).1.trans (solveRow_spec T X t).1)

lemma polish_rank (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) (t : Student m n)
    (ht : t.RankLe r) : (polish T X r t).RankLe r := by
  refine ⟨ht.1, ?_, rank_refit_le _ _ _⟩
  have h1 : Matrix.rank (solveRow T X t).V ≤ r := by
    have : (solveRow T X t).V = t.V * (1 + step t.W ((t.U * X).map g) t.V X (resid T X t)) := by
      rw [Matrix.mul_add, Matrix.mul_one]; rfl
    rw [this]; exact (rank_mul_le_left _ _).trans ht.2.1
  set s := solveRow T X t
  have : (polish T X r t).V = (1 + step s.W ((s.U * X).map g) (1 : Matrix (Fin m) (Fin m) ℝ)
      (s.V * X) (resid T X s)) * s.V := by
    rw [Matrix.add_mul, Matrix.one_mul]; rfl
  rw [this]; exact (rank_mul_le_right _ _).trans h1

/-- For a student whose readout is already optimal, polishing strictly helps **iff** the student is
not a critical point in `Ṽ` on the set of rank-`≤ r` matrices. -/
lemma polish_lt_iff (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) (t : Student m n)
    (ht : Matrix.rank t.W ≤ r)
    (hopt : Err T X t = frobSq (target T X) - captured (target T X) (feat t.U t.V X) r) :
    Err T X (polish T X r t) < Err T X t ↔ gradRow T X t ≠ 0 ∨ gradCol T X t ≠ 0 := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have e1 := (solveRow_spec T X t).2.2 hc.1
    have e2 := (solveCol_spec T X t).2.2 hc.2
    rw [polish, e1, e2, solveOut_err, ← hopt] at h
    exact lt_irrefl _ h
  · intro h
    have h1 := solveRow_spec T X t
    have h2 := solveCol_spec T X (solveRow T X t)
    have h3 := solveOut_le T X r (solveCol T X (solveRow T X t)) ht
    by_cases hr : gradRow T X t = 0
    · rw [h1.2.2 hr] at h2 h3
      rw [polish, h1.2.2 hr]
      exact h3.trans_lt (h2.2.1.2 (h.resolve_left (not_not.2 hr)))
    · exact (h3.trans h2.1).trans_lt (h1.2.1.2 hr)

/-! ## 10. A Taylor-free bound, valid at every activation scale -/

lemma abs_g_sub_le (a b : ℝ) : |g a - g b| ≤ |a - b| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g') (C := 1)
    (s := Set.univ) (x := b) (y := a) (fun x _ => (hasDerivAt_g x).hasDerivWithinAt)
    (fun x _ => by simpa using abs_g'_le x) convex_univ (Set.mem_univ _) (Set.mem_univ _)
  simpa using this

/-- Saturation factor: how much a deviation at teacher activation `a` can move the gate. -/
noncomputable def sat (a : ℝ) : ℝ := min 1 (2 / √(1 + a ^ 2))

lemma sat_nonneg (a : ℝ) : 0 ≤ sat a :=
  le_min zero_le_one (div_nonneg zero_le_two (Real.sqrt_nonneg _))

/-- `|g(a) - g(b)| ≤ min(1, 2/√(1+a²)) |a - b|`. -/
lemma abs_g_sub_le_sat (a b : ℝ) : |g a - g b| ≤ sat a * |a - b| := by
  rw [sat, min_mul_of_nonneg _ _ (abs_nonneg _), one_mul]
  refine le_min (abs_g_sub_le a b) ?_
  have hp := sqrt_pos' a
  have hq := sqrt_pos' b
  have hp2 := sq_sqrt' a
  have hq2 := sq_sqrt' b
  set P := √(1 + a ^ 2)
  set Q := √(1 + b ^ 2)
  have ha : |a| ≤ P := abs_le_of_sq_le_sq (by nlinarith) hp.le |> fun h => h
  have hb : |b| ≤ Q := abs_le_of_sq_le_sq (by nlinarith) hq.le |> fun h => h
  have hQP : |Q - P| ≤ |a - b| := by
    have h1 : |Q - P| * (Q + P) = |a - b| * |a + b| := by
      have h0 : (Q - P) * (Q + P) = -((a - b) * (a + b)) := by nlinarith
      calc |Q - P| * (Q + P) = |(Q - P) * (Q + P)| := by rw [abs_mul, abs_of_pos (add_pos hq hp)]
        _ = |a - b| * |a + b| := by rw [h0, abs_neg, abs_mul]
    have h2 : |a + b| ≤ Q + P := (abs_add_le a b).trans (by linarith)
    have h3 : |Q - P| * (Q + P) ≤ |a - b| * (Q + P) := by
      rw [h1]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    exact le_of_mul_le_mul_right h3 (add_pos hq hp)
  have e : g a - g b = ((a - b) * Q + b * (Q - P)) / (P * Q) := by
    unfold g; change a / P - b / Q = _
    field_simp; ring
  have hn : |(a - b) * Q + b * (Q - P)| ≤ 2 * |a - b| * Q := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hq]
    have := mul_le_mul hb hQP (abs_nonneg _) hq.le
    linarith
  rw [e, abs_div, abs_of_pos (mul_pos hp hq), div_mul_eq_mul_div,
    div_le_div_iff₀ (mul_pos hp hq) hp]
  nlinarith [mul_le_mul_of_nonneg_right hn hp.le]

/-- Influence of hidden unit `k` on the output: `∑ₗ |⟨w_k, w_l⟩|`. -/
def infl (W : Matrix (Fin n) (Fin m) ℝ) (k : Fin m) : ℝ := ∑ l, |(Wᵀ * W) k l|

lemma infl_nonneg (W : Matrix (Fin n) (Fin m) ℝ) (k : Fin m) : 0 ≤ infl W k :=
  sum_nonneg fun _ _ => abs_nonneg _

/-- Row-weighted squared Frobenius norm. -/
def wSq (d : Fin m → ℝ) (M : Matrix (Fin m) (Fin N) ℝ) : ℝ := ∑ k, ∑ i, d k * M k i ^ 2

lemma frobSq_mul_le_wSq (W : Matrix (Fin n) (Fin m) ℝ) (M : Matrix (Fin m) (Fin N) ℝ) :
    frobSq (W * M) ≤ wSq (infl W) M := by
  have hsymm : ∀ k l, (Wᵀ * W) k l = (Wᵀ * W) l k := fun k l => by
    simp only [Matrix.mul_apply, transpose_apply]; exact sum_congr rfl fun _ _ => mul_comm _ _
  have h1 : frobSq (W * M) = ∑ i, ∑ k, ∑ l, (Wᵀ * W) k l * (M k i * M l i) := by
    rw [frobSq_eq_trace', transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ]
    simp only [trace, diag_apply, Matrix.mul_apply (M := Mᵀ), Matrix.mul_apply (M := Wᵀ * W),
      transpose_apply, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  have h2 : wSq (infl W) M = ∑ i, ∑ k, ∑ l, |(Wᵀ * W) k l| * M k i ^ 2 := by
    rw [wSq, sum_comm]; simp only [infl, sum_mul]
  have h3 : ∀ i, ∑ k, ∑ l, |(Wᵀ * W) k l| * M l i ^ 2 = ∑ k, ∑ l, |(Wᵀ * W) k l| * M k i ^ 2 := by
    intro i; rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [hsymm]
  rw [h1, h2]
  refine sum_le_sum fun i _ => ?_
  have h4 : ∑ k, ∑ l, (Wᵀ * W) k l * (M k i * M l i) ≤
      ∑ k, ∑ l, (|(Wᵀ * W) k l| * M k i ^ 2 + |(Wᵀ * W) k l| * M l i ^ 2) / 2 := by
    refine sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
    have h5 : (Wᵀ * W) k l * (M k i * M l i) ≤ |(Wᵀ * W) k l| * |M k i * M l i| := by
      rw [← abs_mul]; exact le_abs_self _
    have h6 : |M k i * M l i| ≤ (M k i ^ 2 + M l i ^ 2) / 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (M k i - M l i), sq_nonneg (M k i + M l i)]
    nlinarith [mul_le_mul_of_nonneg_left h6 (abs_nonneg ((Wᵀ * W) k l))]
  refine h4.trans (le_of_eq ?_)
  simp only [← sum_div, sum_add_distrib]
  rw [h3]; ring

/-- Unit-weighted metric `Aᵀ diag(d) A`. -/
def unitGram (d : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Aᵀ * diagonal d * A

lemma unitGram_eq {d : Fin m → ℝ} (hd : ∀ k, 0 ≤ d k) (A : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) : Xᵀ * unitGram d A * X =
      (diagonal (fun k => √(d k)) * (A * X))ᵀ * (diagonal (fun k => √(d k)) * (A * X)) := by
  have : diagonal d = diagonal (fun k => √(d k)) * diagonal (fun k => √(d k)) := by
    rw [diagonal_mul_diagonal]; congr 1; ext k; exact (Real.mul_self_sqrt (hd k)).symm
  rw [unitGram, this]
  simp only [transpose_mul, diagonal_transpose, Matrix.mul_assoc]

lemma wSq_eq {d : Fin m → ℝ} (hd : ∀ k, 0 ≤ d k) (M : Matrix (Fin m) (Fin N) ℝ) :
    wSq d M = frobSq (diagonal (fun k => √(d k)) * M) := by
  simp only [wSq, frobSq, diagonal_mul, mul_pow, Real.sq_sqrt (hd _)]

/-- The weighted truncation error is exactly the sum of the discarded eigenvalues. -/
lemma rowTrunc_wSq {d : Fin m → ℝ} (hd : ∀ k, 0 ≤ d k) (A : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) :
    wSq d (A * X - rowTrunc A X (unitGram d A) r * X) = tail (Xᵀ * unitGram d A * X) r := by
  have hK : (Xᵀ * unitGram d A * X).PosSemidef := by
    rw [unitGram_eq hd]; exact posSemidef_transpose_mul _
  rw [wSq_eq hd, rowTrunc_mul, Matrix.mul_sub, ← Matrix.mul_assoc _ (A * X),
    (isProj_topProj hK r).frobSq_sub_right, ← unitGram_eq hd, trace_topProj_mul hK]
  rfl

lemma rank_unitTrunc_le {d : Fin m → ℝ} (hd : ∀ k, 0 ≤ d k) (A : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) : (rowTrunc A X (unitGram d A) r).rank ≤ r :=
  rank_rowTrunc_le _ _ _ _ (by rw [unitGram_eq hd]; exact posSemidef_transpose_mul _)

/-- If the factor already has rank `≤ r`, nothing is discarded. -/
lemma tail_unitGram_eq_zero {d : Fin m → ℝ} (hd : ∀ k, 0 ≤ d k) (A : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) {r : ℕ} (hA : A.rank ≤ r) :
    tail (Xᵀ * unitGram d A * X) r = 0 := by
  refine le_antisymm ?_ (by rw [← rowTrunc_wSq hd, wSq_eq hd]; exact frobSq_nonneg _)
  set M := diagonal (fun k => √(d k)) * (A * X)
  have h := eckartYoung' M M (r := r)
    ((rank_mul_le_right _ _).trans ((rank_mul_le_left _ _).trans hA))
  have h0 : frobSq (M - M) = 0 := by rw [sub_self]; simp [frobSq]
  rw [unitGram_eq hd, tail, ← frobSq_eq_trace']
  change frobSq M - topSum (Mᵀ * M) r ≤ 0
  linarith

lemma le_sup' (f : Fin N → ℝ) (i : Fin N) : f i ≤ ⨆ i, f i :=
  le_ciSup (Set.finite_range f).bddAbove i

/-- Weight of unit `k` for truncating `V`: influence × peak gate². -/
noncomputable def dV (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (k : Fin m) : ℝ :=
  infl T.W k * ⨆ i, g ((T.U * X) k i) ^ 2

/-- Unit-weighted truncation of `V`. -/
noncomputable def unitV (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) :
    Matrix (Fin m) (Fin n) ℝ := rowTrunc T.V X (unitGram (dV T X) T.V) r

/-- Weight of unit `k` for truncating `U`: influence × peak (saturation × multiplier)². -/
noncomputable def dU (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) (k : Fin m) : ℝ :=
  infl T.W k * ⨆ i, (sat ((T.U * X) k i) * (unitV T X r * X) k i) ^ 2

noncomputable def unitU (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) :
    Matrix (Fin m) (Fin n) ℝ := rowTrunc T.U X (unitGram (dU T X r) T.U) r

lemma dV_nonneg (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (k : Fin m) : 0 ≤ dV T X k :=
  mul_nonneg (infl_nonneg _ _) (Real.iSup_nonneg fun _ => sq_nonneg _)

lemma dU_nonneg (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) (k : Fin m) :
    0 ≤ dU T X r k :=
  mul_nonneg (infl_nonneg _ _) (Real.iSup_nonneg fun _ => sq_nonneg _)

/-- The unit-weighted candidate, with optimal readout. -/
noncomputable def unitStudent (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) :
    Student m n := solveOut T X r ⟨unitU T X r, unitV T X r, 0⟩

/-- `∑_{j>r} σⱼ(Y)²`: no student with a rank-`≤ r` readout can do better (`floor_le`). -/
noncomputable def floorErr (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) : ℝ :=
  tail (target T X * (target T X)ᵀ) r

/-- Excess guarantee: discarded eigenvalues of the two unit-weighted Gram matrices. -/
noncomputable def excess (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) : ℝ :=
  (√(tail (Xᵀ * unitGram (dU T X r) T.U * X) r) + √(tail (Xᵀ * unitGram (dV T X) T.V * X) r)) ^ 2

/-- **Universal lower bound** for every rank-`≤ r` student. -/
theorem floor_le (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) (t : Student m n)
    (ht : Matrix.rank t.W ≤ r) : floorErr T X r ≤ Err T X t := by
  rw [Err_eq, resid, floorErr, tail, ← frobSq_eq_trace]
  exact eckartYoung _ _ ((rank_mul_le_left _ _).trans ht)

lemma unitStudent_rank (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) :
    (unitStudent T X r).RankLe r :=
  ⟨rank_unitTrunc_le (dU_nonneg T X r) _ _ _, rank_unitTrunc_le (dV_nonneg T X) _ _ _,
    rank_refit_le _ _ _⟩

/-- **All-scale bound**: error of the unit-weighted candidate ≤ universal floor + excess. -/
theorem unit_bound (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) :
    Err T X (unitStudent T X r) ≤ floorErr T X r + excess T X r := by
  set Y := target T X with hY
  set Φ := feat (unitU T X r) (unitV T X r) X with hΦ
  have hK := posSemidef_mul_transpose Y
  set Q := topProj (Y * Yᵀ) r with hQdef
  have hQ : IsProj Q := isProj_topProj hK r
  have hQr : (Q * T.W).rank ≤ r := (rank_mul_le_left _ _).trans
    ((rank_mul_le_left _ _).trans (rank_topPinv_le hK r))
  have h1 : Err T X (unitStudent T X r) ≤ frobSq (Y - Q * T.W * Φ) := by
    rw [unitStudent, solveOut_err]; exact refit_optimal _ _ _ hQr
  have h2 := hQ.frobSq_left (Y - Q * T.W * Φ)
  have e1 : Q * (Y - Q * T.W * Φ) = Q * (T.W * (feat T.U T.V X - Φ)) := by
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_assoc Q T.W,
      ← Matrix.mul_assoc Q Q, hQ.idem]
    rfl
  have e2 : Y - Q * T.W * Φ - Q * (Y - Q * T.W * Φ) = Y - Q * Y := by
    rw [Matrix.mul_sub, Matrix.mul_assoc Q T.W, ← Matrix.mul_assoc Q Q, hQ.idem]; abel
  have h3 : frobSq (Y - Q * Y) = floorErr T X r := by
    rw [hQ.frobSq_sub_left, hQdef, trace_topProj_mul hK]; rfl
  rw [e2, e1, h3] at h2
  have h4 := hQ.frobSq_mul_le' (T.W * (feat T.U T.V X - Φ))
  -- split the feature error into a `V` part and a gate part
  set G := (T.U * X).map g
  set P₁ := G ⊙ (T.V * X - unitV T X r * X) with hP₁
  set P₂ := (G - (unitU T X r * X).map g) ⊙ (unitV T X r * X) with hP₂
  have e3 : feat T.U T.V X - Φ = P₂ + P₁ := by
    ext k i
    simp only [hΦ, feat, hP₁, hP₂, G, Matrix.sub_apply, Matrix.add_apply, hadamard_apply]; ring
  have b1 : frobSq (T.W * P₁) ≤ tail (Xᵀ * unitGram (dV T X) T.V * X) r := by
    refine (frobSq_mul_le_wSq _ _).trans ?_
    rw [← rowTrunc_wSq (dV_nonneg T X)]
    refine sum_le_sum fun k _ => sum_le_sum fun i _ => ?_
    simp only [hP₁, hadamard_apply, mul_pow, dV, G, Matrix.map_apply]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (infl_nonneg _ _)
    exact mul_le_mul_of_nonneg_right
      (le_sup' (fun i => g ((T.U * X) k i) ^ 2) i) (sq_nonneg _)
  have b2 : frobSq (T.W * P₂) ≤ tail (Xᵀ * unitGram (dU T X r) T.U * X) r := by
    refine (frobSq_mul_le_wSq _ _).trans ?_
    rw [← rowTrunc_wSq (dU_nonneg T X r)]
    refine sum_le_sum fun k _ => sum_le_sum fun i _ => ?_
    simp only [hP₂, hadamard_apply, G, Matrix.sub_apply, Matrix.map_apply, dU]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (infl_nonneg _ _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_sup' (fun i => (sat ((T.U * X) k i) * (unitV T X r * X) k i) ^ 2) i) (sq_nonneg _))
    have h5 := abs_g_sub_le_sat ((T.U * X) k i) ((unitU T X r * X) k i)
    have h6 : (g ((T.U * X) k i) - g ((unitU T X r * X) k i)) ^ 2 ≤
        (sat ((T.U * X) k i) * |(T.U * X) k i - (unitU T X r * X) k i|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h5 2
    rw [mul_pow, sq_abs] at h6
    have h7 := mul_le_mul_of_nonneg_right h6 (sq_nonneg ((unitV T X r * X) k i))
    calc _ = (g ((T.U * X) k i) - g ((unitU T X r * X) k i)) ^ 2 * (unitV T X r * X) k i ^ 2 := by
          ring
      _ ≤ _ := h7
      _ = _ := by rw [show unitU T X r = rowTrunc T.U X (unitGram (dU T X r) T.U) r from rfl]; ring
  have h8 : frob (T.W * (feat T.U T.V X - Φ)) ≤ √(tail (Xᵀ * unitGram (dU T X r) T.U * X) r) +
      √(tail (Xᵀ * unitGram (dV T X) T.V * X) r) := by
    rw [e3, Matrix.mul_add]
    exact (frob_add_le _ _).trans (add_le_add (Real.sqrt_le_sqrt b2) (Real.sqrt_le_sqrt b1))
  have h9 : frobSq (T.W * (feat T.U T.V X - Φ)) ≤ excess T X r := by
    rw [← frob_sq]; exact pow_le_pow_left₀ (frob_nonneg _) h8 2
  linarith

/-- If `U` and `V` have rank `≤ r` the excess vanishes, at every activation scale. -/
lemma excess_eq_zero (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) {r : ℕ}
    (hU : Matrix.rank T.U ≤ r) (hV : Matrix.rank T.V ≤ r) : excess T X r = 0 := by
  rw [excess, tail_unitGram_eq_zero (dU_nonneg T X r) _ _ hU,
    tail_unitGram_eq_zero (dV_nonneg T X) _ _ hV]
  simp

/-! ## 11. The final solver -/

/-- Keep the better of two students (both errors are closed-form numbers). -/
noncomputable def better (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (a b : Student m n) :
    Student m n := if Err T X a ≤ Err T X b then a else b

lemma better_err (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (a b : Student m n) :
    Err T X (better T X a b) = min (Err T X a) (Err T X b) := by
  unfold better; split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_not_ge h)).symm

lemma better_rank (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) {a b : Student m n} {r : ℕ}
    (ha : a.RankLe r) (hb : b.RankLe r) : (better T X a b).RankLe r := by
  unfold better; split_ifs <;> assumption

/-- The tensor-based joint student of Part I. -/
noncomputable def tensorStudent (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) :
    Student m n := ⟨jointU T.U T.V T.W X r, jointV T.U T.V T.W X r, jointW T.U T.V T.W X r⟩

/-- The closed-form sequential baseline. -/
noncomputable def seqStudent (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) :
    Student m n := ⟨seqTrunc T.U X r, seqTrunc T.V X r, seqW T.U T.V T.W X r⟩

/-- **Final solver.** Polish the baseline `b` one is asked to beat, the tensor student and the
unit-weighted student, once each, and keep the best.  A fixed, loop-free sequence of
eigendecompositions and linear solves. -/
noncomputable def solver (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ)
    (b : Student m n) : Student m n :=
  better T X (polish T X r b)
    (better T X (polish T X r (tensorStudent T X r)) (polish T X r (unitStudent T X r)))

/-- `b` is an output of the sequential method. -/
def IsSeq (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) (b : Student m n) : Prop :=
  IsSeqBaseline T.U T.V T.W X r b.U b.V b.W

lemma IsSeq.rank {T : Student m n} {X : Matrix (Fin n) (Fin N) ℝ} {r : ℕ} {b : Student m n}
    (h : IsSeq T X r b) : b.RankLe r := ⟨h.rankU, h.rankV, h.rankW⟩

lemma tensorStudent_rank (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) :
    (tensorStudent T X r).RankLe r :=
  ⟨rank_jointU_le _ _ _ _ _, rank_jointV_le _ _ _ _ _, rank_jointW_le _ _ _ _ _⟩

theorem solver_rank (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) (b : Student m n)
    (hb : b.RankLe r) : (solver T X r b).RankLe r :=
  better_rank T X (polish_rank T X r b hb) (better_rank T X
    (polish_rank T X r _ (tensorStudent_rank T X r)) (polish_rank T X r _ (unitStudent_rank T X r)))

lemma solver_err (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) (b : Student m n) :
    Err T X (solver T X r b) = min (Err T X (polish T X r b))
      (min (Err T X (polish T X r (tensorStudent T X r)))
        (Err T X (polish T X r (unitStudent T X r)))) := by
  rw [solver, better_err, better_err]

/-- Never worse than the starting student. -/
theorem solver_le (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) (b : Student m n)
    (hb : Matrix.rank b.W ≤ r) : Err T X (solver T X r b) ≤ Err T X b := by
  rw [solver_err]; exact (min_le_left _ _).trans (polish_le T X r b hb)

theorem solver_le_tensor (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ)
    (b : Student m n) : Err T X (solver T X r b) ≤ Err T X (tensorStudent T X r) := by
  rw [solver_err]
  exact (min_le_right _ _).trans ((min_le_left _ _).trans
    (polish_le T X r _ (tensorStudent_rank T X r).2.2))

theorem solver_le_unit (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ)
    (b : Student m n) : Err T X (solver T X r b) ≤ Err T X (unitStudent T X r) := by
  rw [solver_err]
  exact (min_le_right _ _).trans ((min_le_right _ _).trans
    (polish_le T X r _ (unitStudent_rank T X r).2.2))

/-- Exact strictness criterion against any sequential baseline. -/
theorem solver_lt_iff (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) (b : Student m n)
    (hb : IsSeq T X r b) : Err T X (solver T X r b) < Err T X b ↔
      gradRow T X b ≠ 0 ∨ gradCol T X b ≠ 0 ∨
      Err T X (polish T X r (tensorStudent T X r)) < Err T X b ∨
      Err T X (polish T X r (unitStudent T X r)) < Err T X b := by
  rw [solver_err, min_lt_iff, min_lt_iff, polish_lt_iff T X r b hb.rankW hb.error, or_assoc]

/-- Additive optimality guarantee, at every activation scale. -/
theorem solver_near_optimal (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ)
    (b t : Student m n) (ht : Matrix.rank t.W ≤ r) :
    Err T X (solver T X r b) ≤ Err T X t + excess T X r := by
  linarith [solver_le_unit T X r b, unit_bound T X r, floor_le T X r t ht]

/-! ## 12. The floor is attained when the hidden width covers the ensemble (`N ≤ m`) -/

/-- `(1 + t a)^(-1/2)`. -/
noncomputable def vv (t a : ℝ) : ℝ := (√(1 + t * a))⁻¹

lemma hasDerivAt_sqrt_lin {t a : ℝ} (h : 0 < 1 + t * a) :
    HasDerivAt (fun t : ℝ => √(1 + t * a)) (a / (2 * √(1 + t * a))) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + t * a) a t := by
    simpa using ((hasDerivAt_id t).mul_const a).const_add 1
  exact h1.sqrt h.ne'

/-- Derivative of the ratio `√(1+tL)/√(1+ta)`. -/
lemma hasDerivAt_ratio {t a L : ℝ} (ha : 0 < 1 + t * a) (hL : 0 < 1 + t * L) :
    HasDerivAt (fun t : ℝ => √(1 + t * L) * vv t a)
      ((L - a) * vv t a ^ 3 / (2 * √(1 + t * L))) t := by
  have h1 := (hasDerivAt_sqrt_lin hL).mul ((hasDerivAt_sqrt_lin ha).inv (Real.sqrt_pos.2 ha).ne')
  refine h1.congr_deriv ?_
  have p1 := (Real.sqrt_pos.2 ha).ne'
  have p2 := (Real.sqrt_pos.2 hL).ne'
  have q1 := Real.sq_sqrt ha.le
  have q2 := Real.sq_sqrt hL.le
  simp only [vv, Pi.inv_apply]
  set A := √(1 + t * a)
  set S := √(1 + t * L)
  have e : L * A ^ 2 - S ^ 2 * a = L - a := by rw [q1, q2]; ring
  rw [← e]
  field_simp
  ring

/-- **Independence** (Rolle induction): `M` functions `t ↦ (1+t aⱼ)^(-n/2)` with distinct `aⱼ > 0`
have no nontrivial combination vanishing at `M` distinct positive points. -/
lemma indep : ∀ (M n : ℕ), 1 ≤ n → ∀ (a d s : Fin M → ℝ), (∀ j, 0 < a j) →
    Function.Injective a → (∀ k, 0 < s k) → StrictMono s →
    (∀ k, ∑ j, d j * vv (s k) (a j) ^ n = 0) → ∀ j, d j = 0 := by
  intro M
  induction M with
  | zero => intro n _ a d s _ _ _ _ _ j; exact j.elim0
  | succ M ih =>
    intro n hn a d s ha hinj hs hmono hzero
    set L := a (Fin.last M) with hLdef
    have hL : 0 < L := ha _
    have pos : ∀ {t : ℝ}, 0 < t → ∀ j, 0 < 1 + t * a j := fun ht j => by
      have := mul_pos ht (ha j); linarith
    let h : ℝ → ℝ := fun t => ∑ j, d j * (√(1 + t * L) * vv t (a j)) ^ n
    let h' : ℝ → ℝ := fun t => ∑ j, d j * (n * (√(1 + t * L) * vv t (a j)) ^ (n - 1) *
      ((L - a j) * vv t (a j) ^ 3 / (2 * √(1 + t * L))))
    have hder : ∀ t, 0 < t → HasDerivAt h (h' t) t := by
      intro t ht
      refine HasDerivAt.fun_sum fun j _ => ?_
      exact ((hasDerivAt_ratio (pos ht j) (pos ht (Fin.last M))).pow n).const_mul (d j)
    have hh0 : ∀ k, h (s k) = 0 := by
      intro k
      have : h (s k) = √(1 + s k * L) ^ n * ∑ j, d j * vv (s k) (a j) ^ n := by
        simp only [h, mul_sum, mul_pow]; exact sum_congr rfl fun j _ => by ring
      rw [this, hzero k, mul_zero]
    have hroll : ∀ k : Fin M, ∃ c ∈ Set.Ioo (s k.castSucc) (s k.succ), h' c = 0 := by
      intro k
      have hlt : s k.castSucc < s k.succ := hmono (Fin.castSucc_lt_succ)
      refine exists_hasDerivAt_eq_zero (f := h) hlt ?_ (by rw [hh0, hh0]) ?_
      · intro x hx
        exact (hder x ((hs _).trans_le hx.1)).continuousAt.continuousWithinAt
      · intro x hx; exact hder x ((hs _).trans hx.1)
    choose c hc hc0 using hroll
    have hcpos : ∀ k, 0 < c k := fun k => (hs _).trans (hc k).1
    have hcmono : StrictMono c := by
      intro k k' hkk
      have h1 : s k.succ ≤ s k'.castSucc := hmono.monotone (by
        rw [Fin.le_def]; simpa using hkk)
      exact ((hc k).2.trans_le h1).trans (hc k').1
    have hprop : ∀ t, 0 < t → h' t = (n * √(1 + t * L) ^ (n - 1) / (2 * √(1 + t * L))) *
        ∑ j, d j * (L - a j) * vv t (a j) ^ (n + 2) := by
      intro t _
      simp only [h', mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have : vv t (a j) ^ (n + 2) = vv t (a j) ^ (n - 1) * vv t (a j) ^ 3 := by
        rw [← pow_add]; congr 1; omega
      rw [this, mul_pow]; ring
    have hred : ∀ k, ∑ j : Fin M, d j.castSucc * (L - a j.castSucc) *
        vv (c k) (a j.castSucc) ^ (n + 2) = 0 := by
      intro k
      have h1 := hc0 k
      rw [hprop _ (hcpos k), mul_eq_zero] at h1
      have hS := Real.sqrt_pos.2 (pos (hcpos k) (Fin.last M))
      have hne : (n * √(1 + c k * L) ^ (n - 1) / (2 * √(1 + c k * L)) : ℝ) ≠ 0 := by
        have : (0:ℝ) < n := by exact_mod_cast hn
        have hS' : 0 < √(1 + c k * L) := hS
        positivity
      have h2 := h1.resolve_left hne
      rw [Fin.sum_univ_castSucc] at h2
      simpa [← hLdef] using h2
    have h3 := ih (n + 2) (by omega) (fun j => a j.castSucc)
      (fun j => d j.castSucc * (L - a j.castSucc)) c (fun j => ha _)
      (fun i j hij => Fin.castSucc_injective _ (hinj hij)) hcpos hcmono hred
    have h4 : ∀ j : Fin M, d j.castSucc = 0 := by
      intro j
      refine (mul_eq_zero.1 (h3 j)).resolve_right (sub_ne_zero.2 fun he => ?_)
      exact (Fin.castSucc_lt_last j).ne (hinj he.symm)
    have h5 : d (Fin.last M) = 0 := by
      have h6 := hzero 0
      rw [Fin.sum_univ_castSucc] at h6
      simp only [h4, zero_mul, sum_const_zero, zero_add] at h6
      refine (mul_eq_zero.1 h6).resolve_right (pow_ne_zero _ (inv_ne_zero ?_))
      exact (Real.sqrt_pos.2 (pos (hs 0) (Fin.last M))).ne'
    intro j
    exact Fin.lastCases h5 h4 j

/-- Dilated gate features interpolate arbitrary values at distinct positive points. -/
lemma interp_core (M : ℕ) (τ y : Fin M → ℝ) (hτ : ∀ j, 0 < τ j) (hinj : Function.Injective τ) :
    ∃ c : Fin M → ℝ, ∀ j, ∑ k : Fin M, c k * (((k:ℕ):ℝ) + 1) * τ j *
      vv ((((k:ℕ):ℝ) + 1) ^ 2) (τ j) = y j := by
  let A : Matrix (Fin M) (Fin M) ℝ :=
    of fun k j => (((k:ℕ):ℝ) + 1) * τ j * vv ((((k:ℕ):ℝ) + 1) ^ 2) (τ j)
  have hdet : A.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hAv⟩ := exists_mulVec_eq_zero_iff.2 h0
    refine hv (funext fun j => ?_)
    have hz : ∀ k : Fin M, ∑ j, (v j * τ j) * vv ((((k:ℕ):ℝ) + 1) ^ 2) (τ j) ^ 1 = 0 := by
      intro k
      have h1 := congrFun hAv k
      have hk : (((k:ℕ):ℝ) + 1) ≠ 0 := by positivity
      have h2 : (((k:ℕ):ℝ) + 1) * ∑ j, (v j * τ j) * vv ((((k:ℕ):ℝ) + 1) ^ 2) (τ j) ^ 1 = 0 := by
        rw [mul_sum, ← Pi.zero_apply (M := fun _ : Fin M => ℝ) k, ← h1]
        simp only [mulVec, dotProduct, A, of_apply]
        exact sum_congr rfl fun j _ => by ring
      exact (mul_eq_zero.1 h2).resolve_left hk
    have h3 := indep M 1 le_rfl τ (fun j => v j * τ j) (fun k => (((k:ℕ):ℝ) + 1) ^ 2) hτ hinj
      (fun k => by positivity) (fun k k' hkk => by
        have : ((k:ℕ):ℝ) < ((k':ℕ):ℝ) := by exact_mod_cast hkk
        have h0 : (0:ℝ) ≤ ((k:ℕ):ℝ) := Nat.cast_nonneg _
        change (((k:ℕ):ℝ) + 1) ^ 2 < (((k':ℕ):ℝ) + 1) ^ 2
        nlinarith) hz j
    exact (mul_eq_zero.1 h3).resolve_right (hτ j).ne'
  refine ⟨y ᵥ* A⁻¹, fun j => ?_⟩
  have h1 : (y ᵥ* A⁻¹) ᵥ* A = y := by
    rw [vecMul_vecMul, nonsing_inv_mul A (isUnit_iff_ne_zero.2 hdet), vecMul_one]
  have h2 := congrFun h1 j
  rw [← h2]
  simp only [vecMul, dotProduct, A, of_apply]
  exact sum_congr rfl fun k _ => by ring

lemma g_mul_self (p α : ℝ) : g (p * α) * α = p * α ^ 2 * vv (p ^ 2) (α ^ 2) := by
  unfold g vv; rw [mul_pow, div_eq_mul_inv]; ring

lemma interp_ensemble {m N : ℕ} (hN : N ≤ m) (α y : Fin N → ℝ) (h0 : ∀ i, α i = 0 → y i = 0)
    (h1 : ∀ i j, α i ^ 2 = α j ^ 2 → y i = y j) :
    ∃ c : Fin m → ℝ, ∀ i, ∑ k : Fin m, c k * (g ((((k:ℕ):ℝ) + 1) * α i) * α i) = y i := by
  classical
  set S : Finset ℝ := (univ.image fun i => α i ^ 2).filter (· ≠ 0) with hS
  have hcard : S.card ≤ m := by
    refine (card_filter_le _ _).trans (card_image_le.trans ?_); simpa using hN
  have hmem : ∀ t ∈ S, ∃ i, α i ^ 2 = t := fun t ht => by
    simpa using (mem_filter.1 ht).1
  let e := S.equivFin.symm
  choose f hf using fun j : Fin S.card => hmem (e j).1 (e j).2
  obtain ⟨c, hc⟩ := interp_core S.card (fun j => (e j).1) (fun j => y (f j))
    (fun j => lt_of_le_of_ne (by rw [← hf j]; positivity) (Ne.symm (mem_filter.1 (e j).2).2))
    (Subtype.val_injective.comp e.injective)
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hcard
  subst hq
  refine ⟨Fin.append c (fun _ => 0), fun i => ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, zero_mul, sum_const_zero, add_zero,
    Fin.val_castAdd]
  by_cases hi : α i = 0
  · simp [hi, h0 i hi]
  · have hiS : α i ^ 2 ∈ S := mem_filter.2 ⟨mem_image_of_mem _ (mem_univ i), pow_ne_zero 2 hi⟩
    have hj := hc (e.symm ⟨_, hiS⟩)
    have hfe := hf (e.symm ⟨_, hiS⟩)
    simp only [Equiv.apply_symm_apply] at hj hfe
    rw [h1 i _ hfe.symm, ← hj]
    refine sum_congr rfl fun k _ => ?_
    rw [g_mul_self]; ring

/-- A direction `a` separates the data if `a·x` determines each sample up to sign. -/
def Separates (a : Fin n → ℝ) (X : Matrix (Fin n) (Fin N) ℝ) : Prop :=
  (∀ i, a ⬝ᵥ (fun p => X p i) = 0 → ∀ p, X p i = 0) ∧
  ∀ i j, (a ⬝ᵥ fun p => X p i) ^ 2 = (a ⬝ᵥ fun p => X p j) ^ 2 →
    (∀ p, X p i = X p j) ∨ ∀ p, X p i = -X p j

lemma exists_nonorth (S : Finset (Fin n → ℝ)) (hS : ∀ v ∈ S, v ≠ 0) :
    ∃ a : Fin n → ℝ, ∀ v ∈ S, a ⬝ᵥ v ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert v S _ ih =>
    obtain ⟨a, ha⟩ := ih fun w hw => hS w (mem_insert_of_mem hw)
    have hvv : v ⬝ᵥ v ≠ 0 := fun h => hS v (mem_insert_self _ _) (dotProduct_self_eq_zero.1 h)
    obtain ⟨ε, hε⟩ := Infinite.exists_notMem_finset
      ((insert v S).image fun w => -(a ⬝ᵥ w) / (v ⬝ᵥ w))
    refine ⟨a + ε • v, fun w hw h0 => ?_⟩
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul] at h0
    by_cases hvw : v ⬝ᵥ w = 0
    · rw [hvw, mul_zero, add_zero] at h0
      rcases mem_insert.1 hw with rfl | hw'
      · exact hvv hvw
      · exact ha w hw' h0
    · refine hε (mem_image.2 ⟨w, hw, ?_⟩)
      rw [div_eq_iff hvw]; linarith

/-- Every data set has a separating direction (all but finitely many hyperplanes work). -/
lemma exists_separates (X : Matrix (Fin n) (Fin N) ℝ) : ∃ a, Separates a X := by
  classical
  let x : Fin N → Fin n → ℝ := fun i p => X p i
  obtain ⟨a, ha⟩ := exists_nonorth
    (((univ.image x) ∪ (univ.image fun q : Fin N × Fin N => x q.1 - x q.2) ∪
      (univ.image fun q : Fin N × Fin N => x q.1 + x q.2)).filter (· ≠ 0))
    (fun v hv => (mem_filter.1 hv).2)
  refine ⟨a, fun i h0 p => ?_, fun i j h => ?_⟩
  · by_contra hp
    refine ha (x i) (mem_filter.2 ⟨?_, fun h => hp (congrFun h p)⟩) h0
    exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
    · left; by_contra hp
      refine ha (x i - x j) (mem_filter.2 ⟨?_, fun h' => hp fun p => ?_⟩) ?_
      · exact mem_union_left _ (mem_union_right _ (mem_image.2 ⟨(i, j), mem_univ _, rfl⟩))
      · exact sub_eq_zero.1 (congrFun h' p)
      · rw [dotProduct_sub, sub_eq_zero]; exact h
    · right; by_contra hp
      refine ha (x i + x j) (mem_filter.2 ⟨?_, fun h' => hp fun p => ?_⟩) ?_
      · exact mem_union_right _ (mem_image.2 ⟨(i, j), mem_univ _, rfl⟩)
      · exact eq_neg_of_add_eq_zero_left (congrFun h' p)
      · rw [dotProduct_add]; change a ⬝ᵥ (fun p => X p i) + a ⬝ᵥ (fun p => X p j) = 0
        rw [h]; ring

/-- Rank-one student with dilated rows: `Ũ = (1,2,…,m)ᵀ aᵀ`, `Ṽ = (1,…,1)ᵀ aᵀ`, optimal readout. -/
noncomputable def dilStudent (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ)
    (a : Fin n → ℝ) : Student m n :=
  solveOut T X r ⟨vecMulVec (fun k => ((k:ℕ):ℝ) + 1) a, vecMulVec (fun _ => 1) a, 0⟩

lemma dilStudent_rank (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) {r : ℕ} (hr : 1 ≤ r)
    (a : Fin n → ℝ) : (dilStudent T X r a).RankLe r :=
  ⟨(rank_vecMulVec_le _ _).trans hr, (rank_vecMulVec_le _ _).trans hr, rank_refit_le _ _ _⟩

lemma g_neg (t : ℝ) : g (-t) = -g t := by simp [g, neg_div]

/-- **Exact global optimum** when `N ≤ m`: the floor is attained in closed form. -/
theorem dilStudent_optimal (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ)
    (hN : N ≤ m) {a : Fin n → ℝ} (ha : Separates a X) :
    Err T X (dilStudent T X r a) = floorErr T X r := by
  set Y := target T X with hY
  set Φ := feat (vecMulVec (fun k : Fin m => ((k:ℕ):ℝ) + 1) a) (vecMulVec (fun _ => 1) a) X with hΦ
  have hrow : ∀ b, ∃ c : Fin m → ℝ, ∀ i, ∑ k, c k * Φ k i = Y b i := by
    intro b
    have hYb : ∀ i, Y b i = ∑ k, T.W b k * (g (∑ p, T.U k p * X p i) * ∑ p, T.V k p * X p i) := by
      intro i; rfl
    obtain ⟨c, hc⟩ := interp_ensemble hN (fun i => a ⬝ᵥ fun p => X p i) (Y b)
      (fun i h0 => by rw [hYb]; simp [ha.1 i h0])
      (fun i j h => by
        rw [hYb, hYb]
        rcases ha.2 i j h with h | h
        · simp only [h]
        · simp only [h, mul_neg, sum_neg_distrib, g_neg, neg_mul, neg_neg])
    refine ⟨c, fun i => ?_⟩
    rw [← hc i]
    refine sum_congr rfl fun k _ => ?_
    congr 1
    simp only [hΦ, feat, hadamard_apply, Matrix.map_apply, Matrix.mul_apply, vecMulVec_apply,
      dotProduct, mul_assoc, ← mul_sum, one_mul]
  choose C hC using hrow
  have hCΦ : (of C : Matrix (Fin n) (Fin m) ℝ) * Φ = Y := by
    ext b i; rw [Matrix.mul_apply]; exact hC b i
  obtain ⟨P, -, hP, -, hG⟩ := refit_core Y Φ
  have hYP : Y * P = Y := by rw [← hCΦ, Matrix.mul_assoc, hP]
  rw [hYP] at hG
  rw [dilStudent, solveOut_err, floorErr, tail, ← frobSq_eq_trace, captured, ← hY, ← hΦ, hG]

/-! ## 13. One witness for every activation scale -/

/-- Teacher `U = V = diag(2,1)`, `W = diag(1/20,1)`. -/
noncomputable def wT : Student 2 2 := ⟨wU, wV, wW⟩

/-- Data `X = s·I`. -/
def wXs (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![s, 0; 0, s]

lemma g_pos {t : ℝ} (ht : 0 < t) : 0 < g t := div_pos ht (sqrt_pos' t)

lemma g_two_mul_le {s : ℝ} (hs : 0 < s) : g (2 * s) ≤ 2 * g s := by
  unfold g
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_left (by positivity) (sqrt_pos' s) (Real.sqrt_le_sqrt ?_)
  nlinarith [sq_nonneg s]

lemma seq_kills_s {s : ℝ} (hs : 0 < s) {Us : Matrix (Fin 2) (Fin 2) ℝ} (hr : Us.rank ≤ 1)
    (hb : ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.rank ≤ 1 →
      frobSq ((wU - Us) * wXs s) ≤ frobSq ((wU - A) * wXs s)) (k : Fin 2) :
    (Us * wXs s) k 1 = 0 := by
  have hA : (!![2, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).rank ≤ 1 := by
    have : (!![2, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = vecMulVec ![2, 0] ![1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply]
    rw [this]; exact rank_vecMulVec_le _ _
  have h1 := hb _ hA
  have h2 : frobSq ((wU - !![2, 0; 0, 0]) * wXs s) = s ^ 2 := by
    simp [frobSq, wU, wXs, Matrix.mul_apply, Fin.sum_univ_two]
  have hdet : (Us * wXs s).det = 0 := by
    by_contra hne
    have h3 := rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hne))
    have h4 := (rank_mul_le_left Us (wXs s)).trans hr
    simp at h3; omega
  have h5 : wU * wXs s = !![2 * s, 0; 0, s] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [wU, wXs, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h2, Matrix.sub_mul, h5] at h1
  rw [det_fin_two] at hdet
  simp only [frobSq, Fin.sum_univ_two, Matrix.sub_apply, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val_fin_one] at h1
  generalize (Us * wXs s) 0 0 = a at *
  generalize h01 : (Us * wXs s) 0 1 = b at *
  generalize (Us * wXs s) 1 0 = c at *
  generalize h11 : (Us * wXs s) 1 1 = d at *
  have hd1 : s * d ≤ 0 := by nlinarith [sq_nonneg (a + d - 2 * s), sq_nonneg (b - c)]
  have hd : d ≤ 0 := by by_contra h; push Not at h; nlinarith [mul_pos hs h]
  have hd' : 0 ≤ d := by
    by_contra h; push Not at h
    nlinarith [sq_nonneg (2 * s - a), sq_nonneg b, sq_nonneg c, mul_pos hs (neg_pos.2 h),
      sq_nonneg d]
  have hd0 : d = 0 := le_antisymm hd hd'
  have hb0 : b = 0 := by
    have : b ^ 2 ≤ 0 := by subst hd0; nlinarith [sq_nonneg (2 * s - a), sq_nonneg c]
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg b))
  fin_cases k
  · exact h01.trans hb0
  · exact h11.trans hd0

lemma witness_seq_lower_s {s : ℝ} (hs : 0 < s) {b : Student 2 2} (h : IsSeq wT (wXs s) 1 b) :
    (s * g s) ^ 2 ≤ Err wT (wXs s) b := by
  have hk := seq_kills_s hs h.rankU h.bestU
  have hz : (b.W * feat b.U b.V (wXs s)) 1 1 = 0 := by
    rw [Matrix.mul_apply]
    exact sum_eq_zero fun k _ => by simp [feat, hk k]
  have hy : target wT (wXs s) 1 1 = s * g s := by
    simp [target, wT, Matrix.mul_apply, feat, Fin.sum_univ_two, wW, wU, wV, wXs, mul_comm]
  rw [Err_eq, ← hy]
  calc target wT (wXs s) 1 1 ^ 2 = resid wT (wXs s) b 1 1 ^ 2 := by
        rw [resid, Matrix.sub_apply, hz, sub_zero]
    _ ≤ _ := entry_sq_le _ 1 1

lemma trace_topProj_le {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ}
    (hK : K.PosSemidef) (r : ℕ) : trace (topProj K r) ≤ r := by
  obtain ⟨V, l, hV, -, hKV, hp, -⟩ := spectral_data hK
  rw [topProj_eq hV hKV (hp r), trace_conj hV]
  have h1 : ∑ i, (if i ∈ topSet ι r ∧ l i ≠ 0 then (1:ℝ) else 0) ≤
      ∑ i, (if i ∈ topSet ι r then (1:ℝ) else 0) :=
    sum_le_sum fun i _ => by
      by_cases h1 : i ∈ topSet ι r <;> by_cases h2 : l i = 0 <;> simp [h1, h2]
  refine h1.trans ?_
  simp only [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast card_topSet_le r

/-- A `2×2` diagonal Gram with larger second entry: the leading projection kills coordinate `0`. -/
lemma topProj_kills {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosSemidef) (h01 : K 0 1 = 0)
    (h10 : K 1 0 = 0) (hlt : K 0 0 < K 1 1) (hpos : 0 ≤ K 1 1) (j : Fin 2) :
    topProj K 1 0 j = 0 := by
  have h1 := kyFan hK isProj_e2 trace_e2
  rw [← trace_topProj_mul hK] at h1
  have h2 := trace_topProj_le hK 1
  obtain ⟨hs, hi⟩ := isProj_topProj hK 1
  generalize topProj K 1 = P at *
  have h3 := congrFun (congrFun hi 0) 0
  have h4 : P 1 0 = P 0 1 := congrFun (congrFun hs 0) 1
  simp only [trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_two, e2, of_apply, cons_val',
    cons_val_zero, cons_val_one, cons_val_fin_one, h01, h10, h4] at h1 h2 h3
  push_cast at h2
  have h5 : 0 ≤ P 0 0 := by nlinarith [sq_nonneg (P 0 0), sq_nonneg (P 0 1)]
  have h6 : P 0 0 = 0 := by
    refine le_antisymm ?_ h5
    by_contra h; push Not at h
    nlinarith [mul_pos h (sub_pos.2 hlt), mul_le_mul_of_nonneg_right h2 hpos]
  have h7 : P 0 1 = 0 := by
    have : P 0 1 ^ 2 = 0 := by nlinarith
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  fin_cases j
  · exact h6
  · exact h7

lemma infl_w0 : infl wW 0 = 1 / 400 := by
  norm_num [infl, Fin.sum_univ_two, wW, Matrix.mul_apply]

lemma infl_w1 : infl wW 1 = 1 := by
  norm_num [infl, Fin.sum_univ_two, wW, Matrix.mul_apply]

/-- Entries of the unit-weighted Gram matrix for `diag(2,1)` on `s·I`. -/
lemma unitGram_w (d : Fin 2 → ℝ) (s : ℝ) :
    (wXs s)ᵀ * unitGram d wU * wXs s = !![d 0 * (2 * s) ^ 2, 0; 0, d 1 * s ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unitGram, wXs, wU, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply] <;> ring

lemma tail_unit_w {d : Fin 2 → ℝ} (hd : ∀ k, 0 ≤ d k) (s : ℝ) :
    tail ((wXs s)ᵀ * unitGram d wU * wXs s) 1 ≤ d 0 * (2 * s) ^ 2 := by
  have hK : ((wXs s)ᵀ * unitGram d wU * wXs s).PosSemidef := by
    rw [unitGram_eq hd]; exact posSemidef_transpose_mul _
  refine (tail_le hK isProj_e2 trace_e2).trans (le_of_eq ?_)
  rw [unitGram_w]
  simp [trace, Matrix.mul_apply, Fin.sum_univ_two, e2]

/-- On the witness the all-scale guarantee is below every baseline's error, for **every** `s > 0`. -/
theorem witness_all_scales {s : ℝ} (hs : 0 < s) {b : Student 2 2} (h : IsSeq wT (wXs s) 1 b) :
    floorErr wT (wXs s) 1 + excess wT (wXs s) 1 < Err wT (wXs s) b := by
  have hg := g_pos hs
  have hg2 := g_pos (show 0 < 2 * s by linarith)
  set p := (2 * s * g (2 * s) / 20) ^ 2 with hp
  have hq0 : 0 < (s * g s) ^ 2 := by positivity
  have hpq : p ≤ (s * g s) ^ 2 / 25 := by
    have h1 : 2 * s * g (2 * s) / 20 ≤ s * g s / 5 := by
      nlinarith [mul_le_mul_of_nonneg_left (g_two_mul_le hs) hs.le]
    calc p ≤ (s * g s / 5) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = _ := by ring
  have hUX : ∀ k i, (wU * wXs s) k i = !![2 * s, 0; 0, s] k i := fun k i => by
    fin_cases i <;> fin_cases k <;> simp [wU, wXs, Matrix.mul_apply, Fin.sum_univ_two]
  -- floor
  have hfl : floorErr wT (wXs s) 1 ≤ p := by
    refine (tail_le (posSemidef_mul_transpose _) isProj_e2 trace_e2).trans (le_of_eq ?_)
    have hY : target wT (wXs s) = !![2 * s * g (2 * s) / 20, 0; 0, s * g s] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [target, wT, feat, wW, wU, wV, wXs, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [hY]
    simp only [trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_two, transpose_apply, e2, hp,
      of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    ring
  -- truncation of `V`
  have hdV0 : dV wT (wXs s) 0 * (2 * s) ^ 2 ≤ p := by
    have h1 : ⨆ i, g ((wU * wXs s) 0 i) ^ 2 ≤ g (2 * s) ^ 2 := ciSup_le fun i => by
      rw [hUX]; fin_cases i
      · simp
      · simp; positivity
    have h2 : dV wT (wXs s) 0 ≤ 1 / 400 * g (2 * s) ^ 2 := by
      change infl wW 0 * _ ≤ _
      rw [infl_w0]; exact mul_le_mul_of_nonneg_left h1 (by norm_num)
    calc _ ≤ 1 / 400 * g (2 * s) ^ 2 * (2 * s) ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = p := by rw [hp]; ring
  have hdV1 : (s * g s) ^ 2 ≤ dV wT (wXs s) 1 * s ^ 2 := by
    have h1 : g s ^ 2 ≤ ⨆ i, g ((wU * wXs s) 1 i) ^ 2 := by
      have := le_sup' (fun i => g ((wU * wXs s) 1 i) ^ 2) 1
      simpa [hUX] using this
    have h2 : g s ^ 2 ≤ dV wT (wXs s) 1 := by
      change _ ≤ infl wW 1 * _
      rw [infl_w1, one_mul]; exact h1
    calc _ = g s ^ 2 * s ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have htV : tail ((wXs s)ᵀ * unitGram (dV wT (wXs s)) wT.V * wXs s) 1 ≤ p :=
    (tail_unit_w (dV_nonneg wT (wXs s)) s).trans hdV0
  have hkill : ∀ i, (unitV wT (wXs s) 1 * wXs s) 0 i = 0 := by
    intro i
    have hK : ((wXs s)ᵀ * unitGram (dV wT (wXs s)) wV * wXs s).PosSemidef := by
      rw [unitGram_eq (dV_nonneg wT (wXs s))]; exact posSemidef_transpose_mul _
    have hKe : (wXs s)ᵀ * unitGram (dV wT (wXs s)) wV * wXs s =
        !![dV wT (wXs s) 0 * (2 * s) ^ 2, 0; 0, dV wT (wXs s) 1 * s ^ 2] := unitGram_w _ _
    have h1 : ∀ j, topProj ((wXs s)ᵀ * unitGram (dV wT (wXs s)) wV * wXs s) 1 0 j = 0 := by
      refine topProj_kills hK ?_ ?_ ?_ ?_ <;> rw [hKe]
      · simp
      · simp
      · change dV wT (wXs s) 0 * (2 * s) ^ 2 < dV wT (wXs s) 1 * s ^ 2; linarith
      · change 0 ≤ dV wT (wXs s) 1 * s ^ 2; linarith
    change (rowTrunc wV (wXs s) (unitGram (dV wT (wXs s)) wV) 1 * wXs s) 0 i = 0
    rw [rowTrunc_mul, Matrix.mul_apply, Fin.sum_univ_two, h1]
    have h2 : (wV * wXs s) 0 1 = 0 := (hUX 0 1).trans (by simp)
    rw [h2]; ring
  -- truncation of `U`
  have hdU0 : dU wT (wXs s) 1 0 = 0 := by
    unfold dU; simp [hkill]
  have htU : tail ((wXs s)ᵀ * unitGram (dU wT (wXs s) 1) wT.U * wXs s) 1 ≤ 0 := by
    have := tail_unit_w (dU_nonneg wT (wXs s) 1) s
    rwa [hdU0, zero_mul] at this
  have hex : excess wT (wXs s) 1 ≤ p := by
    unfold excess
    rw [Real.sqrt_eq_zero_of_nonpos htU, zero_add]
    calc _ ≤ √p ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt htV) 2
      _ = p := Real.sq_sqrt (sq_nonneg _)
  linarith [witness_seq_lower_s hs h]

/-! ## 14. Main theorem of Part II -/

/-- **Main theorem.**  For every teacher `T`, data `X`, rank `r`:

1. (*never loses*) against every output `b` of the sequential method, the solver has rank `≤ r` and
   error `≤` that of `b`; it is strictly smaller iff `b` is not critical in `Ṽ`, or one of the two
   polished joint candidates is better;
2. (*every scale*) error `≤ floorErr + excess`, with no Taylor remainder;
3. (*versus the global optimum*) `floorErr` bounds every rank-`≤ r` student from below, so the solver
   is within `excess` of the optimum, and is a global minimiser whenever `U`, `V` have rank `≤ r`;
4. if `N ≤ m` and `1 ≤ r`, the floor is attained by an explicit rank-`≤ r` student;
5. on one fixed invertible teacher with `X = s·I`, the all-scale guarantee is strictly below every
   baseline's error for **every** `s > 0`. -/
theorem joint_lowrank_strong :
    (∀ (m n N r : ℕ) (T : Student m n) (X : Matrix (Fin n) (Fin N) ℝ),
      IsSeq T X r (seqStudent T X r) ∧
      (∀ b, IsSeq T X r b →
        (solver T X r b).RankLe r ∧
        Err T X (solver T X r b) ≤ Err T X b ∧
        (Err T X (solver T X r b) < Err T X b ↔
          gradRow T X b ≠ 0 ∨ gradCol T X b ≠ 0 ∨
          Err T X (polish T X r (tensorStudent T X r)) < Err T X b ∨
          Err T X (polish T X r (unitStudent T X r)) < Err T X b) ∧
        Err T X (solver T X r b) ≤ floorErr T X r + excess T X r ∧
        (∀ t : Student m n, t.RankLe r →
          floorErr T X r ≤ Err T X t ∧ Err T X (solver T X r b) ≤ Err T X t + excess T X r) ∧
        (Matrix.rank T.U ≤ r → Matrix.rank T.V ≤ r →
          Err T X (solver T X r b) = floorErr T X r)) ∧
      (N ≤ m → 1 ≤ r → ∃ a, (dilStudent T X r a).RankLe r ∧
        Err T X (dilStudent T X r a) = floorErr T X r)) ∧
    (wT.U.det ≠ 0 ∧ wT.V.det ≠ 0 ∧ wT.W.det ≠ 0 ∧
      ∀ s : ℝ, 0 < s → (wXs s).det ≠ 0 ∧ ∀ b, IsSeq wT (wXs s) 1 b →
        floorErr wT (wXs s) 1 + excess wT (wXs s) 1 < Err wT (wXs s) b ∧
        Err wT (wXs s) (solver wT (wXs s) 1 b) < Err wT (wXs s) b) := by
  refine ⟨fun m n N r T X => ⟨seq_isSeqBaseline T.U T.V T.W X r, fun b hb => ?_, fun hN hr => ?_⟩,
    ?_, ?_, ?_, fun s hs => ⟨?_, fun b hb => ⟨witness_all_scales hs hb, ?_⟩⟩⟩
  · have hu := (solver_le_unit T X r b).trans (unit_bound T X r)
    refine ⟨solver_rank T X r b hb.rank, solver_le T X r b hb.rankW, solver_lt_iff T X r b hb, hu,
      fun t ht => ⟨floor_le T X r t ht.2.2, solver_near_optimal T X r b t ht.2.2⟩, fun hU hV => ?_⟩
    rw [excess_eq_zero T X hU hV, add_zero] at hu
    exact le_antisymm hu (floor_le T X r _ (solver_rank T X r b hb.rank).2.2)
  · obtain ⟨a, ha⟩ := exists_separates X
    exact ⟨a, dilStudent_rank T X hr a, dilStudent_optimal T X r hN ha⟩
  · norm_num [wT, wU, det_fin_two]
  · norm_num [wT, wV, det_fin_two]
  · norm_num [wT, wW, det_fin_two]
  · simp [wXs, det_fin_two, hs.ne']
  · exact ((solver_le_unit wT (wXs s) 1 b).trans (unit_bound wT (wXs s) 1)).trans_lt
      (witness_all_scales hs hb)

end JointLowRank

#print axioms JointLowRank.joint_lowrank_main
#print axioms JointLowRank.witness_strict
#print axioms JointLowRank.joint_lowrank_strong
