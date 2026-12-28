import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Problem 2: gauge alignment, shared bases and bit cost for gated bilinear maps
-/

set_option autoImplicit false
open Finset Matrix

namespace GaugeFactor

/-! ## 0. Norms -/
section Norms
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Euclidean norm of a coordinate vector. -/
noncomputable def nrm (v : ι → ℝ) : ℝ := √(∑ i, v i ^ 2)

/-- Squared Frobenius norm. -/
def frobSq (A : Matrix ι κ ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

/-- Frobenius norm. -/
noncomputable def frob (A : Matrix ι κ ℝ) : ℝ := √(frobSq A)

lemma nrm_nonneg (v : ι → ℝ) : 0 ≤ nrm v := Real.sqrt_nonneg _
lemma nrm_sq (v : ι → ℝ) : nrm v ^ 2 = ∑ i, v i ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
lemma nrm_eq (v : ι → ℝ) : nrm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ := by
  rw [EuclideanSpace.norm_eq]; simp [nrm]
lemma nrm_add_le (v w : ι → ℝ) : nrm (v + w) ≤ nrm v + nrm w := by
  simp only [nrm_eq]; exact norm_add_le (WithLp.toLp 2 v : EuclideanSpace ℝ ι) (WithLp.toLp 2 w)
lemma nrm_smul (c : ℝ) (v : ι → ℝ) : nrm (c • v) = |c| * nrm v := by
  simp only [nrm_eq]; exact norm_smul c (WithLp.toLp 2 v : EuclideanSpace ℝ ι)
lemma nrm_zero : nrm (0 : ι → ℝ) = 0 := by simp [nrm]
lemma nrm_sum_le {α : Type*} (s : Finset α) (f : α → ι → ℝ) : nrm (∑ a ∈ s, f a) ≤ ∑ a ∈ s, nrm (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nrm_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]; exact (nrm_add_le _ _).trans (by linarith)
lemma abs_dot_le (v w : ι → ℝ) : |v ⬝ᵥ w| ≤ nrm v * nrm w := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (nrm_nonneg _) (nrm_nonneg _))
  rw [mul_pow, nrm_sq, nrm_sq]; exact sum_mul_sq_le_sq_mul_sq _ _ _

lemma frobSq_nonneg (A : Matrix ι κ ℝ) : 0 ≤ frobSq A := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
lemma frobSq_rows (A : Matrix ι κ ℝ) : frobSq A = ∑ i, nrm (A i) ^ 2 := by simp only [frobSq, nrm_sq]
lemma row_le_frob (A : Matrix ι κ ℝ) (i : ι) : nrm (A i) ≤ frob A := by
  refine Real.sqrt_le_sqrt ?_
  exact single_le_sum (f := fun i => ∑ j, A i j ^ 2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
end Norms

/-! ## A.1 Gauge invariance -/
section Gauge
variable {m d : ℕ}

/-- The gated bilinear map `D (σ(G x) ⊙ (U x))`. -/
def F (σ : ℝ → ℝ) (G U : Matrix (Fin m) (Fin d) ℝ) (D : Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  D *ᵥ fun j => σ ((G *ᵥ x) j) * (U *ᵥ x) j

/-- Permutation matrix of `π` (row `j` picks row `π j`). -/
def perm (π : Equiv.Perm (Fin m)) : Matrix (Fin m) (Fin m) ℝ := (1 : Matrix (Fin m) (Fin m) ℝ).submatrix π id

lemma perm_mul {κ : Type*} (π : Equiv.Perm (Fin m)) (A : Matrix (Fin m) κ ℝ) : perm π * A = A.submatrix π id := by
  ext i j; simp [perm, Matrix.mul_apply, Matrix.one_apply]

lemma mul_perm_transpose {κ : Type*} (π : Equiv.Perm (Fin m)) (A : Matrix κ (Fin m) ℝ) :
    A * (perm π)ᵀ = A.submatrix id π := by
  ext i j; simp [perm, Matrix.mul_apply, Matrix.one_apply]

/-- **A.1 Gauge invariance**, for every scalar function `σ` and every input. -/
theorem gauge_invariance (σ : ℝ → ℝ) (G U : Matrix (Fin m) (Fin d) ℝ) (D : Matrix (Fin d) (Fin m) ℝ)
    (π : Equiv.Perm (Fin m)) {l : Fin m → ℝ} (hl : ∀ j, 0 < l j) (x : Fin d → ℝ) :
    F σ (perm π * G) (perm π * diagonal l * U) (D * diagonal (fun j => (l j)⁻¹) * (perm π)ᵀ) x = F σ G U D x := by
  rw [Matrix.mul_assoc (perm π), perm_mul, perm_mul, mul_perm_transpose]
  ext i
  simp only [F, mulVec, dotProduct, submatrix_apply, id, mul_diagonal, diagonal_mul]
  rw [← Equiv.sum_comp π fun j => D i j * (σ (∑ k, G j k * x k) * ∑ k, U j k * x k)]
  refine sum_congr rfl fun j _ => ?_
  have h : ∑ k, l (π j) * U (π j) k * x k = l (π j) * ∑ k, U (π j) k * x k := by
    rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
  have := (hl (π j)).ne'
  rw [h]; field_simp

/-! ## A.2 The balanced diagonal gauge -/

/-- `λ*_j = √(‖d_j‖ / ‖u_j‖)`. -/
noncomputable def lam (U : Matrix (Fin m) (Fin d) ℝ) (D : Matrix (Fin d) (Fin m) ℝ) (j : Fin m) : ℝ :=
  √(nrm (Dᵀ j) / nrm (U j))

/-- `‖Λ U‖_F² + ‖D Λ⁻¹‖_F²`. -/
noncomputable def energy (U : Matrix (Fin m) (Fin d) ℝ) (D : Matrix (Fin d) (Fin m) ℝ) (l : Fin m → ℝ) : ℝ :=
  frobSq (diagonal l * U) + frobSq (D * diagonal fun j => (l j)⁻¹)

lemma energy_eq (U : Matrix (Fin m) (Fin d) ℝ) (D : Matrix (Fin d) (Fin m) ℝ) (l : Fin m → ℝ) :
    energy U D l = ∑ j, ((l j * nrm (U j)) ^ 2 + ((l j)⁻¹ * nrm (Dᵀ j)) ^ 2) := by
  have h : frobSq (D * diagonal fun j => (l j)⁻¹) = ∑ j, ((l j)⁻¹ * nrm (Dᵀ j)) ^ 2 := by
    unfold frobSq; rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_pow, nrm_sq, mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_diagonal, transpose_apply]; ring
  rw [energy, h, sum_add_distrib]
  congr 1
  unfold frobSq
  refine sum_congr rfl fun j _ => ?_
  rw [mul_pow, nrm_sq, mul_sum]
  exact sum_congr rfl fun i _ => by rw [diagonal_mul]; ring

section Balanced
variable {U : Matrix (Fin m) (Fin d) ℝ} {D : Matrix (Fin d) (Fin m) ℝ}

lemma lam_pos (hu : ∀ j, 0 < nrm (U j)) (hd : ∀ j, 0 < nrm (Dᵀ j)) (j : Fin m) : 0 < lam U D j :=
  Real.sqrt_pos.2 (div_pos (hd j) (hu j))

lemma lam_sq (hu : ∀ j, 0 < nrm (U j)) (j : Fin m) : lam U D j ^ 2 * nrm (U j) = nrm (Dᵀ j) := by
  rw [lam, Real.sq_sqrt (div_nonneg (nrm_nonneg _) (nrm_nonneg _)), div_mul_cancel₀ _ (hu j).ne']

/-- Both factors get the norm `√(‖u_j‖ ‖d_j‖)`. -/
theorem balanced (hu : ∀ j, 0 < nrm (U j)) (hd : ∀ j, 0 < nrm (Dᵀ j)) (j : Fin m) :
    lam U D j * nrm (U j) = √(nrm (U j) * nrm (Dᵀ j)) ∧
      (lam U D j)⁻¹ * nrm (Dᵀ j) = √(nrm (U j) * nrm (Dᵀ j)) := by
  have hl := lam_pos hu hd j
  have h := lam_sq (D := D) hu j
  have e1 : lam U D j * nrm (U j) = √(nrm (U j) * nrm (Dᵀ j)) := by
    rw [← Real.sqrt_sq (mul_nonneg hl.le (nrm_nonneg (U j)))]
    congr 1; rw [← h]; ring
  refine ⟨e1, ?_⟩
  rw [← e1, ← h]; field_simp

/-- **A.2 Optimality and uniqueness** of the balanced gauge. -/
theorem lam_optimal (hu : ∀ j, 0 < nrm (U j)) (hd : ∀ j, 0 < nrm (Dᵀ j)) {l : Fin m → ℝ} (hl : ∀ j, 0 < l j) :
    energy U D (lam U D) = ∑ j, 2 * (nrm (U j) * nrm (Dᵀ j)) ∧
      energy U D (lam U D) ≤ energy U D l ∧ (l ≠ lam U D → energy U D (lam U D) < energy U D l) := by
  have h0 : energy U D (lam U D) = ∑ j, 2 * (nrm (U j) * nrm (Dᵀ j)) := by
    rw [energy_eq]
    refine sum_congr rfl fun j _ => ?_
    rw [(balanced hu hd j).1, (balanced hu hd j).2,
      Real.sq_sqrt (mul_nonneg (nrm_nonneg _) (nrm_nonneg _))]; ring
  have hterm : ∀ j, (l j * nrm (U j)) ^ 2 + ((l j)⁻¹ * nrm (Dᵀ j)) ^ 2 =
      2 * (nrm (U j) * nrm (Dᵀ j)) + (l j * nrm (U j) - (l j)⁻¹ * nrm (Dᵀ j)) ^ 2 := fun j => by
    have := (hl j).ne'; field_simp; ring
  refine ⟨h0, ?_, fun hne => ?_⟩
  · rw [h0, energy_eq]
    exact sum_le_sum fun j _ => by rw [hterm]; linarith [sq_nonneg (l j * nrm (U j) - (l j)⁻¹ * nrm (Dᵀ j))]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
    rw [h0, energy_eq]
    refine sum_lt_sum (fun j _ => by
      rw [hterm]; linarith [sq_nonneg (l j * nrm (U j) - (l j)⁻¹ * nrm (Dᵀ j))]) ⟨j, mem_univ j, ?_⟩
    rw [hterm]
    have : l j * nrm (U j) - (l j)⁻¹ * nrm (Dᵀ j) ≠ 0 := fun h => hj (by
      have h1 : l j ^ 2 = nrm (Dᵀ j) / nrm (U j) := by
        have := (hl j).ne'; have := (hu j).ne'; field_simp at h ⊢; linarith
      rw [lam, ← h1, Real.sqrt_sq (hl j).le])
    linarith [pow_pos (abs_pos.2 this) 2, sq_abs (l j * nrm (U j) - (l j)⁻¹ * nrm (Dᵀ j))]

/-- Leaving any unbalanced pair unscaled is strictly worse. -/
theorem lam_beats_one (hu : ∀ j, 0 < nrm (U j)) (hd : ∀ j, 0 < nrm (Dᵀ j)) (h : ∃ j, nrm (U j) ≠ nrm (Dᵀ j)) :
    energy U D (lam U D) < energy U D fun _ => 1 := by
  refine (lam_optimal hu hd fun _ => one_pos).2.2 fun he => ?_
  obtain ⟨j, hj⟩ := h
  have := lam_sq (D := D) hu j
  rw [← congrFun he j] at this
  exact hj (by linarith)

end Balanced

/-! ## A.3 Gauge-invariant signature and assignment -/

/-- The index set of size `3d`. -/
abbrev Idx (d : ℕ) := Fin d ⊕ Fin d ⊕ Fin d

/-- Coupled rows `(g_j, u_j, d_j)`. -/
def raw (G U : Matrix (Fin m) (Fin d) ℝ) (D : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin m) (Idx d) ℝ :=
  fun j => Sum.elim (G j) (Sum.elim (U j) (Dᵀ j))

/-- Balanced signature `(g_j, λ*_j u_j, (λ*_j)⁻¹ d_j)`. -/
noncomputable def sig (G U : Matrix (Fin m) (Fin d) ℝ) (D : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin m) (Idx d) ℝ :=
  raw G (diagonal (lam U D) * U) (D * diagonal fun j => (lam U D j)⁻¹)

/-- The signature is unchanged by the diagonal gauge and permuted by the permutation gauge. -/
theorem sig_gauge (G U : Matrix (Fin m) (Fin d) ℝ) (D : Matrix (Fin d) (Fin m) ℝ) (π : Equiv.Perm (Fin m))
    {l : Fin m → ℝ} (hl : ∀ j, 0 < l j) :
    sig (perm π * G) (perm π * diagonal l * U) (D * diagonal (fun j => (l j)⁻¹) * (perm π)ᵀ) = perm π * sig G U D := by
  rw [Matrix.mul_assoc (perm π), perm_mul, perm_mul, mul_perm_transpose, perm_mul]
  have hrow : ∀ j, (diagonal l * U) j = l j • U j := fun j => by ext k; simp [diagonal_mul]
  have hcol : ∀ j, (D * diagonal fun j => (l j)⁻¹)ᵀ j = (l j)⁻¹ • Dᵀ j := fun j => by
    ext k; simp [mul_diagonal, mul_comm]
  have hlam : ∀ j, lam ((diagonal l * U).submatrix π id) ((D * diagonal fun j => (l j)⁻¹).submatrix id π) j =
      (l (π j))⁻¹ * lam U D (π j) := fun j => by
    have h1 : nrm ((diagonal l * U).submatrix π id j) = l (π j) * nrm (U (π j)) := by
      have : (diagonal l * U).submatrix π id j = (diagonal l * U) (π j) := rfl
      rw [this, hrow, nrm_smul, abs_of_pos (hl _)]
    have h2 : nrm (((D * diagonal fun j => (l j)⁻¹).submatrix id π)ᵀ j) = (l (π j))⁻¹ * nrm (Dᵀ (π j)) := by
      have : ((D * diagonal fun j => (l j)⁻¹).submatrix id π)ᵀ j = (D * diagonal fun j => (l j)⁻¹)ᵀ (π j) := rfl
      rw [this, hcol, nrm_smul, abs_of_pos (inv_pos.2 (hl _))]
    rw [lam, h1, h2, lam]
    have hp := hl (π j)
    rw [show (l (π j))⁻¹ * nrm (Dᵀ (π j)) / (l (π j) * nrm (U (π j))) =
      ((l (π j))⁻¹) ^ 2 * (nrm (Dᵀ (π j)) / nrm (U (π j))) by rw [mul_div_mul_comm]; field_simp,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.2 hp).le]
  ext j k
  have hp := (hl (π j)).ne'
  rcases k with k | k | k
  · rfl
  · simp only [sig, raw, Sum.elim_inr, Sum.elim_inl, submatrix_apply, diagonal_mul, hlam, id]
    field_simp
  · simp only [sig, raw, Sum.elim_inr, submatrix_apply, transpose_apply, mul_diagonal, hlam, id, mul_inv, inv_inv]
    field_simp

lemma frobSq_sub_perm {κ : Type*} [Fintype κ] (V₁ V₂ : Matrix (Fin m) κ ℝ) (π : Equiv.Perm (Fin m)) :
    frobSq (V₁ - perm π * V₂) = frobSq V₁ + frobSq V₂ - 2 * trace ((perm π)ᵀ * (V₁ * V₂ᵀ)) := by
  have h1 : trace ((perm π)ᵀ * (V₁ * V₂ᵀ)) = ∑ i, ∑ k, V₁ i k * V₂ (π i) k := by
    rw [trace_mul_comm, Matrix.mul_assoc, ← transpose_mul, perm_mul]
    simp [trace, Matrix.mul_apply]
  have h2 : frobSq V₂ = ∑ i, ∑ k, V₂ (π i) k ^ 2 := (Equiv.sum_comp π fun i => ∑ k, V₂ i k ^ 2).symm
  rw [h1, h2, perm_mul, frobSq, frobSq, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  show (V₁ i k - V₂ (π i) k) ^ 2 = _
  ring

/-- The objective is a linear assignment: `tr(Πᵀ M) = ∑_j M_{j,π(j)}`. -/
theorem trace_perm (M : Matrix (Fin m) (Fin m) ℝ) (π : Equiv.Perm (Fin m)) :
    trace ((perm π)ᵀ * M) = ∑ j, M j (π j) := by
  rw [trace_mul_comm, mul_perm_transpose]; rfl

/-- **A.3 Alignment is exactly a linear assignment problem.** -/
theorem alignment_iff_assignment {κ : Type*} [Fintype κ] (V₁ V₂ : Matrix (Fin m) κ ℝ) (π : Equiv.Perm (Fin m)) :
    (∀ ρ, frobSq (V₁ - perm π * V₂) ≤ frobSq (V₁ - perm ρ * V₂)) ↔
      ∀ ρ, trace ((perm ρ)ᵀ * (V₁ * V₂ᵀ)) ≤ trace ((perm π)ᵀ * (V₁ * V₂ᵀ)) := by
  refine forall_congr' fun ρ => ?_
  rw [frobSq_sub_perm, frobSq_sub_perm]; constructor <;> intro h <;> linarith

/-- **Exact recovery**: gauge-equivalent maps are aligned with zero residual. -/
theorem exact_recovery (G U : Matrix (Fin m) (Fin d) ℝ) (D : Matrix (Fin d) (Fin m) ℝ) (π : Equiv.Perm (Fin m))
    {l : Fin m → ℝ} (hl : ∀ j, 0 < l j) :
    frobSq (sig (perm π * G) (perm π * diagonal l * U) (D * diagonal (fun j => (l j)⁻¹) * (perm π)ᵀ) -
      perm π * sig G U D) = 0 := by
  rw [sig_gauge G U D π hl, sub_self]; simp [frobSq]

/-- The function written with coupled rows. -/
def Fv (σ : ℝ → ℝ) (V : Matrix (Fin m) (Idx d) ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  ∑ j, (σ ((fun k => V j (.inl k)) ⬝ᵥ x) * ((fun k => V j (.inr (.inl k))) ⬝ᵥ x)) • fun k => V j (.inr (.inr k))

lemma Fv_raw (σ : ℝ → ℝ) (G U : Matrix (Fin m) (Fin d) ℝ) (D : Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) :
    Fv σ (raw G U D) x = F σ G U D x := by
  ext i
  simp only [Fv, F, raw, Sum.elim_inl, Sum.elim_inr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
    transpose_apply]
  exact sum_congr rfl fun j _ => by ring

lemma Fv_sig (σ : ℝ → ℝ) {G U : Matrix (Fin m) (Fin d) ℝ} {D : Matrix (Fin d) (Fin m) ℝ}
    (hu : ∀ j, 0 < nrm (U j)) (hd : ∀ j, 0 < nrm (Dᵀ j)) (x : Fin d → ℝ) : Fv σ (sig G U D) x = F σ G U D x := by
  have h := gauge_invariance σ G U D 1 (lam_pos hu hd) x
  have hp : perm (1 : Equiv.Perm (Fin m)) = 1 := by ext i j; rfl
  rw [hp, Matrix.one_mul, Matrix.one_mul, transpose_one, Matrix.mul_one] at h
  rw [sig, Fv_raw, h]

lemma Fv_perm (σ : ℝ → ℝ) (V : Matrix (Fin m) (Idx d) ℝ) (π : Equiv.Perm (Fin m)) (x : Fin d → ℝ) :
    Fv σ (perm π * V) x = Fv σ V x := by
  rw [perm_mul]
  exact Equiv.sum_comp π fun j => (σ ((fun k => V j (.inl k)) ⬝ᵥ x) * ((fun k => V j (.inr (.inl k))) ⬝ᵥ x)) •
    fun k => V j (.inr (.inr k))

lemma row_split (v : Idx d → ℝ) : nrm v ^ 2 = nrm (fun k => v (.inl k)) ^ 2 +
    nrm (fun k => v (.inr (.inl k))) ^ 2 + nrm (fun k => v (.inr (.inr k))) ^ 2 := by
  simp only [nrm_sq, Fintype.sum_sum_type]; ring

lemma part_le {a b c n : ℝ} (hn : 0 ≤ n) (h : n ^ 2 = a ^ 2 + b ^ 2 + c ^ 2) : a ≤ n ∧ b ≤ n ∧ c ≤ n := by
  refine ⟨?_, ?_, ?_⟩ <;> refine le_of_sq_le_sq₀ ?_ hn <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
where le_of_sq_le_sq₀ {a n : ℝ} (h : a ^ 2 ≤ n ^ 2) (hn : 0 ≤ n) : a ≤ n := (abs_le_of_sq_le_sq h hn |> le_of_abs_le)

/-- **A.3 Functional perturbation bound**, with `C(x) = L ‖x‖² (‖V₁‖_F² + ‖V₂‖_F²)`, for any permutation.
The gate must be `L`-Lipschitz with `σ 0 = 0`; without some such condition no bound of this kind holds. -/
theorem functional_bound {σ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hσ : ∀ a b, |σ a - σ b| ≤ L * |a - b|) (hσ0 : σ 0 = 0)
    (V₁ V₂ : Matrix (Fin m) (Idx d) ℝ) (π : Equiv.Perm (Fin m)) (x : Fin d → ℝ) :
    nrm (Fv σ V₁ x - Fv σ V₂ x) ≤ L * nrm x ^ 2 * (frobSq V₁ + frobSq V₂) * frob (V₁ - perm π * V₂) := by
  set W := perm π * V₂ with hW
  have hWf : frobSq V₂ = frobSq W := by
    rw [hW, perm_mul]; exact (Equiv.sum_comp π fun i => ∑ k, V₂ i k ^ 2).symm
  rw [← Fv_perm σ V₂ π x, ← hW, hWf]
  set N := frob (V₁ - W) with hN
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hx := nrm_nonneg x
  have hgrow : ∀ t, |σ t| ≤ L * |t| := fun t => by simpa [hσ0] using hσ t 0
  have hterm : ∀ j, nrm ((σ ((fun k => V₁ j (.inl k)) ⬝ᵥ x) * ((fun k => V₁ j (.inr (.inl k))) ⬝ᵥ x)) •
        (fun k => V₁ j (.inr (.inr k))) -
      (σ ((fun k => W j (.inl k)) ⬝ᵥ x) * ((fun k => W j (.inr (.inl k))) ⬝ᵥ x)) •
        fun k => W j (.inr (.inr k))) ≤ L * nrm x ^ 2 * N * (nrm (V₁ j) ^ 2 + nrm (W j) ^ 2) := fun j => by
    set g := fun k => V₁ j (.inl k)
    set u := fun k => V₁ j (.inr (.inl k))
    set c := fun k => V₁ j (.inr (.inr k))
    set g' := fun k => W j (.inl k)
    set u' := fun k => W j (.inr (.inl k))
    set c' := fun k => W j (.inr (.inr k))
    have hΔ := row_split ((V₁ - W) j)
    have hΔN : nrm ((V₁ - W) j) ≤ N := row_le_frob _ j
    obtain ⟨d1, d2, d3⟩ := part_le (nrm_nonneg _) hΔ
    have d1 : nrm (g - g') ≤ N := d1.trans hΔN
    have d2 : nrm (u - u') ≤ N := d2.trans hΔN
    have d3 : nrm (c - c') ≤ N := d3.trans hΔN
    have r1 : nrm (V₁ j) ^ 2 = nrm g ^ 2 + nrm u ^ 2 + nrm c ^ 2 := row_split (V₁ j)
    have r2 : nrm (W j) ^ 2 = nrm g' ^ 2 + nrm u' ^ 2 + nrm c' ^ 2 := row_split (W j)
    have e : (σ (g ⬝ᵥ x) * (u ⬝ᵥ x)) • c - (σ (g' ⬝ᵥ x) * (u' ⬝ᵥ x)) • c' =
        ((σ (g ⬝ᵥ x) - σ (g' ⬝ᵥ x)) * (u ⬝ᵥ x)) • c + (σ (g' ⬝ᵥ x) * ((u - u') ⬝ᵥ x)) • c +
          (σ (g' ⬝ᵥ x) * (u' ⬝ᵥ x)) • (c - c') := by
      rw [sub_dotProduct]; ext k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have gx := abs_dot_le g' x
    have a1 : |σ (g ⬝ᵥ x) - σ (g' ⬝ᵥ x)| ≤ L * (N * nrm x) := by
      refine (hσ _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
      rw [← sub_dotProduct]; exact (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_right d1 hx)
    have a2 : |σ (g' ⬝ᵥ x)| ≤ L * (nrm g' * nrm x) := (hgrow _).trans (mul_le_mul_of_nonneg_left gx hL)
    have a3 : |(u - u') ⬝ᵥ x| ≤ N * nrm x := (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_right d2 hx)
    have n1 := nrm_nonneg g'; have n2 := nrm_nonneg u; have n3 := nrm_nonneg u'
    have n4 := nrm_nonneg c; have n5 := nrm_nonneg c'
    rw [e]
    refine (nrm_add_le _ _).trans ((add_le_add_left (nrm_add_le _ _) _).trans ?_)
    rw [nrm_smul, nrm_smul, nrm_smul, abs_mul, abs_mul, abs_mul]
    have b1 : |σ (g ⬝ᵥ x) - σ (g' ⬝ᵥ x)| * |u ⬝ᵥ x| * nrm c ≤ L * (N * nrm x) * (nrm u * nrm x) * nrm c :=
      mul_le_mul_of_nonneg_right (mul_le_mul a1 (abs_dot_le u x) (abs_nonneg _) (by positivity)) n4
    have b2 : |σ (g' ⬝ᵥ x)| * |(u - u') ⬝ᵥ x| * nrm c ≤ L * (nrm g' * nrm x) * (N * nrm x) * nrm c :=
      mul_le_mul_of_nonneg_right (mul_le_mul a2 a3 (abs_nonneg _) (by positivity)) n4
    have b3 : |σ (g' ⬝ᵥ x)| * |u' ⬝ᵥ x| * nrm (c - c') ≤ L * (nrm g' * nrm x) * (nrm u' * nrm x) * N :=
      mul_le_mul (mul_le_mul a2 (abs_dot_le u' x) (abs_nonneg _) (by positivity)) d3 (nrm_nonneg _) (by positivity)
    have q : nrm u * nrm c + nrm g' * nrm c + nrm g' * nrm u' ≤ nrm (V₁ j) ^ 2 + nrm (W j) ^ 2 := by
      rw [r1, r2]
      nlinarith [sq_nonneg (nrm u - nrm c), sq_nonneg (nrm g' - nrm c), sq_nonneg (nrm g' - nrm u'),
        sq_nonneg (nrm g), sq_nonneg (nrm c'), sq_nonneg (nrm u), sq_nonneg (nrm u')]
    have hK : 0 ≤ L * nrm x ^ 2 * N := by positivity
    calc _ ≤ L * nrm x ^ 2 * N * (nrm u * nrm c + nrm g' * nrm c + nrm g' * nrm u') := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left q hK
  rw [Fv, Fv, ← sum_sub_distrib]
  refine (nrm_sum_le _ _).trans ((sum_le_sum fun j _ => hterm j).trans (le_of_eq ?_))
  rw [← mul_sum, sum_add_distrib, ← frobSq_rows, ← frobSq_rows]; ring

/-- `max(0, t)` satisfies the hypotheses with `L = 1`. -/
theorem relu_lipschitz (a b : ℝ) : |max 0 a - max 0 b| ≤ 1 * |a - b| := by
  rw [one_mul]; simpa using abs_max_sub_max_le_abs a b 0 |> fun h => by simpa [max_comm] using h

end Gauge

/-! ## B.1 Spectral truncation of the stacked family -/
section Spectral
variable {n : ℕ} {κ : Type*} [Fintype κ]

/-- A decreasing symmetric eigendecomposition `K = V diag(l) Vᵀ`. -/
structure SortedEigen (K V : Matrix (Fin n) (Fin n) ℝ) (l : Fin n → ℝ) : Prop where
  orth : Vᵀ * V = 1
  anti : Antitone l
  nonneg : ∀ i, 0 ≤ l i
  eq : K = V * diagonal l * Vᵀ

lemma orth_submatrix {Q : Matrix (Fin n) (Fin n) ℝ} (f : Fin n ≃ Fin n) (hQ : Qᵀ * Q = 1) :
    Qᵀ.submatrix f id * Q.submatrix id f = 1 := by
  have : Qᵀ.submatrix f id * Q.submatrix id f = (Qᵀ * Q).submatrix f f := by
    ext i j; simp [Matrix.mul_apply]
  rw [this, hQ]; simp

lemma exists_sortedEigen {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) : ∃ V l, SortedEigen K V l := by
  have h := hK.1
  set c : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm with hc
  set e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _) with he
  set Q := (h.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hQ
  have hQ1 : Qᵀ * Q = 1 := by
    have := Unitary.coe_star_mul_self h.eigenvectorUnitary
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  have hQ2 : K = Q * diagonal h.eigenvalues * Qᵀ := by
    have := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, Function.comp_def] using this
  refine ⟨Q.submatrix id (c.trans e), fun j => h.eigenvalues (e (c j)), ?_, ?_, fun i => hK.eigenvalues_nonneg _, ?_⟩
  · rw [transpose_submatrix]; exact orth_submatrix _ hQ1
  · intro i j hij
    have : ∀ s, h.eigenvalues (e s) = h.eigenvalues₀ s := fun s => by simp [IsHermitian.eigenvalues, he]
    simp only [this]
    exact h.eigenvalues₀_antitone (by simpa [hc] using hij)
  · conv_lhs => rw [hQ2]
    ext i j
    simp only [Matrix.mul_apply, submatrix_apply, transpose_apply, id, diagonal_apply]
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    exact (Equiv.sum_comp (c.trans e) fun k => Q i k * h.eigenvalues k * Q j k).symm

/-- The rank-`r` shared-basis approximation `∑_{s<r} v_s ⊗ (v_sᵀ A)`. -/
def truncate (V : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (A : Matrix (Fin n) κ ℝ) : Matrix (Fin n) κ ℝ :=
  ∑ s ∈ univ.filter (fun s : Fin n => (s : ℕ) < r), vecMulVec (Vᵀ s) (Vᵀ s ᵥ* A)

lemma frobSq_eq_trace {ι : Type*} [Fintype ι] (A : Matrix ι κ ℝ) : frobSq A = trace (A * Aᵀ) := by
  simp [frobSq, trace, Matrix.mul_apply, pow_two]

/-- **B.1** For the stacked family `A` with squared singular values `l` (the eigenvalues of `A Aᵀ`), truncation
to `r` shared basis elements leaves error exactly `∑_{s ≥ r} σ_s²`, and has rank at most `r`. -/
theorem truncate_error {A : Matrix (Fin n) κ ℝ} {V : Matrix (Fin n) (Fin n) ℝ} {l : Fin n → ℝ}
    (h : SortedEigen (A * Aᵀ) V l) (r : ℕ) :
    frobSq (A - truncate V r A) = ∑ s ∈ univ.filter (fun s : Fin n => r ≤ (s : ℕ)), √(l s) ^ 2 ∧
      (truncate V r A).rank ≤ r := by
  set f : Fin n → ℝ := fun s => if (s : ℕ) < r then 1 else 0 with hf
  set P := V * diagonal f * Vᵀ with hP
  have hPe : ∀ i j, P i j = ∑ s, V i s * f s * V j s := fun i j => by
    rw [hP, Matrix.mul_apply]
    exact sum_congr rfl fun s _ => by rw [mul_diagonal, transpose_apply]
  have hPA : truncate V r A = P * A := by
    ext i k
    rw [Matrix.mul_apply, truncate, Matrix.sum_apply, sum_filter]
    simp only [hPe, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : (s : ℕ) < r
    · simp only [hs, ite_true, vecMulVec_apply, vecMul, dotProduct, transpose_apply, mul_sum, hf]
      exact sum_congr rfl fun _ _ => by ring
    · simp [hs, hf]
  have hV' : V * Vᵀ = 1 := mul_eq_one_comm.1 h.orth
  have conjmul : ∀ a b : Fin n → ℝ, V * diagonal a * Vᵀ * (V * diagonal b * Vᵀ) =
      V * diagonal (fun i => a i * b i) * Vᵀ := fun a b => by
    calc V * diagonal a * Vᵀ * (V * diagonal b * Vᵀ) = V * diagonal a * (Vᵀ * V) * diagonal b * Vᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h.orth, Matrix.mul_one, Matrix.mul_assoc V, diagonal_mul_diagonal]
  have hQ : 1 - P = V * diagonal (fun i => 1 - f i) * Vᵀ := by
    have : (diagonal fun i => 1 - f i) = (1 : Matrix (Fin n) (Fin n) ℝ) - diagonal f := by
      rw [← diagonal_one, diagonal_sub]
    rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV']
  have hQt : (1 - P)ᵀ = 1 - P := by
    rw [hQ]; simp [transpose_mul, Matrix.mul_assoc]
  constructor
  · have e1 : A - truncate V r A = (1 - P) * A := by rw [hPA, Matrix.sub_mul, Matrix.one_mul]
    rw [e1, frobSq_eq_trace, transpose_mul, hQt, ← Matrix.mul_assoc, Matrix.mul_assoc (1 - P) A, trace_mul_comm,
      ← Matrix.mul_assoc, h.eq, hQ, conjmul, conjmul, trace_mul_comm, ← Matrix.mul_assoc, h.orth, Matrix.one_mul,
      trace_diagonal, sum_filter]
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : (s : ℕ) < r
    · simp [hf, hs]
    · simp [hf, hs, not_lt.1 hs, Real.sq_sqrt (h.nonneg s)]
  · rw [hPA]
    refine (rank_mul_le_left _ _).trans ((rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_))
    rw [rank_diagonal, Fintype.card_subtype]
    calc _ ≤ (univ.filter fun s : Fin n => (s : ℕ) < r).card := card_le_card fun s hs => by
          simp only [mem_filter, mem_univ, true_and] at hs ⊢; by_contra hc; exact hs (by simp [hf, hc])
      _ ≤ r := by rw [Fin.card_filter_val_lt]; exact min_le_right _ _

/-- A decomposition always exists, so the truncation is always available in closed form. -/
theorem exists_truncation (A : Matrix (Fin n) κ ℝ) : ∃ V l, SortedEigen (A * Aᵀ) V l :=
  exists_sortedEigen (by simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose A)

end Spectral

/-! ## B.2 Bit cost -/
section Bits

/-- Midpoint decoder of a `b`-bit uniform quantiser on `[-M, M]`. -/
noncomputable def decode (M : ℝ) (b : ℕ) (k : Fin (2 ^ b)) : ℝ := -M + (2 * (k : ℝ) + 1) * (M / 2 ^ b)

/-- **A concrete `b`-bit code attains the error law used below**: every `x ∈ [-M, M]` has a codeword within
`M / 2^b`, so a block of `N` such entries has squared error at most `N M² 4^(-b)`. -/
theorem quantiser {M : ℝ} (hM : 0 < M) (b : ℕ) {x : ℝ} (hx : |x| ≤ M) :
    ∃ k : Fin (2 ^ b), |x - decode M b k| ≤ M / 2 ^ b := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  have hp : (0:ℝ) < 2 ^ b := by positivity
  set s := M / 2 ^ b with hs
  have hs0 : 0 < s := div_pos hM hp
  have hMs : M = s * 2 ^ b := by rw [hs]; field_simp
  set t := (x + M) / (2 * s) with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have hxt : x = -M + 2 * s * t := by rw [ht]; field_simp; ring
  have htb : t ≤ 2 ^ b := by rw [ht, div_le_iff₀ (by linarith)]; nlinarith
  by_cases hlt : ⌊t⌋₊ < 2 ^ b
  · refine ⟨⟨⌊t⌋₊, hlt⟩, ?_⟩
    have f1 := Nat.floor_le ht0
    have f2 := Nat.lt_floor_add_one t
    rw [decode, ← hs, abs_le]
    simp only
    constructor <;> nlinarith
  · have hge : (2:ℝ) ^ b ≤ t := by
      have h3 : ((2 ^ b : ℕ) : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast not_lt.1 hlt
      push_cast at h3; exact h3.trans (Nat.floor_le ht0)
    have hte : t = 2 ^ b := le_antisymm htb hge
    have hpos : 0 < 2 ^ b := Nat.pos_of_ne_zero (by positivity)
    refine ⟨⟨2 ^ b - 1, by omega⟩, ?_⟩
    have hc : ((2 ^ b - 1 : ℕ) : ℝ) = 2 ^ b - 1 := by rw [Nat.cast_sub hpos]; push_cast; ring
    rw [decode, ← hs, abs_le]
    simp only [hc]
    constructor <;> nlinarith

/-- Guaranteed squared error of `b` bits per entry on a block of energy `A` and crest factor `χ`. -/
noncomputable def err (χ A b : ℝ) : ℝ := χ * A * 4 ^ (-b)

/-- `B_ind = E N b_ind`. -/
def Bind (E N bind : ℝ) : ℝ := E * N * bind

/-- `B_alg = r N b_bas + E r b_coef + E N b_res`. -/
def Balg (E N r bbas bcoef bres : ℝ) : ℝ := r * N * bbas + E * r * bcoef + E * N * bres

/-- **B.2 Exact spectral-decay condition.** At equal guaranteed error, the shared basis costs fewer bits iff
the discarded energy `T = ∑_{s>r} σ_s²` satisfies `T < S · 4^(-ρ)`, where `S = ∑ σ_s²` and
`ρ = r b_bas / E + r b_coef / N` is the basis overhead in bits per entry. -/
theorem bits_iff {E N r bbas bcoef bres bind χ S T ε2 : ℝ} (hE : 0 < E) (hN : 0 < N) (hχ : 0 < χ) (hS : 0 < S)
    (_hT : 0 < T) (h1 : err χ S bind = ε2) (h2 : err χ T bres = ε2) :
    Balg E N r bbas bcoef bres < Bind E N bind ↔ T < S * 4 ^ (-(r * bbas / E + r * bcoef / N)) := by
  have h4 : (0:ℝ) < 4 := by norm_num
  have e : T = S * 4 ^ (-(bind - bres)) := by
    have h3 : χ * S * 4 ^ (-bind) = χ * T * 4 ^ (-bres) := h1.trans h2.symm
    have hp := Real.rpow_pos_of_pos h4 (-bres)
    have : (4:ℝ) ^ (-(bind - bres)) = 4 ^ (-bind) / 4 ^ (-bres) := by rw [← Real.rpow_sub h4]; ring_nf
    rw [this, eq_comm, ← mul_div_assoc, div_eq_iff hp.ne']
    exact mul_left_cancel₀ hχ.ne' (by linarith)
  have hcost : Balg E N r bbas bcoef bres < Bind E N bind ↔ r * bbas / E + r * bcoef / N < bind - bres := by
    have e2 : r * bbas / E + r * bcoef / N = (r * N * bbas + E * r * bcoef) / (E * N) := by field_simp
    rw [e2, div_lt_iff₀ (mul_pos hE hN), Balg, Bind]
    constructor <;> intro h <;> nlinarith
  rw [hcost]
  conv_rhs => rw [e]
  rw [mul_lt_mul_iff_right₀ hS, Real.rpow_lt_rpow_left_iff (by norm_num)]
  exact ⟨fun h => neg_lt_neg h, fun h => neg_lt_neg_iff.1 h⟩

/-- If the aligned family has rank `≤ r` nothing is discarded, no residual is stored, and the condition is
`ρ < b_ind`. -/
theorem bits_exact_rank {E N r bbas bcoef bind : ℝ} (hE : 0 < E) (hN : 0 < N) :
    Balg E N r bbas bcoef 0 < Bind E N bind ↔ r * bbas / E + r * bcoef / N < bind := by
  have e2 : r * bbas / E + r * bcoef / N = (r * N * bbas + E * r * bcoef) / (E * N) := by field_simp
  rw [e2, div_lt_iff₀ (mul_pos hE hN), Balg, Bind]
  constructor <;> intro h <;> nlinarith

end Bits

/-! ## C. Witnesses -/
section Witness

def G₀ : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 1, 1]
def U₀ : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 1, 0]
def D₀ : Matrix (Fin 2) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 1]

/-- Hidden permutations and scalings of the three family members. -/
def πw : Fin 3 → Equiv.Perm (Fin 3) := ![1, Equiv.swap 0 1, finRotate 3]
noncomputable def lw : Fin 3 → Fin 3 → ℝ := ![![1, 1, 1], ![4, 1, 1], ![1, 4, 1]]

lemma lw_pos (e j : Fin 3) : 0 < lw e j := by fin_cases e <;> fin_cases j <;> norm_num [lw]

noncomputable def Gw (e : Fin 3) : Matrix (Fin 3) (Fin 2) ℝ := perm (πw e) * G₀
noncomputable def Uw (e : Fin 3) : Matrix (Fin 3) (Fin 2) ℝ := perm (πw e) * diagonal (lw e) * U₀
noncomputable def Dw (e : Fin 3) : Matrix (Fin 2) (Fin 3) ℝ := D₀ * diagonal (fun j => (lw e j)⁻¹) * (perm (πw e))ᵀ

/-- One flattened row per family member. -/
def stack (V : Fin 3 → Matrix (Fin 3) (Idx 2) ℝ) : Matrix (Fin 3) (Fin 3 × Idx 2) ℝ := fun e p => V e p.1 p.2

/-- Three columns of the unaligned stack that already have full rank. -/
def cols : Fin 3 → Fin 3 × Idx 2 := ![(0, .inl 0), (0, .inl 1), (1, .inl 1)]

/-- **Witness 1.** The unaligned stack has rank 3; after exact alignment it has rank 1; all three maps are the
same function for every gate and every input. -/
theorem witness_collapse :
    (stack fun e => raw (Gw e) (Uw e) (Dw e)).rank = 3 ∧
    (stack fun e => perm (πw e)⁻¹ * sig (Gw e) (Uw e) (Dw e)).rank = 1 ∧
    ∀ (σ : ℝ → ℝ) (e : Fin 3) (x : Fin 2 → ℝ), F σ (Gw e) (Uw e) (Dw e) x = F σ G₀ U₀ D₀ x := by
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_, fun σ e x => gauge_invariance σ G₀ U₀ D₀ (πw e) (lw_pos e) x⟩
  · simpa using rank_le_card_height (stack fun e => raw (Gw e) (Uw e) (Dw e))
  · set A := stack fun e => raw (Gw e) (Uw e) (Dw e) with hA
    set S : Matrix (Fin 3 × Idx 2) (Fin 3) ℝ := (1 : Matrix (Fin 3 × Idx 2) (Fin 3 × Idx 2) ℝ).submatrix id cols
    have hAS : A * S = !![1, 0, 1; 0, 1, 0; 0, 1, 1] := by
      have : A * S = A.submatrix id cols := by ext i j; simp [S, Matrix.mul_apply, Matrix.one_apply]
      rw [this]
      ext i j
      have hr : ∀ j : Fin 3, (finRotate 3) j = j + 1 := fun j => finRotate_apply j
      fin_cases i <;> fin_cases j <;>
        simp [hA, stack, raw, cols, Gw, perm_mul, πw, G₀, hr]
    have hinv : A * S * !![1, 1, -1; 0, 1, 0; 0, -1, 1] = 1 := by
      rw [hAS]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three]
    calc 3 = (1 : Matrix (Fin 3) (Fin 3) ℝ).rank := by rw [rank_one]; simp
      _ = (A * S * !![1, 1, -1; 0, 1, 0; 0, -1, 1]).rank := by rw [hinv]
      _ ≤ A.rank := (rank_mul_le_left _ _).trans (rank_mul_le_left _ _)
  all_goals
    have hal : ∀ e, perm (πw e)⁻¹ * sig (Gw e) (Uw e) (Dw e) = sig G₀ U₀ D₀ := fun e => by
      rw [Gw, Uw, Dw, sig_gauge G₀ U₀ D₀ (πw e) (lw_pos e), perm_mul, perm_mul]
      ext i j; simp
    have hst : (stack fun e => perm (πw e)⁻¹ * sig (Gw e) (Uw e) (Dw e)) =
        vecMulVec (fun _ => 1) fun p : Fin 3 × Idx 2 => sig G₀ U₀ D₀ p.1 p.2 := by
      ext e p; simp [stack, hal, vecMulVec_apply]
    rw [hst]
  · exact rank_vecMulVec_le _ _
  · set v := fun p : Fin 3 × Idx 2 => sig G₀ U₀ D₀ p.1 p.2 with hv
    set a : Matrix (Fin 1) (Fin 3) ℝ := !![1, 0, 0]
    set b : Matrix (Fin 3 × Idx 2) (Fin 1) ℝ := (1 : Matrix (Fin 3 × Idx 2) (Fin 3 × Idx 2) ℝ).submatrix id fun _ => (0, Sum.inl 0)
    have h1 : a * (vecMulVec (fun _ : Fin 3 => (1:ℝ)) v * b) = 1 := by
      have : vecMulVec (fun _ : Fin 3 => (1:ℝ)) v * b = fun _ _ => v (0, Sum.inl 0) := by
        ext i j; simp [b, Matrix.mul_apply, vecMulVec_apply, Matrix.one_apply]
      rw [this]; ext i j; fin_cases i; fin_cases j
      show ∑ s : Fin 3, a 0 s * v (0, Sum.inl 0) = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
      simp [a, Fin.sum_univ_three, hv, sig, raw, G₀]
    calc 1 = (1 : Matrix (Fin 1) (Fin 1) ℝ).rank := by rw [rank_one]; simp
      _ = (a * (vecMulVec (fun _ : Fin 3 => (1:ℝ)) v * b)).rank := by rw [h1]
      _ ≤ _ := (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)

noncomputable def Ui : Matrix (Fin 1) (Fin 2) ℝ := !![4, 0]
noncomputable def Di : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]

/-- **Witness 2.** `‖u‖ = 4`, `‖d‖ = 1`: balancing lowers the energy from 17 to 8 and leaves the map unchanged. -/
theorem witness_imbalance :
    lam Ui Di 0 = 1/2 ∧ energy Ui Di (lam Ui Di) = 8 ∧ energy Ui Di (fun _ => 1) = 17 ∧
    ∀ (σ : ℝ → ℝ) (G : Matrix (Fin 1) (Fin 2) ℝ) (x : Fin 2 → ℝ),
      F σ G (diagonal (lam Ui Di) * Ui) (Di * diagonal fun j => (lam Ui Di j)⁻¹) x = F σ G Ui Di x := by
  have hu : nrm (Ui 0) = 4 := by
    rw [nrm, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num [Ui, Fin.sum_univ_two]
  have hd : nrm (Diᵀ 0) = 1 := by
    rw [nrm, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num [Di, Fin.sum_univ_two]
  have hu' : ∀ j, 0 < nrm (Ui j) := fun j => by fin_cases j; simp only [Fin.zero_eta]; rw [hu]; norm_num
  have hd' : ∀ j, 0 < nrm (Diᵀ j) := fun j => by fin_cases j; simp only [Fin.zero_eta]; rw [hd]; norm_num
  have hl : lam Ui Di 0 = 1/2 := by
    rw [lam, hu, hd, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
  refine ⟨hl, ?_, ?_, fun σ G x => ?_⟩
  · rw [(lam_optimal hu' hd' fun _ => one_pos).1]; simp only [Fin.sum_univ_one, Fin.isValue]; rw [hu, hd]; norm_num
  · rw [energy_eq]; simp only [Fin.sum_univ_one, Fin.isValue]; rw [hu, hd]; norm_num
  · have h := gauge_invariance σ G Ui Di 1 (lam_pos hu' hd') x
    have hp : perm (1 : Equiv.Perm (Fin 1)) = 1 := by ext i j; rfl
    rwa [hp, Matrix.one_mul, Matrix.one_mul, transpose_one, Matrix.mul_one] at h

noncomputable def σw : Fin 5 → ℝ := ![21, 2, 1, 1, 1]

/-- **Witness 3.** Five fibres of 18 entries with singular values `(21, 2, 1, 1, 1)`, one shared element at 8
bits: 364 bits against 450 at the same guaranteed error. -/
theorem witness_bits :
    let S := ∑ s, σw s ^ 2
    let T := ∑ s ∈ univ.filter (fun s : Fin 5 => 1 ≤ (s : ℕ)), σw s ^ 2
    S = 448 ∧ T = 7 ∧ (∀ χ, err χ S 5 = err χ T 2) ∧
    Bind 5 18 5 = 450 ∧ Balg 5 18 1 8 8 2 = 364 ∧ Balg 5 18 1 8 8 2 < Bind 5 18 5 ∧
    T < S * 4 ^ (-((1:ℝ) * 8 / 5 + 1 * 8 / 18)) := by
  intro S T
  have hS : S = 448 := by norm_num [S, σw, Fin.sum_univ_five]
  have hT : T = 7 := by
    simp only [T, sum_filter, Fin.sum_univ_five]; norm_num [σw]
  have he : ∀ χ, err χ S 5 = err χ T 2 := fun χ => by
    rw [hS, hT, err, err, show (-5:ℝ) = -2 + -3 by norm_num, Real.rpow_add (by norm_num)]
    norm_num [Real.rpow_neg]; ring
  have hlt : Balg 5 18 1 8 8 2 < Bind 5 18 5 := by norm_num [Balg, Bind]
  refine ⟨hS, hT, he, by norm_num [Bind], by norm_num [Balg], hlt, ?_⟩
  exact (bits_iff (χ := 1) (by norm_num) (by norm_num) one_pos (by rw [hS]; norm_num) (by rw [hT]; norm_num)
    (he 1) rfl).1 hlt

end Witness

/-- Everything in Problem 2. -/
theorem problem2_main :
    -- A.1
    (∀ (m d : ℕ) (σ : ℝ → ℝ) (G U : Matrix (Fin m) (Fin d) ℝ) (D : Matrix (Fin d) (Fin m) ℝ)
      (π : Equiv.Perm (Fin m)) (l : Fin m → ℝ), (∀ j, 0 < l j) → ∀ x : Fin d → ℝ,
      F σ (perm π * G) (perm π * diagonal l * U) (D * diagonal (fun j => (l j)⁻¹) * (perm π)ᵀ) x = F σ G U D x) ∧
    -- A.2
    (∀ (m d : ℕ) (U : Matrix (Fin m) (Fin d) ℝ) (D : Matrix (Fin d) (Fin m) ℝ), (∀ j, 0 < nrm (U j)) →
      (∀ j, 0 < nrm (Dᵀ j)) →
      (∀ j, lam U D j * nrm (U j) = √(nrm (U j) * nrm (Dᵀ j)) ∧
        (lam U D j)⁻¹ * nrm (Dᵀ j) = √(nrm (U j) * nrm (Dᵀ j))) ∧
      (∀ l : Fin m → ℝ, (∀ j, 0 < l j) → l ≠ lam U D → energy U D (lam U D) < energy U D l) ∧
      ((∃ j, nrm (U j) ≠ nrm (Dᵀ j)) → energy U D (lam U D) < energy U D fun _ => 1)) ∧
    -- A.3
    (∀ (m d : ℕ) (G U : Matrix (Fin m) (Fin d) ℝ) (D : Matrix (Fin d) (Fin m) ℝ) (π : Equiv.Perm (Fin m))
      (l : Fin m → ℝ), (∀ j, 0 < l j) →
      sig (perm π * G) (perm π * diagonal l * U) (D * diagonal (fun j => (l j)⁻¹) * (perm π)ᵀ) =
        perm π * sig G U D) ∧
    (∀ (m d : ℕ) (V₁ V₂ : Matrix (Fin m) (Idx d) ℝ) (π : Equiv.Perm (Fin m)),
      ((∀ ρ, frobSq (V₁ - perm π * V₂) ≤ frobSq (V₁ - perm ρ * V₂)) ↔
        ∀ ρ, trace ((perm ρ)ᵀ * (V₁ * V₂ᵀ)) ≤ trace ((perm π)ᵀ * (V₁ * V₂ᵀ)))) ∧
    (∀ (m d : ℕ) (σ : ℝ → ℝ) (L : ℝ), 0 ≤ L → (∀ a b, |σ a - σ b| ≤ L * |a - b|) → σ 0 = 0 →
      ∀ (G₁ U₁ G₂ U₂ : Matrix (Fin m) (Fin d) ℝ) (D₁ D₂ : Matrix (Fin d) (Fin m) ℝ),
      (∀ j, 0 < nrm (U₁ j)) → (∀ j, 0 < nrm (D₁ᵀ j)) → (∀ j, 0 < nrm (U₂ j)) → (∀ j, 0 < nrm (D₂ᵀ j)) →
      ∀ (π : Equiv.Perm (Fin m)) (x : Fin d → ℝ), nrm (F σ G₁ U₁ D₁ x - F σ G₂ U₂ D₂ x) ≤
        L * nrm x ^ 2 * (frobSq (sig G₁ U₁ D₁) + frobSq (sig G₂ U₂ D₂)) *
          frob (sig G₁ U₁ D₁ - perm π * sig G₂ U₂ D₂)) ∧
    -- B.1
    (∀ (n N : ℕ) (A : Matrix (Fin n) (Fin N) ℝ), ∃ V l, SortedEigen (A * Aᵀ) V l ∧ ∀ r,
      frobSq (A - truncate V r A) = ∑ s ∈ univ.filter (fun s : Fin n => r ≤ (s : ℕ)), √(l s) ^ 2 ∧
        (truncate V r A).rank ≤ r) ∧
    -- B.2
    (∀ E N r bbas bcoef bres bind χ S T ε2 : ℝ, 0 < E → 0 < N → 0 < χ → 0 < S → 0 < T →
      err χ S bind = ε2 → err χ T bres = ε2 →
      (Balg E N r bbas bcoef bres < Bind E N bind ↔ T < S * 4 ^ (-(r * bbas / E + r * bcoef / N)))) ∧
    -- C
    type_of% witness_collapse ∧ type_of% witness_imbalance ∧ type_of% witness_bits := by
  refine ⟨fun m d σ G U D π l hl x => gauge_invariance σ G U D π hl x,
    fun m d U D hu hd => ⟨balanced hu hd, fun l hl hne => (lam_optimal hu hd hl).2.2 hne, lam_beats_one hu hd⟩,
    fun m d G U D π l hl => sig_gauge G U D π hl, fun m d V₁ V₂ π => alignment_iff_assignment V₁ V₂ π,
    fun m d σ L hL hσ hσ0 G₁ U₁ G₂ U₂ D₁ D₂ h1 h2 h3 h4 π x => ?_, fun n N A => ?_,
    fun E N r bbas bcoef bres bind χ S T ε2 hE hN hχ hS hT h1 h2 => bits_iff hE hN hχ hS hT h1 h2,
    witness_collapse, witness_imbalance, witness_bits⟩
  · rw [← Fv_sig σ h1 h2, ← Fv_sig σ h3 h4]; exact functional_bound hL hσ hσ0 _ _ π x
  · obtain ⟨V, l, h⟩ := exists_truncation A
    exact ⟨V, l, h, truncate_error h⟩

end GaugeFactor

#print axioms GaugeFactor.problem2_main
#print axioms GaugeFactor.witness_collapse
#print axioms GaugeFactor.quantiser
