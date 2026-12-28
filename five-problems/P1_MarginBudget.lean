import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Problem 1: decision margins, the adjoint metric and the optimal depth budget
-/

set_option autoImplicit false
open Finset Matrix

namespace MarginBudget

/-! ## A.1 The margin criterion -/
section Margin
variable {V d p : ℕ}

/-- `i` is the unique maximiser of `z`. -/
def StrictArgmax (z : Fin V → ℝ) (i : Fin V) : Prop := ∀ k, k ≠ i → z k < z i

/-- `Δ_k(h) = ⟨h, e_i - e_k⟩`. -/
def margin (E : Matrix (Fin V) (Fin d) ℝ) (h : Fin d → ℝ) (i k : Fin V) : ℝ := h ⬝ᵥ (E i - E k)

lemma margin_eq (E : Matrix (Fin V) (Fin d) ℝ) (h : Fin d → ℝ) (i k : Fin V) :
    margin E h i k = (E *ᵥ h) i - (E *ᵥ h) k := by
  simp only [margin, dotProduct_sub, mulVec]; rw [dotProduct_comm h, dotProduct_comm h]

lemma strictArgmax_iff (E : Matrix (Fin V) (Fin d) ℝ) (h : Fin d → ℝ) (i : Fin V) :
    StrictArgmax (E *ᵥ h) i ↔ ∀ k, k ≠ i → 0 < margin E h i k := by
  simp only [StrictArgmax, margin_eq, sub_pos]

/-- **Exact margin criterion.** The perturbed state `h'` keeps the decision `i` iff
`⟨h - h', e_i - e_k⟩ < Δ_k(h)` for every competitor. The brief has `h' - h` here, which is false: see
`stated_criterion_false`. -/
theorem argmax_iff (E : Matrix (Fin V) (Fin d) ℝ) (h h' : Fin d → ℝ) (i : Fin V) :
    StrictArgmax (E *ᵥ h') i ↔ ∀ k, k ≠ i → (h - h') ⬝ᵥ (E i - E k) < margin E h i k := by
  rw [strictArgmax_iff]
  refine forall₂_congr fun k _ => ?_
  rw [sub_dotProduct]; unfold margin; constructor <;> intro h <;> linarith

/-- With the brief's sign the criterion fails in both directions. -/
theorem stated_criterion_false :
    ∃ (E : Matrix (Fin 2) (Fin 1) ℝ) (h h₁ h₂ : Fin 1 → ℝ), StrictArgmax (E *ᵥ h) 0 ∧
      ((∀ k, k ≠ 0 → (h₁ - h) ⬝ᵥ (E 0 - E k) < margin E h 0 k) ∧ ¬ StrictArgmax (E *ᵥ h₁) 0) ∧
      (StrictArgmax (E *ᵥ h₂) 0 ∧ ¬ ∀ k, k ≠ 0 → (h₂ - h) ⬝ᵥ (E 0 - E k) < margin E h 0 k) := by
  refine ⟨!![1; 0], ![1], ![-1], ![3], ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro k hk; fin_cases k <;> simp_all [mulVec, dotProduct]
  · intro k hk; fin_cases k
    · exact absurd rfl hk
    · norm_num [margin, dotProduct]
  · intro h; have := h 1 (by decide); norm_num [mulVec, dotProduct] at this
  · intro k hk; fin_cases k <;> simp_all [mulVec, dotProduct]
  · intro h; have := h 1 (by decide); norm_num [margin, dotProduct] at this

lemma self_nonneg (c : Fin p → ℝ) : 0 ≤ c ⬝ᵥ c := sum_nonneg fun i _ => mul_self_nonneg (c i)

lemma cauchy (w c : Fin p → ℝ) : (w ⬝ᵥ c) ^ 2 ≤ (w ⬝ᵥ w) * (c ⬝ᵥ c) := by
  have := sum_mul_sq_le_sq_mul_sq univ w c
  simpa [dotProduct, pow_two] using this

/-- **Largest inscribed ellipsoid.** The ellipsoid `{h + T w : ‖w‖₂ < r}` lies inside the decision cone iff
`r ‖Tᵀ(e_i - e_k)‖₂ ≤ Δ_k(h)` for every competitor. `T = 1` is the Euclidean ball; `T = J` is the set of
per-step errors seen through the adjoint. -/
theorem ellipsoid_iff (E : Matrix (Fin V) (Fin d) ℝ) (h : Fin d → ℝ) (i : Fin V)
    (hi : StrictArgmax (E *ᵥ h) i) (T : Matrix (Fin d) (Fin p) ℝ) {r : ℝ} (hr : 0 < r) :
    (∀ w : Fin p → ℝ, w ⬝ᵥ w < r ^ 2 → StrictArgmax (E *ᵥ (h + T *ᵥ w)) i) ↔
      ∀ k, k ≠ i → r * √((Tᵀ *ᵥ (E i - E k)) ⬝ᵥ (Tᵀ *ᵥ (E i - E k))) ≤ margin E h i k := by
  have gen : ∀ (w : Fin p → ℝ) (c : Fin d → ℝ), (T *ᵥ w) ⬝ᵥ c = w ⬝ᵥ (Tᵀ *ᵥ c) := fun w c => by
    rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec, dotProduct_comm]
  have hadd : ∀ (w : Fin p → ℝ) k, margin E (h + T *ᵥ w) i k =
      margin E h i k + w ⬝ᵥ (Tᵀ *ᵥ (E i - E k)) := fun w k => by
    unfold margin; rw [add_dotProduct, gen]
  have hΔ := (strictArgmax_iff E h i).1 hi
  constructor
  · intro H k hk
    by_contra hlt
    rw [not_le] at hlt
    set c := Tᵀ *ᵥ (E i - E k) with hc
    have hm := hΔ k hk
    have hs : 0 < √(c ⬝ᵥ c) := by
      rcases (Real.sqrt_nonneg (c ⬝ᵥ c)).eq_or_lt with h0 | h0
      · rw [← h0, mul_zero] at hlt; linarith
      · exact h0
    have hcc : 0 < c ⬝ᵥ c := Real.sqrt_pos.1 hs
    have hsq : √(c ⬝ᵥ c) ^ 2 = c ⬝ᵥ c := Real.sq_sqrt hcc.le
    have hw := H (-(margin E h i k / (c ⬝ᵥ c)) • c) (by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have e : -(margin E h i k / (c ⬝ᵥ c)) * (-(margin E h i k / (c ⬝ᵥ c)) * (c ⬝ᵥ c)) =
          (margin E h i k / √(c ⬝ᵥ c)) ^ 2 := by rw [div_pow, hsq]; field_simp
      rw [e]
      exact pow_lt_pow_left₀ ((div_lt_iff₀ hs).2 hlt) (by positivity) two_ne_zero)
    have h1 := (strictArgmax_iff _ _ _).1 hw k hk
    rw [hadd, ← hc, smul_dotProduct, smul_eq_mul, neg_mul, div_mul_cancel₀ _ hcc.ne'] at h1
    linarith
  · intro H w hw
    refine (strictArgmax_iff _ _ _).2 fun k hk => ?_
    rw [hadd]
    set c := Tᵀ *ᵥ (E i - E k) with hc
    have h1 := H k hk
    have h2 := cauchy w c
    have h3 := hΔ k hk
    have hsq : √(c ⬝ᵥ c) ^ 2 = c ⬝ᵥ c := Real.sq_sqrt (self_nonneg c)
    by_contra hle
    rw [not_lt] at hle
    have h4 : margin E h i k ^ 2 ≤ (w ⬝ᵥ c) ^ 2 := by nlinarith
    have h5 : (r * √(c ⬝ᵥ c)) ^ 2 ≤ margin E h i k ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, hsq] at h5
    rcases (self_nonneg c).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at h2; nlinarith
    · nlinarith

/-- **Exact radius of the largest ball**: `ρ = min_{k ≠ i} Δ_k / ‖e_i - e_k‖₂`. -/
theorem ball_radius (E : Matrix (Fin V) (Fin d) ℝ) (h : Fin d → ℝ) (i : Fin V)
    (hi : StrictArgmax (E *ᵥ h) i) (hne : (univ.erase i).Nonempty) :
    IsGreatest {r : ℝ | 0 < r ∧ ∀ w : Fin d → ℝ, w ⬝ᵥ w < r ^ 2 → StrictArgmax (E *ᵥ (h + w)) i}
      ((univ.erase i).inf' hne fun k => margin E h i k / √((E i - E k) ⬝ᵥ (E i - E k))) := by
  have hΔ := (strictArgmax_iff E h i).1 hi
  have hpos : ∀ k, k ≠ i → 0 < √((E i - E k) ⬝ᵥ (E i - E k)) := fun k hk => by
    refine Real.sqrt_pos.2 (lt_of_le_of_ne (self_nonneg _) fun h0 => ?_)
    have h1 := cauchy h (E i - E k)
    rw [← h0, mul_zero] at h1
    have h2 := hΔ k hk; unfold margin at h2; nlinarith
  have key : ∀ r : ℝ, 0 < r → ((∀ w : Fin d → ℝ, w ⬝ᵥ w < r ^ 2 → StrictArgmax (E *ᵥ (h + w)) i) ↔
      ∀ k, k ≠ i → r ≤ margin E h i k / √((E i - E k) ⬝ᵥ (E i - E k))) := fun r hr => by
    have := ellipsoid_iff E h i hi (1 : Matrix (Fin d) (Fin d) ℝ) hr
    simp only [one_mulVec, transpose_one] at this
    rw [this]
    exact forall₂_congr fun k hk => (le_div_iff₀ (hpos k hk)).symm
  constructor
  · have h0 : 0 < (univ.erase i).inf' hne fun k => margin E h i k / √((E i - E k) ⬝ᵥ (E i - E k)) :=
      (lt_inf'_iff hne).2 fun k hk => div_pos (hΔ k (ne_of_mem_erase hk)) (hpos k (ne_of_mem_erase hk))
    exact ⟨h0, (key _ h0).2 fun k hk => inf'_le _ (mem_erase.2 ⟨hk, mem_univ k⟩)⟩
  · rintro r ⟨hr, H⟩
    exact le_inf' hne _ fun k hk => (key r hr).1 H k (ne_of_mem_erase hk)

end Margin

/-! ## A.2 Tangent transport, the Fisher metric and the divergence -/
section Transport
variable {d : ℕ}

/-- `flow A a n = A_{a+n-1} ⋯ A_a`. With `A_s = I + Df_s(h_s)`, `J_{L←l+1} = flow A (l+1) (L-(l+1))`. -/
def flow (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (a : ℕ) : ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => 1
  | n + 1 => A (a + n) * flow A a n

/-- **Adjoint transport**: the tangent recursion `u_{l+1} = A_l u_l + δ_l` sums to `∑ J_{L←l+1} δ_l`. -/
theorem transport (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (δ u : ℕ → Fin d → ℝ) (h0 : u 0 = 0)
    (hu : ∀ l, u (l + 1) = A l *ᵥ u l + δ l) (L : ℕ) :
    u L = ∑ l ∈ range L, flow A (l + 1) (L - (l + 1)) *ᵥ δ l := by
  induction L with
  | zero => simpa using h0
  | succ L ih =>
    rw [hu, ih, sum_range_succ, mulVec_sum]
    congr 1
    · refine sum_congr rfl fun l hl => ?_
      have hl' := mem_range.1 hl
      have e1 : L + 1 - (l + 1) = (L - (l + 1)) + 1 := by omega
      have e2 : l + 1 + (L - (l + 1)) = L := by omega
      rw [e1, flow, e2, mulVec_mulVec]
    · simp [flow]

end Transport

section Gibbs
variable {V d : ℕ}

/-- Variance of `w` under the weights `p`: the log-sum-exp Hessian as a quadratic form. -/
def hessQ (p w : Fin V → ℝ) : ℝ := ∑ i, p i * w i ^ 2 - (∑ i, p i * w i) ^ 2

/-- The log-sum-exp Hessian `diag(p) - p pᵀ`. -/
def lseHess (p : Fin V → ℝ) : Matrix (Fin V) (Fin V) ℝ := diagonal p - vecMulVec p p

lemma hessQ_eq (p w : Fin V → ℝ) : w ⬝ᵥ (lseHess p *ᵥ w) = hessQ p w := by
  rw [lseHess, sub_mulVec, dotProduct_sub, hessQ]
  congr 1
  · simp only [dotProduct, mulVec_diagonal]; exact sum_congr rfl fun _ _ => by ring
  · simp only [dotProduct, mulVec, vecMulVec_apply]
    rw [pow_two, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ => by ring

lemma hessQ_nonneg {p : Fin V → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (w : Fin V → ℝ) :
    0 ≤ hessQ p w := by
  have : hessQ p w = ∑ i, p i * (w i - ∑ j, p j * w j) ^ 2 := by
    set μ := ∑ j, p j * w j with hμ
    have : ∀ i, p i * (w i - μ) ^ 2 = p i * w i ^ 2 - 2 * μ * (p i * w i) + μ ^ 2 * p i := fun i => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hs, hessQ, ← hμ]; ring
  rw [this]; exact sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)

/-- **Uniform Hessian bound** `‖H_lse‖_op ≤ 1`, as a quadratic form. -/
lemma hessQ_le {p : Fin V → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (w : Fin V → ℝ) :
    hessQ p w ≤ w ⬝ᵥ w := by
  have h1 : ∀ i, p i ≤ 1 := fun i => hs ▸ single_le_sum (fun j _ => hp j) (mem_univ i)
  have : ∑ i, p i * w i ^ 2 ≤ w ⬝ᵥ w := sum_le_sum fun i _ => by nlinarith [h1 i, sq_nonneg (w i)]
  unfold hessQ; nlinarith [sq_nonneg (∑ i, p i * w i)]

/-- Gibbs distribution at inverse temperature `β`. -/
noncomputable def gibbs (β : ℝ) (z : Fin V → ℝ) (i : Fin V) : ℝ :=
  Real.exp (β * z i) / ∑ j, Real.exp (β * z j)

/-- Kullback–Leibler divergence. -/
noncomputable def kl (p q : Fin V → ℝ) : ℝ := ∑ i, p i * Real.log (p i / q i)

/-- The Fisher metric `β² Eᵀ (diag p - p pᵀ) E`. -/
noncomputable def fisher (β : ℝ) (E : Matrix (Fin V) (Fin d) ℝ) (z : Fin V → ℝ) :
    Matrix (Fin d) (Fin d) ℝ := β ^ 2 • (Eᵀ * lseHess (gibbs β z) * E)

/-- The per-step pullback metric `Jᵀ F J`. -/
noncomputable def pullback (β : ℝ) (E : Matrix (Fin V) (Fin d) ℝ) (z : Fin V → ℝ)
    (J : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := Jᵀ * fisher β E z * J

variable [NeZero V]

lemma Z_pos (β : ℝ) (z : Fin V → ℝ) : 0 < ∑ j, Real.exp (β * z j) :=
  sum_pos (fun _ _ => Real.exp_pos _) ⟨0, mem_univ 0⟩

lemma gibbs_pos (β : ℝ) (z : Fin V → ℝ) (i : Fin V) : 0 < gibbs β z i := div_pos (Real.exp_pos _) (Z_pos β z)

lemma gibbs_sum (β : ℝ) (z : Fin V → ℝ) : ∑ i, gibbs β z i = 1 := by
  simp only [gibbs, ← sum_div]; exact div_self (Z_pos β z).ne'

omit [NeZero V] in
lemma fisher_quad (β : ℝ) (E : Matrix (Fin V) (Fin d) ℝ) (z : Fin V → ℝ) (u : Fin d → ℝ) :
    u ⬝ᵥ (fisher β E z *ᵥ u) = hessQ (gibbs β z) (β • (E *ᵥ u)) := by
  have h : hessQ (gibbs β z) (β • (E *ᵥ u)) = β ^ 2 * hessQ (gibbs β z) (E *ᵥ u) := by
    simp only [hessQ, Pi.smul_apply, smul_eq_mul]
    have e1 : ∀ i, gibbs β z i * (β * (E *ᵥ u) i) ^ 2 = β ^ 2 * (gibbs β z i * (E *ᵥ u) i ^ 2) := fun i => by ring
    have e2 : ∀ i, gibbs β z i * (β * (E *ᵥ u) i) = β * (gibbs β z i * (E *ᵥ u) i) := fun i => by ring
    simp only [e1, e2, ← mul_sum]; ring
  rw [h, ← hessQ_eq, fisher, smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec u, vecMul_transpose]

/-- `δᵀ G δ = (Jδ)ᵀ F (Jδ)`, and both metrics are positive semidefinite forms. -/
theorem pullback_quad (β : ℝ) (E : Matrix (Fin V) (Fin d) ℝ) (z : Fin V → ℝ) (J : Matrix (Fin d) (Fin d) ℝ)
    (δ : Fin d → ℝ) : δ ⬝ᵥ (pullback β E z J *ᵥ δ) = (J *ᵥ δ) ⬝ᵥ (fisher β E z *ᵥ (J *ᵥ δ)) ∧
      0 ≤ δ ⬝ᵥ (pullback β E z J *ᵥ δ) := by
  have h : δ ⬝ᵥ (pullback β E z J *ᵥ δ) = (J *ᵥ δ) ⬝ᵥ (fisher β E z *ᵥ (J *ᵥ δ)) := by
    rw [pullback, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec δ, vecMul_transpose]
  exact ⟨h, by rw [h, fisher_quad]; exact hessQ_nonneg (fun i => (gibbs_pos β z i).le) (gibbs_sum β z) _⟩

/-- The divergence is a centred cumulant generating function. -/
lemma kl_eq (β : ℝ) (z w : Fin V → ℝ) : kl (gibbs β z) (gibbs β (z + w)) =
    Real.log (∑ i, gibbs β z i * Real.exp (β * w i)) - ∑ i, gibbs β z i * (β * w i) := by
  set S := ∑ i, gibbs β z i * Real.exp (β * w i) with hS
  have hSpos : 0 < S := sum_pos (fun i _ => mul_pos (gibbs_pos β z i) (Real.exp_pos _)) ⟨0, mem_univ 0⟩
  have hZ := Z_pos β z
  have hZ' : ∑ j, Real.exp (β * (z + w) j) = S * ∑ j, Real.exp (β * z j) := by
    rw [hS, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [Pi.add_apply, mul_add, Real.exp_add, gibbs]; field_simp
  have hterm : ∀ i, gibbs β z i * Real.log (gibbs β z i / gibbs β (z + w) i) =
      gibbs β z i * Real.log S - gibbs β z i * (β * w i) := fun i => by
    have : gibbs β z i / gibbs β (z + w) i = S / Real.exp (β * w i) := by
      have e : gibbs β (z + w) i = gibbs β z i * Real.exp (β * w i) / S := by
        rw [gibbs, hZ', Pi.add_apply, mul_add, Real.exp_add, gibbs]; field_simp
      rw [e]; have := (gibbs_pos β z i).ne'; field_simp
    rw [this, Real.log_div hSpos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  simp only [kl, hterm, sum_sub_distrib, ← sum_mul, gibbs_sum, one_mul]

/-- Cumulant bound from the uniform Hessian bound, by integrating twice along `s ↦ s u`. -/
lemma cumulant_le {p : Fin V → ℝ} (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (u : Fin V → ℝ) :
    Real.log (∑ i, p i * Real.exp (u i)) - ∑ i, p i * u i ≤ 1 / 2 * (u ⬝ᵥ u) := by
  set Φ : ℝ → ℝ := fun x => ∑ i, p i * Real.exp (x * u i) with hΦ
  set Φ₁ : ℝ → ℝ := fun x => ∑ i, p i * (Real.exp (x * u i) * u i) with hΦ₁
  have hpos : ∀ x, 0 < Φ x := fun x => sum_pos (fun i _ => mul_pos (hp i) (Real.exp_pos _)) ⟨0, mem_univ 0⟩
  have he : ∀ i x, HasDerivAt (fun x => Real.exp (x * u i)) (Real.exp (x * u i) * u i) x := fun i x => by
    simpa using (hasDerivAt_mul_const (u i)).exp
  have hΦd : ∀ x, HasDerivAt Φ (Φ₁ x) x := fun x =>
    HasDerivAt.fun_sum fun i _ => (he i x).const_mul (p i)
  have hΦ₁d : ∀ x, HasDerivAt Φ₁ (∑ i, p i * (Real.exp (x * u i) * u i * u i)) x := fun x =>
    HasDerivAt.fun_sum fun i _ => ((he i x).mul_const (u i)).const_mul (p i)
  set q : ℝ → Fin V → ℝ := fun x i => p i * Real.exp (x * u i) / Φ x with hq
  have hq0 : ∀ x i, 0 ≤ q x i := fun x i => div_nonneg (mul_nonneg (hp i).le (Real.exp_pos _).le) (hpos x).le
  have hq1 : ∀ x, ∑ i, q x i = 1 := fun x => by
    simp only [hq, ← sum_div]; exact div_self (hpos x).ne'
  set G : ℝ → ℝ := fun x => x * (u ⬝ᵥ u) + ∑ i, p i * u i - Φ₁ x / Φ x with hG
  have hGd : ∀ x, HasDerivAt G (u ⬝ᵥ u - hessQ (q x) u) x := fun x => by
    have h1 := (((hasDerivAt_mul_const (u ⬝ᵥ u)).add_const (∑ i, p i * u i))).sub
      ((hΦ₁d x).div (hΦd x) (hpos x).ne')
    refine h1.congr_deriv ?_
    have e1 : ∑ i, q x i * u i ^ 2 = (∑ i, p i * (Real.exp (x * u i) * u i * u i)) / Φ x := by
      rw [sum_div]; exact sum_congr rfl fun i _ => by simp only [hq]; ring
    have e2 : ∑ i, q x i * u i = Φ₁ x / Φ x := by
      simp only [hΦ₁]; rw [sum_div]; exact sum_congr rfl fun i _ => by simp only [hq]; ring
    have := (hpos x).ne'
    rw [hessQ, e1, e2]; field_simp
  have hGm : Monotone G := monotone_of_deriv_nonneg (fun x => (hGd x).differentiableAt) fun x => by
    rw [(hGd x).deriv]; linarith [hessQ_le (hq0 x) (hq1 x) u]
  have hΦ0 : Φ 0 = 1 := by simp [hΦ, hs]
  have hG0 : G 0 = 0 := by simp [hG, hΦ0, hΦ₁]
  set F : ℝ → ℝ := fun x => x ^ 2 / 2 * (u ⬝ᵥ u) + x * ∑ i, p i * u i - Real.log (Φ x) with hF
  have hFd : ∀ x, HasDerivAt F (G x) x := fun x => by
    have h1 := ((((hasDerivAt_pow 2 x).div_const 2).mul_const (u ⬝ᵥ u)).add
      (hasDerivAt_mul_const (∑ i, p i * u i))).sub ((hΦd x).log (hpos x).ne')
    exact h1.congr_deriv (by simp only [hG]; push_cast; ring)
  have hFm : MonotoneOn F (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (hFd x).continuousAt.continuousWithinAt)
      (fun x _ => (hFd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [(hFd x).deriv, ← hG0]; exact hGm (by simpa using interior_subset hx)
  have hF0 : F 0 = 0 := by simp [hF, hΦ0]
  have h1 : 0 ≤ F 1 := hF0 ▸ hFm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 zero_le_one) zero_le_one
  simp only [hF, hΦ, one_mul] at h1
  linarith

/-- **Global (non-asymptotic) bound** `D_KL ≤ (β²/2) ‖E u‖₂²`. -/
theorem kl_le (β : ℝ) (E : Matrix (Fin V) (Fin d) ℝ) (z : Fin V → ℝ) (u : Fin d → ℝ) :
    kl (gibbs β z) (gibbs β (z + E *ᵥ u)) ≤ β ^ 2 / 2 * ((E *ᵥ u) ⬝ᵥ (E *ᵥ u)) := by
  rw [kl_eq]
  refine (cumulant_le (gibbs_pos β z) (gibbs_sum β z) fun i => β * (E *ᵥ u) i).trans (le_of_eq ?_)
  simp only [dotProduct, mul_sum]; exact sum_congr rfl fun i _ => by ring

/-- Explicit cubic remainder: if every `|v i| ≤ M ≤ 1/4` the cumulant is its variance half up to `4 M³`. -/
lemma cumulant_second_order {p : Fin V → ℝ} (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) {v : Fin V → ℝ} {M : ℝ}
    (hM : M ≤ 1 / 4) (hv : ∀ i, |v i| ≤ M) :
    |Real.log (∑ i, p i * Real.exp (v i)) - ∑ i, p i * v i - 1 / 2 * hessQ p v| ≤ 4 * M ^ 3 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hv 0)
  set μ := ∑ i, p i * v i with hμ
  set m := ∑ i, p i * v i ^ 2 with hm
  set a := ∑ i, p i * Real.exp (v i) - 1 with ha
  have avg : ∀ (f : Fin V → ℝ) (C : ℝ), (∀ i, |f i| ≤ C) → |∑ i, p i * f i| ≤ C := fun f C hf => by
    calc |∑ i, p i * f i| ≤ ∑ i, |p i * f i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, p i * C := sum_le_sum fun i _ => by
          rw [abs_mul, abs_of_pos (hp i)]; exact mul_le_mul_of_nonneg_left (hf i) (hp i).le
      _ = C := by rw [← sum_mul, hs, one_mul]
  have hμM : |μ| ≤ M := avg v M hv
  have hmM : |m| ≤ M ^ 2 := avg _ _ fun i => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
  have hρ : |a - μ - m / 2| ≤ 2 / 9 * M ^ 3 := by
    have e : a - μ - m / 2 = ∑ i, p i * (Real.exp (v i) - (1 + v i + v i ^ 2 / 2)) := by
      have h1 : ∀ i, p i * (Real.exp (v i) - (1 + v i + v i ^ 2 / 2)) =
          p i * Real.exp (v i) - p i - p i * v i - p i * v i ^ 2 / 2 := fun i => by ring
      simp only [h1, sum_sub_distrib, hs, ← sum_div, ha, hμ, hm]
    rw [e]
    refine avg _ _ fun i => ?_
    have h1 := Real.exp_bound (x := v i) (by linarith [hv i]) (n := 3) (by norm_num)
    have e2 : ∑ j ∈ range 3, v i ^ j / (j.factorial : ℝ) = 1 + v i + v i ^ 2 / 2 := by
      norm_num [sum_range_succ, Nat.factorial]
    rw [e2] at h1
    refine h1.trans ?_
    have h2 : |v i| ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (hv i) 3
    norm_num [Nat.factorial]; linarith
  have hM2 : M ^ 2 ≤ M / 4 := by nlinarith
  have hM3 : M ^ 3 ≤ M ^ 2 / 4 := by nlinarith [sq_nonneg M]
  have hM3' : 0 ≤ M ^ 3 := by positivity
  obtain ⟨r1, r2⟩ := abs_le.1 hρ
  obtain ⟨u1, u2⟩ := abs_le.1 hμM
  obtain ⟨w1, w2⟩ := abs_le.1 hmM
  have ha1 : |a| ≤ 6 / 5 * M := abs_le.2 ⟨by linarith, by linarith⟩
  have ha2 : |a| < 1 := by linarith
  have hlog := Real.abs_log_sub_add_sum_range_le (x := -a) (by rwa [abs_neg]) 2
  have e3 : (∑ j ∈ range 2, (-a) ^ (j + 1) / ((j : ℝ) + 1)) + Real.log (1 - -a) =
      Real.log (1 + a) - a + a ^ 2 / 2 := by
    norm_num [sum_range_succ]; ring
  rw [e3, abs_neg] at hlog
  have hlog' : |Real.log (1 + a) - a + a ^ 2 / 2| ≤ 5 / 2 * M ^ 3 := by
    refine hlog.trans ?_
    have h1 : 7 / 10 ≤ 1 - |a| := by linarith
    have h2 : |a| ^ 3 ≤ (6 / 5 * M) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) ha1 3
    rw [div_le_iff₀ (by linarith)]
    norm_num at h2 ⊢
    nlinarith
  have hsq : |a ^ 2 / 2 - μ ^ 2 / 2| ≤ 5 / 4 * M ^ 3 := by
    have e : a ^ 2 / 2 - μ ^ 2 / 2 = (a - μ) * (a + μ) / 2 := by ring
    have h1 : |a - μ| ≤ M ^ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : |a + μ| ≤ 5 / 2 * M := by
      obtain ⟨x1, x2⟩ := abs_le.1 ha1; exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [e, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    nlinarith
  have e4 : ∑ i, p i * Real.exp (v i) = 1 + a := by rw [ha]; ring
  have e5 : Real.log (1 + a) - μ - 1 / 2 * hessQ p v =
      (Real.log (1 + a) - a + a ^ 2 / 2) + (a - μ - m / 2) - (a ^ 2 / 2 - μ ^ 2 / 2) := by
    unfold hessQ; rw [← hμ, ← hm]; ring
  rw [e4, e5]
  obtain ⟨s1, s2⟩ := abs_le.1 hlog'
  obtain ⟨t1, t2⟩ := abs_le.1 hsq
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Second-order identity** `D_KL = ½ uᵀ F_β u + O(‖u‖³)` as `u → 0`. -/
theorem kl_second_order (β : ℝ) (E : Matrix (Fin V) (Fin d) ℝ) (z : Fin V → ℝ) :
    (fun u : Fin d → ℝ => kl (gibbs β z) (gibbs β (z + E *ᵥ u)) - 1 / 2 * (u ⬝ᵥ (fisher β E z *ᵥ u)))
      =O[nhds 0] fun u => ‖u‖ ^ 3 := by
  set B := |β| * ∑ i, ∑ j, |E i j| with hB
  have hB0 : 0 ≤ B := mul_nonneg (abs_nonneg _) (sum_nonneg fun i _ => sum_nonneg fun j _ => abs_nonneg _)
  have hbound : ∀ (u : Fin d → ℝ) i, |β * (E *ᵥ u) i| ≤ B * ‖u‖ := fun u i => by
    rw [abs_mul, hB, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |(E *ᵥ u) i| ≤ ∑ j, |E i j * u j| := abs_sum_le_sum_abs (fun j => E i j * u j) univ
      _ ≤ ∑ j, |E i j| * ‖u‖ := sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u j) (abs_nonneg _)
      _ = (∑ j, |E i j|) * ‖u‖ := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (single_le_sum (f := fun i => ∑ j, |E i j|) (fun i _ => sum_nonneg fun j _ => abs_nonneg _) (mem_univ i))
          (norm_nonneg u)
  refine Asymptotics.IsBigO.of_bound (4 * B ^ 3) ?_
  have hev : ∀ᶠ u : Fin d → ℝ in nhds 0, B * ‖u‖ < 1 / 4 := by
    have : Filter.Tendsto (fun u : Fin d → ℝ => B * ‖u‖) (nhds 0) (nhds (B * ‖(0 : Fin d → ℝ)‖)) :=
      (continuous_const.mul continuous_norm).tendsto 0
    rw [norm_zero, mul_zero] at this
    exact this.eventually_lt_const (by norm_num)
  filter_upwards [hev] with u hu
  have h := cumulant_second_order (gibbs_pos β z) (gibbs_sum β z) hu.le (hbound u)
  rw [kl_eq, fisher_quad, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖u‖ ^ 3)]
  refine h.trans (le_of_eq ?_)
  ring

end Gibbs

/-! ## A.3 The optimal budget -/
section Budget
variable {ι : Type*} [Fintype ι] {κ τ : ι → ℝ} {γ e : ℝ}

/-- `S = ∑ τ (κ/τ)^(1/(γ+1))`. -/
noncomputable def budgetS (κ τ : ι → ℝ) (γ : ℝ) : ℝ := ∑ s, τ s * (κ s / τ s) ^ (1 / (γ + 1))

/-- **Closed-form optimal budget** `ε*_l = ε_tot (κ_l/τ_l)^(1/(γ+1)) / S`. -/
noncomputable def optBudget (κ τ : ι → ℝ) (γ e : ℝ) (l : ι) : ℝ :=
  e * (κ l / τ l) ^ (1 / (γ + 1)) / budgetS κ τ γ

/-- Total compression cost `∑ κ_l ε_l^(-γ)`. -/
noncomputable def cost (κ : ι → ℝ) (γ : ℝ) (ε : ι → ℝ) : ℝ := ∑ l, κ l * ε l ^ (-γ)

omit [Fintype ι] in
/-- Tangent line of the convex function `x ↦ x^(-γ)`, strict away from the contact point. -/
lemma tangent (hγ : 0 < γ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y ^ (-γ) - γ * y ^ (-γ - 1) * (x - y) ≤ x ^ (-γ) ∧
      (x ≠ y → y ^ (-γ) - γ * y ^ (-γ - 1) * (x - y) < x ^ (-γ)) := by
  have ht : 0 < x / y := div_pos hx hy
  have hyp : 0 < y ^ (-γ) := Real.rpow_pos_of_pos hy _
  have e1 : x ^ (-γ) = y ^ (-γ) * Real.exp (-γ * Real.log (x / y)) := by
    conv_lhs => rw [show x = y * (x / y) by field_simp, Real.mul_rpow hy.le ht.le]
    rw [Real.rpow_def_of_pos ht, mul_comm (Real.log _)]
  have e2 : y ^ (-γ) - γ * y ^ (-γ - 1) * (x - y) = y ^ (-γ) * (1 - γ * (x / y - 1)) := by
    rw [Real.rpow_sub_one hy.ne']; field_simp
  have h1 := Real.add_one_le_exp (-γ * Real.log (x / y))
  rw [e1, e2]
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ hyp.le
    nlinarith [Real.log_le_sub_one_of_pos ht]
  · intro hne
    refine mul_lt_mul_of_pos_left ?_ hyp
    have : x / y ≠ 1 := fun h => hne ((div_eq_one_iff_eq hy.ne').1 h)
    nlinarith [Real.log_lt_sub_one_of_pos ht this]

variable [Nonempty ι]

lemma budgetS_pos (hκ : ∀ l, 0 < κ l) (hτ : ∀ l, 0 < τ l) : 0 < budgetS κ τ γ :=
  sum_pos (fun s _ => mul_pos (hτ s) (Real.rpow_pos_of_pos (div_pos (hκ s) (hτ s)) _)) univ_nonempty

lemma optBudget_pos (hκ : ∀ l, 0 < κ l) (hτ : ∀ l, 0 < τ l) (he : 0 < e) (l : ι) : 0 < optBudget κ τ γ e l :=
  div_pos (mul_pos he (Real.rpow_pos_of_pos (div_pos (hκ l) (hτ l)) _)) (budgetS_pos hκ hτ)

/-- The optimal budget spends the whole divergence allowance. -/
theorem optBudget_spent (hκ : ∀ l, 0 < κ l) (hτ : ∀ l, 0 < τ l) : ∑ l, τ l * optBudget κ τ γ e l = e := by
  have hS := (budgetS_pos (γ := γ) hκ hτ).ne'
  have : ∀ l, τ l * optBudget κ τ γ e l = e / budgetS κ τ γ * (τ l * (κ l / τ l) ^ (1 / (γ + 1))) :=
    fun l => by unfold optBudget; ring
  simp only [this, ← mul_sum]
  exact div_mul_cancel₀ e hS

/-- KKT stationarity: `κ_l ε*_l^(-γ-1) = (S/ε_tot)^(γ+1) τ_l`. -/
lemma kkt (hκ : ∀ l, 0 < κ l) (hτ : ∀ l, 0 < τ l) (hγ : 0 < γ) (he : 0 < e) (l : ι) :
    κ l * optBudget κ τ γ e l ^ (-γ - 1) = (budgetS κ τ γ / e) ^ (γ + 1) * τ l := by
  have hS := budgetS_pos (γ := γ) hκ hτ
  have hr : 0 < κ l / τ l := div_pos (hκ l) (hτ l)
  have hg : γ + 1 ≠ 0 := by linarith
  have h1 : optBudget κ τ γ e l = (κ l / τ l) ^ (1 / (γ + 1)) / (budgetS κ τ γ / e) := by
    unfold optBudget; field_simp
  have h2 : ((κ l / τ l) ^ (1 / (γ + 1))) ^ (γ + 1) = κ l / τ l := by
    rw [← Real.rpow_mul hr.le, one_div_mul_cancel hg, Real.rpow_one]
  have hp : 0 < (κ l / τ l) ^ (1 / (γ + 1)) := Real.rpow_pos_of_pos hr _
  have hq : 0 < budgetS κ τ γ / e := div_pos hS he
  rw [h1, show -γ - 1 = -(γ + 1) by ring, Real.rpow_neg (div_pos hp hq).le, Real.div_rpow hp.le hq.le, h2]
  have := (hκ l).ne'; have := (hτ l).ne'; have := (Real.rpow_pos_of_pos hq (γ + 1)).ne'
  field_simp

/-- **A.3 Global optimality and uniqueness**, by the tangent-line (weak duality) argument. -/
theorem optBudget_optimal (hκ : ∀ l, 0 < κ l) (hτ : ∀ l, 0 < τ l) (hγ : 0 < γ) (he : 0 < e) {ε : ι → ℝ}
    (hε : ∀ l, 0 < ε l) (hc : ∑ l, τ l * ε l ≤ e) :
    cost κ γ (optBudget κ τ γ e) ≤ cost κ γ ε ∧
      (ε ≠ optBudget κ τ γ e → cost κ γ (optBudget κ τ γ e) < cost κ γ ε) := by
  set o := optBudget κ τ γ e with ho
  have hopos := fun l => optBudget_pos (γ := γ) hκ hτ he l
  set c := (budgetS κ τ γ / e) ^ (γ + 1) with hcdef
  have hc0 : 0 < c := Real.rpow_pos_of_pos (div_pos (budgetS_pos hκ hτ) he) _
  have hlin : ∑ l, κ l * (o l ^ (-γ) - γ * o l ^ (-γ - 1) * (ε l - o l)) =
      cost κ γ o + γ * c * (e - ∑ l, τ l * ε l) := by
    have : ∀ l, κ l * (o l ^ (-γ) - γ * o l ^ (-γ - 1) * (ε l - o l)) =
        κ l * o l ^ (-γ) - γ * c * (τ l * ε l) + γ * c * (τ l * o l) := fun l => by
      have := kkt hκ hτ hγ he l
      rw [← ho, ← hcdef] at this
      linear_combination (-γ * (ε l - o l)) * this
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [ho, optBudget_spent hκ hτ, cost]; ring
  have hge : 0 ≤ γ * c * (e - ∑ l, τ l * ε l) := mul_nonneg (by positivity) (by linarith)
  constructor
  · calc cost κ γ o ≤ ∑ l, κ l * (o l ^ (-γ) - γ * o l ^ (-γ - 1) * (ε l - o l)) := by rw [hlin]; linarith
      _ ≤ cost κ γ ε := sum_le_sum fun l _ =>
          mul_le_mul_of_nonneg_left (tangent hγ (hε l) (hopos l)).1 (hκ l).le
  · intro hne
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
    calc cost κ γ o ≤ ∑ l, κ l * (o l ^ (-γ) - γ * o l ^ (-γ - 1) * (ε l - o l)) := by rw [hlin]; linarith
      _ < cost κ γ ε := sum_lt_sum
          (fun l _ => mul_le_mul_of_nonneg_left (tangent hγ (hε l) (hopos l)).1 (hκ l).le)
          ⟨j, mem_univ j, mul_lt_mul_of_pos_left ((tangent hγ (hε j) (hopos j)).2 hj) (hκ j)⟩

/-- Minimal cost in closed form: `S^(γ+1) / ε_tot^γ`. -/
theorem optBudget_cost (hκ : ∀ l, 0 < κ l) (hτ : ∀ l, 0 < τ l) (hγ : 0 < γ) (he : 0 < e) :
    cost κ γ (optBudget κ τ γ e) = budgetS κ τ γ ^ (γ + 1) / e ^ γ := by
  have hS := budgetS_pos (γ := γ) hκ hτ
  have : ∀ l, κ l * optBudget κ τ γ e l ^ (-γ) =
      (budgetS κ τ γ / e) ^ (γ + 1) * (τ l * optBudget κ τ γ e l) := fun l => by
    have h := kkt hκ hτ hγ he l
    have ho := optBudget_pos (γ := γ) hκ hτ he l
    rw [show -γ = (-γ - 1) + 1 by ring, Real.rpow_add_one ho.ne', ← mul_assoc, h]; ring
  simp only [cost, this, ← mul_sum]
  rw [optBudget_spent hκ hτ, Real.div_rpow hS.le he.le, Real.rpow_add_one he.ne']
  have := (Real.rpow_pos_of_pos he γ).ne'
  field_simp

/-- **Strict gain over the uniform budget** whenever `τ/κ` is not constant. -/
theorem uniform_suboptimal (hκ : ∀ l, 0 < κ l) (hτ : ∀ l, 0 < τ l) (hγ : 0 < γ) (he : 0 < e)
    (hne : ∃ i j, τ i / κ i ≠ τ j / κ j) :
    cost κ γ (optBudget κ τ γ e) < cost κ γ (fun _ => e / ∑ s, τ s) := by
  have hT : 0 < ∑ s, τ s := sum_pos (fun s _ => hτ s) univ_nonempty
  refine (optBudget_optimal hκ hτ hγ he (fun _ => div_pos he hT) ?_).2 fun h => ?_
  · rw [← sum_mul, mul_div_cancel₀ _ hT.ne']
  · obtain ⟨i, j, hij⟩ := hne
    have hS := (budgetS_pos (γ := γ) hκ hτ).ne'
    have h1 : optBudget κ τ γ e i = optBudget κ τ γ e j := (congrFun h i).symm.trans (congrFun h j)
    have h2 : (κ i / τ i) ^ (1 / (γ + 1)) = (κ j / τ j) ^ (1 / (γ + 1)) := by
      unfold optBudget at h1; field_simp at h1; simpa [one_div] using h1
    have h3 := (Real.rpow_left_inj (div_pos (hκ i) (hτ i)).le (div_pos (hκ j) (hτ j)).le
      (by positivity : 1 / (γ + 1) ≠ 0)).1 h2
    exact hij (by rw [← inv_div, h3, inv_div])

end Budget

/-! ## B. Witnesses -/

/-- **Witness 1.** An error of length 10 inside `ker E`: same decision, zero divergence. -/
theorem witness_null :
    let E : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 0; -1, 0]
    let h : Fin 2 → ℝ := ![1, 0]
    let h' : Fin 2 → ℝ := ![1, 10]
    E *ᵥ (h' - h) = 0 ∧ 10 ≤ √((h' - h) ⬝ᵥ (h' - h)) ∧ StrictArgmax (E *ᵥ h) 0 ∧ StrictArgmax (E *ᵥ h') 0 ∧
      ∀ β : ℝ, kl (gibbs β (E *ᵥ h)) (gibbs β (E *ᵥ h')) = 0 := by
  intro E h h'
  have e : E *ᵥ h' = E *ᵥ h := by
    ext i; fin_cases i <;> simp [E, h, h', mulVec, dotProduct, Fin.sum_univ_two]
  have ha : StrictArgmax (E *ᵥ h) 0 := by
    intro k hk
    fin_cases k
    · exact absurd rfl hk
    · norm_num [E, h, mulVec, dotProduct, Fin.sum_univ_two]
    · norm_num [E, h, mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨by rw [mulVec_sub, e, sub_self], ?_, ha, by rw [e]; exact ha, fun β => ?_⟩
  · refine Real.le_sqrt_of_sq_le ?_
    norm_num [h, h', dotProduct, Fin.sum_univ_two]
  · rw [e, kl]
    exact sum_eq_zero fun i _ => by rw [div_self (gibbs_pos β _ i).ne', Real.log_one, mul_zero]

/-- **Witness 2.** The shorter error flips the decision; the longer, margin-aligned one keeps it. -/
theorem witness_flip :
    let E : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; -1, -1]
    let h : Fin 2 → ℝ := ![1, 9/10]
    let uiso : Fin 2 → ℝ := ![-1/10, 1/10]
    let ualign : Fin 2 → ℝ := ![1, 0]
    √(uiso ⬝ᵥ uiso) < √(ualign ⬝ᵥ ualign) ∧ StrictArgmax (E *ᵥ h) 0 ∧
      StrictArgmax (E *ᵥ (h + uiso)) 1 ∧ ¬ StrictArgmax (E *ᵥ (h + uiso)) 0 ∧
      StrictArgmax (E *ᵥ (h + ualign)) 0 := by
  intro E h uiso ualign
  refine ⟨Real.sqrt_lt_sqrt (self_nonneg _) (by norm_num [uiso, ualign, dotProduct, Fin.sum_univ_two]),
    ?_, ?_, ?_, ?_⟩
  · intro k hk; fin_cases k
    · exact absurd rfl hk
    all_goals norm_num [E, h, mulVec, dotProduct, Fin.sum_univ_two]
  · intro k hk; fin_cases k
    · norm_num [E, h, uiso, mulVec, dotProduct, Fin.sum_univ_two]
    · exact absurd rfl hk
    · norm_num [E, h, uiso, mulVec, dotProduct, Fin.sum_univ_two]
  · intro H; have := H 1 (by decide)
    norm_num [E, h, uiso, mulVec, dotProduct, Fin.sum_univ_two] at this
  · intro k hk; fin_cases k
    · exact absurd rfl hk
    all_goals norm_num [E, h, ualign, mulVec, dotProduct, Fin.sum_univ_two]

noncomputable def τw : Fin 3 → ℝ := ![16, 4, 1]

/-- **Witness 3.** `τ = (16, 4, 1)`, `κ = 1`, `γ = 1`, `ε_tot = 1`: the optimum `(1/28, 1/14, 1/7)` costs 49,
the uniform budget costs 63, and both spend exactly 1. -/
theorem witness_budget :
    optBudget (fun _ => 1) τw 1 1 = ![1/28, 1/14, 1/7] ∧
    cost (fun _ => 1) 1 (optBudget (fun _ => 1) τw 1 1) = 49 ∧
    cost (fun _ : Fin 3 => 1) 1 (fun _ => 1 / ∑ s, τw s) = 63 ∧
    ∑ l, τw l * optBudget (fun _ => 1) τw 1 1 l = 1 ∧ ∑ l, τw l * (1 / ∑ s, τw s) = 1 := by
  have hτ : ∀ l, 0 < τw l := fun l => by fin_cases l <;> norm_num [τw]
  have hs : ∑ s, τw s = 21 := by norm_num [τw, Fin.sum_univ_three]
  have hS : budgetS (fun _ => 1) τw 1 = 7 := by
    simp only [budgetS, Fin.sum_univ_three, τw]; norm_num
  have ho : optBudget (fun _ => 1) τw 1 1 = ![1/28, 1/14, 1/7] := by
    have h1 : ∀ l, optBudget (fun _ => 1) τw 1 1 l = 1 * (1 / τw l) ^ (1 / ((1:ℝ) + 1)) / 7 := fun l => by
      rw [optBudget, hS]
    ext l; rw [h1]; fin_cases l <;> norm_num [τw]
  refine ⟨ho, ?_, ?_, optBudget_spent (fun _ => one_pos) hτ, ?_⟩
  · rw [ho, cost, Fin.sum_univ_three]; norm_num [Real.rpow_neg_one]
  · rw [hs, cost, Fin.sum_univ_three]; norm_num [Real.rpow_neg_one]
  · rw [← sum_mul, hs]; norm_num

/-- Everything in Problem 1. -/
theorem problem1_main :
    -- A.1: criterion and exact largest ball
    (∀ (V d : ℕ) (E : Matrix (Fin V) (Fin d) ℝ) (h : Fin d → ℝ) (i : Fin V),
      (∀ h', StrictArgmax (E *ᵥ h') i ↔ ∀ k, k ≠ i → (h - h') ⬝ᵥ (E i - E k) < margin E h i k) ∧
      (StrictArgmax (E *ᵥ h) i → ∀ hne : (univ.erase i).Nonempty,
        IsGreatest {r : ℝ | 0 < r ∧ ∀ w : Fin d → ℝ, w ⬝ᵥ w < r ^ 2 → StrictArgmax (E *ᵥ (h + w)) i}
          ((univ.erase i).inf' hne fun k => margin E h i k / √((E i - E k) ⬝ᵥ (E i - E k))))) ∧
    -- A.2: transport, pullback, second-order identity, global bound
    (∀ (d : ℕ) (A : ℕ → Matrix (Fin d) (Fin d) ℝ) (δ u : ℕ → Fin d → ℝ), u 0 = 0 →
      (∀ l, u (l + 1) = A l *ᵥ u l + δ l) →
      ∀ L, u L = ∑ l ∈ range L, flow A (l + 1) (L - (l + 1)) *ᵥ δ l) ∧
    (∀ (V d : ℕ) [NeZero V] (β : ℝ) (E : Matrix (Fin V) (Fin d) ℝ) (z : Fin V → ℝ),
      (∀ (J : Matrix (Fin d) (Fin d) ℝ) (δ : Fin d → ℝ),
        δ ⬝ᵥ (pullback β E z J *ᵥ δ) = (J *ᵥ δ) ⬝ᵥ (fisher β E z *ᵥ (J *ᵥ δ)) ∧
          0 ≤ δ ⬝ᵥ (pullback β E z J *ᵥ δ)) ∧
      ((fun u : Fin d → ℝ => kl (gibbs β z) (gibbs β (z + E *ᵥ u)) - 1 / 2 * (u ⬝ᵥ (fisher β E z *ᵥ u)))
        =O[nhds 0] fun u => ‖u‖ ^ 3) ∧
      ∀ u : Fin d → ℝ, kl (gibbs β z) (gibbs β (z + E *ᵥ u)) ≤ β ^ 2 / 2 * ((E *ᵥ u) ⬝ᵥ (E *ᵥ u))) ∧
    -- A.3: optimal budget
    (∀ (L : ℕ) [NeZero L] (κ τ : Fin L → ℝ) (γ e : ℝ), (∀ l, 0 < κ l) → (∀ l, 0 < τ l) → 0 < γ → 0 < e →
      ∑ l, τ l * optBudget κ τ γ e l = e ∧
      (∀ ε : Fin L → ℝ, (∀ l, 0 < ε l) → ∑ l, τ l * ε l ≤ e →
        cost κ γ (optBudget κ τ γ e) ≤ cost κ γ ε ∧
          (ε ≠ optBudget κ τ γ e → cost κ γ (optBudget κ τ γ e) < cost κ γ ε)) ∧
      cost κ γ (optBudget κ τ γ e) = budgetS κ τ γ ^ (γ + 1) / e ^ γ ∧
      ((∃ i j, τ i / κ i ≠ τ j / κ j) →
        cost κ γ (optBudget κ τ γ e) < cost κ γ (fun _ => e / ∑ s, τ s))) ∧
    -- the criterion with the brief's sign is false
    type_of% stated_criterion_false ∧
    -- B: the three witnesses
    type_of% witness_null ∧ type_of% witness_flip ∧ type_of% witness_budget := by
  refine ⟨fun V d E h i => ⟨fun h' => argmax_iff E h h' i, fun hi hne => ball_radius E h i hi hne⟩,
    fun d A δ u h0 hu L => transport A δ u h0 hu L,
    fun V d _ β E z => ⟨fun J δ => pullback_quad β E z J δ, kl_second_order β E z, kl_le β E z⟩,
    fun L _ κ τ γ e hκ hτ hγ he => ⟨optBudget_spent hκ hτ, fun ε hε hc => optBudget_optimal hκ hτ hγ he hε hc,
      optBudget_cost hκ hτ hγ he, uniform_suboptimal hκ hτ hγ he⟩, stated_criterion_false, witness_null, witness_flip,
    witness_budget⟩

end MarginBudget

#print axioms MarginBudget.problem1_main
#print axioms MarginBudget.stated_criterion_false
#print axioms MarginBudget.ellipsoid_iff
#print axioms MarginBudget.witness_null
#print axioms MarginBudget.witness_flip
