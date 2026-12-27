import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# Closed-Form Second-Order Curvature-Coupled Error Cancellation in Composed C² Maps

This file formalizes:
1. **Exact Taylor expansions & global remainder bounds** for concrete `C^∞` scalar maps
   with nonzero curvature:
   - `psi2 t = t ^ 2 / (1 + t ^ 2)` (with `psi2'' 0 = 2`, global `|psi2''| ≤ 2`, `|psi2'''| ≤ 6`,
     plus exact rational second-order remainder identity `psi2_taylor2_exact`),
   - `Real.arctan` (with `arctan'' 1 = -1/2`, global `|arctan''| ≤ 1`, `|arctan'''| ≤ 2`).
2. **General `(n, r, N)` closed-form curvature-coupled compensation** via a single-step
   spectral majorization–minimization (MM) weighted reduced-rank regression update incorporating
   both the first-order Jacobian `Dψ₂` and the second-order curvature `D²ψ₂` coupled to the
   residual covariance of `δ_i = ψ₁(Ã₁ x_i) - ψ₁(A₁ x_i)`.
   - Exact algebraic decomposition of `G_k = ∑_i s_{i,k} r⁰_{i,k}` into Jacobian-weighted bias,
     `(3/2) * g * h * e₀²` curvature-variance bias, and `(1/2) * h² * e₀³` skewness bias.
   - Exact residual covariance decomposition in terms of `δ_i - δ̄`.
   - Exact bias–variance majorizer gain identity
     `quadLoss(A_first, b_first) - quadLoss(A_curv, b_curv) = biasGain + matGain + slackGain`.
   - **Strict dominance theorem on the true nonlinear output loss `L_out`:**
     `L_out(A_first, b_first) - L_out(A_curv, b_curv) ≥ totalGain - taylorRemBound`,
     hence `totalGain > taylorRemBound → A_curv.rank ≤ r ∧ L_out(A_curv, b_curv) < L_out(A_first, b_first)`.
   - Also formalizes the closed-form `(3/2)` curvature-coupled bias-only update.
3. **Explicit closed-form `2 × 2` rank-1 reduced-rank regression (`closedFormRRR2`)** using the
   exact Cayley–Hamilton inverse square root `invSqrt2` and exact closed-form `2 × 2` rank-1 SVD
   `bestRank1Approx2`, with zero iterative solvers, proving `Matrix.rank ≤ 1` and global
   optimality over **all** `B : Matrix (Fin 2) (Fin 2) ℝ` with `B.rank ≤ 1`.
4. **Concrete finite witness (`n = 2, r = 1, N = 3`)** with `ψ₁ = ψ₂ = t² / (1 + t²)`,
   full-rank `A₁`, `A₂`, rank-1 `Ã₁`, full-rank positive-definite covariance `Σ_{ytyt}`,
   genuine rank-2 → rank-1 truncation (`σ₂ > 0`), nonzero drift `δ_i ≠ 0` for all `i`,
   high curvature `|ψ₂''(u_{i,k})| ≥ 1/10` everywhere, strictly updated `Ã₂_curv ≠ Ã₂_first`
   and `b̃₂_curv ≠ b̃₂_first`, `Ã₂_curv.rank ≤ 1`, and a fully kernel-checked proof of
   `L_out Ã₂_curv b̃₂_curv < L_out Ã₂_first b̃₂_first`.

All proofs use zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms.
-/

noncomputable section

namespace CurvComp

open scoped BigOperators Matrix
open Matrix Finset

/-! ## Section 1: General C³ Taylor Remainder Bounds & Concrete Nonlinearities -/

/-- General global Lipschitz bound from a uniform derivative bound. -/
lemma abs_sub_le_of_deriv_abs_le {f f' : ℝ → ℝ} {C : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hC : ∀ x, |f' x| ≤ C) (a b : ℝ) :
    |f b - f a| ≤ C * |b - a| := by
  have hdiff : Differentiable ℝ f := fun x => (hf x).differentiableAt
  have hcont : Continuous f := hdiff.continuous
  have h1 : Monotone (fun x => C * x - f x) := by
    apply monotone_of_deriv_nonneg
    · exact (differentiable_id.const_mul C).sub hdiff
    · intro x
      have hd : HasDerivAt (fun x => C * x - f x) (C - f' x) x :=
        ((hasDerivAt_id x).const_mul C).sub (hf x) |>.congr_deriv (by ring)
      rw [hd.deriv]
      have := (abs_le.mp (hC x)).2
      linarith
  have h2 : Monotone (fun x => C * x + f x) := by
    apply monotone_of_deriv_nonneg
    · exact (differentiable_id.const_mul C).add hdiff
    · intro x
      have hd : HasDerivAt (fun x => C * x + f x) (C + f' x) x :=
        ((hasDerivAt_id x).const_mul C).add (hf x) |>.congr_deriv (by ring)
      rw [hd.deriv]
      have := (abs_le.mp (hC x)).1
      linarith
  by_cases hab : a ≤ b
  · have m1 := h1 hab
    have m2 := h2 hab
    dsimp only at m1 m2
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · push_neg at hab
    have m1 := h1 hab.le
    have m2 := h2 hab.le
    dsimp only at m1 m2
    rw [abs_of_neg (sub_neg.mpr hab)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Helper for non-negative `h`: if `|g' t| ≤ q' t` on `[0, ∞)` and `g 0 = q 0 = 0`, then `|g h| ≤ q h`. -/
private lemma abs_le_of_deriv_abs_le_nonneg {g g' q q' : ℝ → ℝ}
    (hg : ∀ t, HasDerivAt g (g' t) t)
    (hq : ∀ t, HasDerivAt q (q' t) t)
    (hg0 : g 0 = 0) (hq0 : q 0 = 0)
    (hbd : ∀ t, 0 ≤ t → |g' t| ≤ q' t) {h : ℝ} (hh : 0 ≤ h) :
    |g h| ≤ q h := by
  have hgd : Differentiable ℝ g := fun t => (hg t).differentiableAt
  have hqd : Differentiable ℝ q := fun t => (hq t).differentiableAt
  have hm1 : MonotoneOn (fun t => q t - g t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (hqd.sub hgd).continuous.continuousOn
    · exact (hqd.sub hgd).differentiableOn
    · intro t ht
      rw [interior_Ici] at ht
      rw [((hq t).sub (hg t)).deriv]
      have := (abs_le.mp (hbd t ht.le)).2
      linarith
  have hm2 : MonotoneOn (fun t => q t + g t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (hqd.add hgd).continuous.continuousOn
    · exact (hqd.add hgd).differentiableOn
    · intro t ht
      rw [interior_Ici] at ht
      rw [((hq t).add (hg t)).deriv]
      have := (abs_le.mp (hbd t ht.le)).1
      linarith
  have e1 := hm1 (Set.left_mem_Ici) hh hh
  have e2 := hm2 (Set.left_mem_Ici) hh hh
  simp only [hg0, hq0, sub_zero, add_zero] at e1 e2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Global first-order Taylor remainder bound from a uniform second-derivative bound. -/
lemma taylor1_remainder_bound {f f' f'' : ℝ → ℝ} {M₂ : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hM₂ : ∀ x, |f'' x| ≤ M₂) (u h : ℝ) :
    |f (u + h) - f u - f' u * h| ≤ (M₂ / 2) * h ^ 2 := by
  have haux : ∀ (s : ℝ), s = 1 ∨ s = -1 → ∀ t, 0 ≤ t →
      |f (u + s * t) - f u - f' u * (s * t)| ≤ (M₂ / 2) * t ^ 2 := by
    intro s hs t ht
    refine abs_le_of_deriv_abs_le_nonneg
      (g := fun x => f (u + s * x) - f u - f' u * (s * x))
      (g' := fun x => s * (f' (u + s * x) - f' u))
      (q := fun x => (M₂ / 2) * x ^ 2)
      (q' := fun x => M₂ * x) ?_ ?_ (by simp) (by simp) ?_ ht
    · intro x
      have hlin : HasDerivAt (fun x => u + s * x) s x := by
        simpa using (hasDerivAt_const x u).add ((hasDerivAt_id x).const_mul s)
      have h1 : HasDerivAt (fun x => f (u + s * x)) (f' (u + s * x) * s) x :=
        (hf (u + s * x)).comp x hlin
      have h2 : HasDerivAt (fun x => f' u * (s * x)) (f' u * s) x := by
        simpa [mul_assoc] using (hasDerivAt_id x).const_mul (f' u * s)
      exact ((h1.sub (hasDerivAt_const x (f u))).sub h2).congr_deriv (by ring)
    · intro x
      have := (hasDerivAt_pow 2 x).const_mul (M₂ / 2)
      exact this.congr_deriv (by ring)
    · intro x hx
      have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
      rw [abs_mul, hsabs, one_mul]
      have hlip := abs_sub_le_of_deriv_abs_le hf' hM₂ u (u + s * x)
      rw [show u + s * x - u = s * x by ring, abs_mul, hsabs, one_mul, abs_of_nonneg hx] at hlip
      exact hlip
  by_cases hh : 0 ≤ h
  · simpa using haux 1 (Or.inl rfl) h hh
  · push_neg at hh
    have := haux (-1) (Or.inr rfl) (-h) (by linarith)
    have eq1 : u + -1 * -h = u + h := by ring
    have eq2 : -1 * -h = h := by ring
    have eq3 : (-h) ^ 2 = h ^ 2 := by ring
    rw [eq1, eq2, eq3] at this
    exact this

/-- Global second-order Taylor remainder bound from a uniform third-derivative bound. -/
lemma taylor2_remainder_bound {f f' f'' f''' : ℝ → ℝ} {M₃ : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x, HasDerivAt f'' (f''' x) x)
    (hM₃ : ∀ x, |f''' x| ≤ M₃) (u h : ℝ) :
    |f (u + h) - f u - f' u * h - (1 / 2) * f'' u * h ^ 2| ≤ (M₃ / 6) * |h| ^ 3 := by
  have haux : ∀ (s : ℝ), s = 1 ∨ s = -1 → ∀ t, 0 ≤ t →
      |f (u + s * t) - f u - f' u * (s * t) - (1 / 2) * f'' u * (s * t) ^ 2| ≤ (M₃ / 6) * t ^ 3 := by
    intro s hs t ht
    refine abs_le_of_deriv_abs_le_nonneg
      (g := fun x => f (u + s * x) - f u - f' u * (s * x) - (1 / 2) * f'' u * (s * x) ^ 2)
      (g' := fun x => s * (f' (u + s * x) - f' u - f'' u * (s * x)))
      (q := fun x => (M₃ / 6) * x ^ 3)
      (q' := fun x => (M₃ / 2) * x ^ 2) ?_ ?_ (by simp) (by simp) ?_ ht
    · intro x
      have hlin : HasDerivAt (fun x => u + s * x) s x := by
        simpa using (hasDerivAt_const x u).add ((hasDerivAt_id x).const_mul s)
      have h1 : HasDerivAt (fun x => f (u + s * x)) (f' (u + s * x) * s) x :=
        (hf (u + s * x)).comp x hlin
      have h2 : HasDerivAt (fun x => f' u * (s * x)) (f' u * s) x := by
        simpa [mul_assoc] using (hasDerivAt_id x).const_mul (f' u * s)
      have h3 : HasDerivAt (fun x => (1 / 2) * f'' u * (s * x) ^ 2)
          ((1 / 2) * f'' u * (2 * (s * x) * s)) x := by
        have hp : HasDerivAt (fun x => s * x) s x := by
          simpa using (hasDerivAt_id x).const_mul s
        exact (hp.pow 2).const_mul ((1 / 2) * f'' u) |>.congr_deriv (by ring)
      exact (((h1.sub (hasDerivAt_const x (f u))).sub h2).sub h3).congr_deriv (by ring)
    · intro x
      exact ((hasDerivAt_pow 3 x).const_mul (M₃ / 6)).congr_deriv (by ring)
    · intro x _
      have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
      have hsq : (s * x) ^ 2 = x ^ 2 := by rcases hs with rfl | rfl <;> ring
      rw [abs_mul, hsabs, one_mul]
      have ht1 := taylor1_remainder_bound hf' hf'' hM₃ u (s * x)
      rw [hsq] at ht1
      exact ht1
  by_cases hh : 0 ≤ h
  · rw [abs_of_nonneg hh]
    simpa using haux 1 (Or.inl rfl) h hh
  · push_neg at hh
    rw [abs_of_neg hh]
    have := haux (-1) (Or.inr rfl) (-h) (by linarith)
    have eq1 : u + -1 * -h = u + h := by ring
    have eq2 : -1 * -h = h := by ring
    rw [eq1, eq2] at this
    exact this

/-- Bundled global C³ Taylor remainder bounds for a scalar nonlinearity `ψ`. -/
structure HasTaylorBounds (ψ dψ d2ψ : ℝ → ℝ) (M₂ M₃ : ℝ) : Prop where
  M₂_nonneg : 0 ≤ M₂
  M₃_nonneg : 0 ≤ M₃
  taylor1 : ∀ u h, |ψ (u + h) - ψ u - dψ u * h| ≤ (M₂ / 2) * h ^ 2
  d_taylor1 : ∀ u h, |dψ (u + h) - dψ u - d2ψ u * h| ≤ (M₃ / 2) * h ^ 2
  taylor2 : ∀ u h, |ψ (u + h) - ψ u - dψ u * h - (1 / 2) * d2ψ u * h ^ 2| ≤ (M₃ / 6) * |h| ^ 3

/-- Concrete C^∞ activation `ψ₂(t) = t² / (1 + t²)`, with maximum curvature `ψ₂''(0) = 2`. -/
def psi2 (t : ℝ) : ℝ := t ^ 2 / (1 + t ^ 2)
def psi2_d1 (t : ℝ) : ℝ := 2 * t / (1 + t ^ 2) ^ 2
def psi2_d2 (t : ℝ) : ℝ := 2 * (1 - 3 * t ^ 2) / (1 + t ^ 2) ^ 3
def psi2_d3 (t : ℝ) : ℝ := 24 * t * (t ^ 2 - 1) / (1 + t ^ 2) ^ 4

lemma one_add_sq_pos (t : ℝ) : 0 < 1 + t ^ 2 := by positivity

lemma psi2_hasDerivAt_1 (t : ℝ) : HasDerivAt psi2 (psi2_d1 t) t := by
  unfold psi2 psi2_d1
  have hden : 1 + t ^ 2 ≠ 0 := (one_add_sq_pos t).ne'
  have hnum : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hden_d : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t)
  exact (hnum.div hden_d hden).congr_deriv (by field_simp; ring)

lemma psi2_hasDerivAt_2 (t : ℝ) : HasDerivAt psi2_d1 (psi2_d2 t) t := by
  unfold psi2_d1 psi2_d2
  have hden : (1 + t ^ 2) ^ 2 ≠ 0 := by positivity
  have hnum : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have hden_d : HasDerivAt (fun x : ℝ => (1 + x ^ 2) ^ 2) (4 * t * (1 + t ^ 2)) t := by
    have hi : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t)
    exact (hi.pow 2).congr_deriv (by ring)
  exact (hnum.div hden_d hden).congr_deriv (by field_simp; ring)

lemma psi2_hasDerivAt_3 (t : ℝ) : HasDerivAt psi2_d2 (psi2_d3 t) t := by
  unfold psi2_d2 psi2_d3
  have hden : (1 + t ^ 2) ^ 3 ≠ 0 := by positivity
  have hnum : HasDerivAt (fun x : ℝ => 2 * (1 - 3 * x ^ 2)) (-12 * t) t := by
    have hsq : HasDerivAt (fun x : ℝ => 3 * x ^ 2) (6 * t) t :=
      ((hasDerivAt_pow 2 t).const_mul 3).congr_deriv (by ring)
    exact (((hasDerivAt_const t (1 : ℝ)).sub hsq).const_mul 2).congr_deriv (by ring)
  have hden_d : HasDerivAt (fun x : ℝ => (1 + x ^ 2) ^ 3) (6 * t * (1 + t ^ 2) ^ 2) t := by
    have hi : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t)
    exact (hi.pow 3).congr_deriv (by ring)
  exact (hnum.div hden_d hden).congr_deriv (by field_simp; ring)

lemma psi2_d2_zero : psi2_d2 0 = 2 := by
  unfold psi2_d2; norm_num

lemma abs_psi2_d1_le (t : ℝ) : |psi2_d1 t| ≤ 1 := by
  unfold psi2_d1
  rw [abs_div, abs_of_pos (by positivity : 0 < (1 + t ^ 2) ^ 2)]
  rw [div_le_one (by positivity)]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith [sq_nonneg (|t| - 1), sq_abs t, sq_nonneg t]

lemma abs_psi2_d2_le (t : ℝ) : |psi2_d2 t| ≤ 2 := by
  unfold psi2_d2
  rw [abs_div, abs_of_pos (by positivity : 0 < (1 + t ^ 2) ^ 3)]
  rw [div_le_iff₀ (by positivity)]
  have h1 : 2 * (1 - 3 * t ^ 2) ≤ 2 * (1 + t ^ 2) ^ 3 := by nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  have h2 : -(2 * (1 + t ^ 2) ^ 3) ≤ 2 * (1 - 3 * t ^ 2) := by nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  exact abs_le.mpr ⟨h2, h1⟩

lemma abs_psi2_d3_le (t : ℝ) : |psi2_d3 t| ≤ 6 := by
  unfold psi2_d3
  rw [abs_div, abs_of_pos (by positivity : 0 < (1 + t ^ 2) ^ 4)]
  rw [div_le_iff₀ (by positivity)]
  have hprod : 4 * |t| * |t ^ 2 - 1| ≤ (1 + t ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (|t ^ 2 - 1| - 2 * |t|), sq_abs (t ^ 2 - 1), sq_abs t]
  have hpow : (1 + t ^ 2) ^ 2 ≤ (1 + t ^ 2) ^ 4 := by
    nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  have habs : |24 * t * (t ^ 2 - 1)| = 6 * (4 * |t| * |t ^ 2 - 1|) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24)]; ring
  rw [habs]
  linarith

/-- Exact rational second-order Taylor remainder identity for `psi2`. -/
lemma psi2_taylor2_exact (u h : ℝ) :
    psi2 (u + h) - psi2 u - psi2_d1 u * h - (1 / 2) * psi2_d2 u * h ^ 2 =
      h ^ 3 * (4 * u ^ 3 + 3 * u ^ 2 * h - 4 * u - h) /
        ((1 + u ^ 2) ^ 3 * (1 + (u + h) ^ 2)) := by
  unfold psi2 psi2_d1 psi2_d2
  have h1 : 1 + u ^ 2 ≠ 0 := (one_add_sq_pos u).ne'
  have h2 : 1 + (u + h) ^ 2 ≠ 0 := (one_add_sq_pos (u + h)).ne'
  field_simp
  ring

theorem psi2_taylor2_bound (u h : ℝ) :
    |psi2 (u + h) - psi2 u - psi2_d1 u * h - (1 / 2) * psi2_d2 u * h ^ 2| ≤ |h| ^ 3 := by
  have := taylor2_remainder_bound psi2_hasDerivAt_1 psi2_hasDerivAt_2 psi2_hasDerivAt_3
    abs_psi2_d3_le u h
  linarith

theorem psi2_hasTaylorBounds : HasTaylorBounds psi2 psi2_d1 psi2_d2 2 6 where
  M₂_nonneg := by norm_num
  M₃_nonneg := by norm_num
  taylor1 := fun u h => by
    have := taylor1_remainder_bound psi2_hasDerivAt_1 psi2_hasDerivAt_2 abs_psi2_d2_le u h
    linarith
  d_taylor1 := fun u h => by
    have := taylor1_remainder_bound psi2_hasDerivAt_2 psi2_hasDerivAt_3 abs_psi2_d3_le u h
    linarith
  taylor2 := fun u h => by
    have := taylor2_remainder_bound psi2_hasDerivAt_1 psi2_hasDerivAt_2 psi2_hasDerivAt_3
      abs_psi2_d3_le u h
    linarith

/-- Bonus concrete instantiation: `Real.arctan` with global bounds `M₂ = 1, M₃ = 2`. -/
def arctan_d1 (t : ℝ) : ℝ := 1 / (1 + t ^ 2)
def arctan_d2 (t : ℝ) : ℝ := -2 * t / (1 + t ^ 2) ^ 2
def arctan_d3 (t : ℝ) : ℝ := (6 * t ^ 2 - 2) / (1 + t ^ 2) ^ 3

lemma arctan_hasDerivAt_1 (t : ℝ) : HasDerivAt Real.arctan (arctan_d1 t) t := by
  simpa [arctan_d1] using Real.hasDerivAt_arctan t

lemma arctan_hasDerivAt_2 (t : ℝ) : HasDerivAt arctan_d1 (arctan_d2 t) t := by
  unfold arctan_d1 arctan_d2
  have hden : 1 + t ^ 2 ≠ 0 := (one_add_sq_pos t).ne'
  have hden_d : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t)
  exact ((hasDerivAt_const t (1 : ℝ)).div hden_d hden).congr_deriv (by field_simp)

lemma arctan_hasDerivAt_3 (t : ℝ) : HasDerivAt arctan_d2 (arctan_d3 t) t := by
  unfold arctan_d2 arctan_d3
  have hden : (1 + t ^ 2) ^ 2 ≠ 0 := by positivity
  have hnum : HasDerivAt (fun x : ℝ => -2 * x) (-2) t := by
    simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
  have hden_d : HasDerivAt (fun x : ℝ => (1 + x ^ 2) ^ 2) (4 * t * (1 + t ^ 2)) t := by
    have hi : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t)
    exact (hi.pow 2).congr_deriv (by ring)
  exact (hnum.div hden_d hden).congr_deriv (by field_simp; ring)

lemma abs_arctan_d2_le (t : ℝ) : |arctan_d2 t| ≤ 1 := by
  unfold arctan_d2
  have h : -2 * t = -(2 * t) := by ring
  rw [h, abs_div, abs_neg, abs_of_pos (by positivity : 0 < (1 + t ^ 2) ^ 2)]
  rw [div_le_one (by positivity), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith [sq_nonneg (|t| - 1), sq_abs t, sq_nonneg t]

lemma abs_arctan_d3_le (t : ℝ) : |arctan_d3 t| ≤ 2 := by
  unfold arctan_d3
  rw [abs_div, abs_of_pos (by positivity : 0 < (1 + t ^ 2) ^ 3)]
  rw [div_le_iff₀ (by positivity)]
  have h1 : 6 * t ^ 2 - 2 ≤ 2 * (1 + t ^ 2) ^ 3 := by nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  have h2 : -(2 * (1 + t ^ 2) ^ 3) ≤ 6 * t ^ 2 - 2 := by nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  exact abs_le.mpr ⟨h2, h1⟩

theorem arctan_taylor2_bound (u h : ℝ) :
    |Real.arctan (u + h) - Real.arctan u - arctan_d1 u * h - (1 / 2) * arctan_d2 u * h ^ 2| ≤
      (1 / 3) * |h| ^ 3 := by
  have := taylor2_remainder_bound arctan_hasDerivAt_1 arctan_hasDerivAt_2 arctan_hasDerivAt_3
    abs_arctan_d3_le u h
  linarith

theorem arctan_hasTaylorBounds : HasTaylorBounds Real.arctan arctan_d1 arctan_d2 1 2 where
  M₂_nonneg := by norm_num
  M₃_nonneg := by norm_num
  taylor1 := fun u h =>
    taylor1_remainder_bound arctan_hasDerivAt_1 arctan_hasDerivAt_2 abs_arctan_d2_le u h
  d_taylor1 := fun u h =>
    taylor1_remainder_bound arctan_hasDerivAt_2 arctan_hasDerivAt_3 abs_arctan_d3_le u h
  taylor2 := fun u h =>
    taylor2_remainder_bound arctan_hasDerivAt_1 arctan_hasDerivAt_2 arctan_hasDerivAt_3
      abs_arctan_d3_le u h

/-! ## Section 2: General `(n, r, N)` Curvature-Coupled Error Cancellation Theory -/

variable {n N : ℕ}

/-- Coordinate-wise application of a scalar map `ψ : ℝ → ℝ`. -/
def mapVec (ψ : ℝ → ℝ) (v : Fin n → ℝ) : Fin n → ℝ := fun k => ψ (v k)

/-- Affine pre-activation `A y + b`. -/
def preAct (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  A.mulVec v + b

/-- True post-nonlinearity output objective `L_out(Ã₂, b̃₂)`. -/
def outputLoss (ψ₂ : ℝ → ℝ) (u yt : Fin N → Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ k : Fin n, (ψ₂ (u i k) - ψ₂ (preAct A b (yt i) k)) ^ 2

/-- Pre-nonlinearity linear mismatch objective `L_pre(Ã₂, b̃₂)`. -/
def preLoss (u yt : Fin N → Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ k : Fin n, (u i k - preAct A b (yt i) k) ^ 2

/-- Ensemble mean vector. -/
def meanVec (V : Fin N → Fin n → ℝ) : Fin n → ℝ :=
  fun k => (∑ i : Fin N, V i k) / (N : ℝ)

/-- Centered ensemble vectors. -/
def centered (V : Fin N → Fin n → ℝ) : Fin N → Fin n → ℝ :=
  fun i k => V i k - meanVec V k

/-- Empirical cross-covariance matrix `(1/N) ∑_i V_i W_iᵀ`. -/
def crossCovMat (V W : Fin N → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c => (∑ i : Fin N, V i r * W i c) / (N : ℝ)

/-- Empirical covariance matrix `(1/N) ∑_i V_i V_iᵀ`. -/
def covMat (V : Fin N → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  crossCovMat V V

/-- Optimal bias for a fixed matrix `A` and target `T`. -/
def optBias (T Y : Fin N → Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  fun k => meanVec T k - (A.mulVec (meanVec Y)) k

lemma sum_centered_eq_zero (hN : 0 < N) (V : Fin N → Fin n → ℝ) (k : Fin n) :
    ∑ i : Fin N, centered V i k = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [centered, meanVec, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma sum_mulVec_centered_eq_zero (hN : 0 < N) (A : Matrix (Fin n) (Fin n) ℝ)
    (Y : Fin N → Fin n → ℝ) (k : Fin n) :
    ∑ i : Fin N, (A.mulVec (centered Y i)) k = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.mul_sum, sum_centered_eq_zero hN Y j, mul_zero]

/-- Channel-weighted centered regression loss `∑_{i,k} W_k² (T_{c,i,k} - (A Y_{c,i})_k)²`. -/
def weightedCenteredLoss (W : Fin n → ℝ) (T Y : Fin N → Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin N, ∑ k : Fin n, (W k) ^ 2 * (centered T i k - (A.mulVec (centered Y i)) k) ^ 2

/-- Channel-weighted full affine regression loss `∑_{i,k} W_k² (T_{i,k} - (A Y_i + b)_k)²`. -/
def weightedFullLoss (W : Fin n → ℝ) (T Y : Fin N → Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ k : Fin n, (W k) ^ 2 * (T i k - preAct A b (Y i) k) ^ 2

/-- Exact bias–variance decomposition of `weightedFullLoss`. -/
lemma weightedFullLoss_decomp (hN : 0 < N) (W : Fin n → ℝ) (T Y : Fin N → Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    weightedFullLoss W T Y A b =
      weightedCenteredLoss W T Y A +
        (N : ℝ) * ∑ k : Fin n, (W k) ^ 2 * (optBias T Y A k - b k) ^ 2 := by
  unfold weightedFullLoss weightedCenteredLoss
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (f := fun i k =>
    (W k) ^ 2 * (centered T i k - (A.mulVec (centered Y i)) k) ^ 2),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  set c : ℝ := optBias T Y A k - b k
  have hpoint : ∀ i : Fin N,
      T i k - preAct A b (Y i) k = (centered T i k - (A.mulVec (centered Y i)) k) + c := by
    intro i
    have hmul : (A.mulVec (centered Y i)) k = (A.mulVec (Y i)) k - (A.mulVec (meanVec Y)) k := by
      simp only [Matrix.mulVec, dotProduct, centered, mul_sub, Finset.sum_sub_distrib]
    simp only [preAct, Pi.add_apply, centered, optBias, c, hmul]
    ring
  have hsum_zero : ∑ i : Fin N, (centered T i k - (A.mulVec (centered Y i)) k) = 0 := by
    rw [Finset.sum_sub_distrib, sum_centered_eq_zero hN T k,
      sum_mulVec_centered_eq_zero hN A Y k, sub_self]
  calc ∑ i : Fin N, (W k) ^ 2 * (T i k - preAct A b (Y i) k) ^ 2
      = ∑ i : Fin N, (W k) ^ 2 *
          ((centered T i k - (A.mulVec (centered Y i)) k) ^ 2 +
            2 * c * (centered T i k - (A.mulVec (centered Y i)) k) + c ^ 2) := by
          apply Finset.sum_congr rfl; intro i _; rw [hpoint i]; ring
    _ = ∑ i : Fin N, (W k) ^ 2 * (centered T i k - (A.mulVec (centered Y i)) k) ^ 2 +
        (W k) ^ 2 * (2 * c) * ∑ i : Fin N, (centered T i k - (A.mulVec (centered Y i)) k) +
        ∑ _i : Fin N, (W k) ^ 2 * c ^ 2 := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; congr 1
          apply Finset.sum_congr rfl; intro i _; ring
    _ = ∑ i : Fin N, (W k) ^ 2 * (centered T i k - (A.mulVec (centered Y i)) k) ^ 2 +
        (N : ℝ) * ((W k) ^ 2 * c ^ 2) := by
          rw [hsum_zero, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]

/-- Global rank-`≤ r` optimality predicate for `weightedCenteredLoss`. -/
def IsRankLeROpt (r : ℕ) (W : Fin n → ℝ) (T Y : Fin N → Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.rank ≤ r ∧ ∀ B : Matrix (Fin n) (Fin n) ℝ, B.rank ≤ r →
    weightedCenteredLoss W T Y A ≤ weightedCenteredLoss W T Y B

/-- Optimal first-order cross-covariant alignment on `L_pre` over all `(Ã₂, b̃₂)` with `rank Ã₂ ≤ r`. -/
def IsFirstOrderAligned (r : ℕ) (yt u : Fin N → Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) : Prop :=
  IsRankLeROpt r (fun _ => 1) u yt A ∧ b = optBias u yt A

theorem isFirstOrderAligned_global_min (hN : 0 < N) {r : ℕ} {yt u : Fin N → Fin n → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    (h : IsFirstOrderAligned r yt u A b) :
    A.rank ≤ r ∧ ∀ B : Matrix (Fin n) (Fin n) ℝ, ∀ b' : Fin n → ℝ, B.rank ≤ r →
      preLoss u yt A b ≤ preLoss u yt B b' := by
  refine ⟨h.1.1, fun B b' hB => ?_⟩
  have hpre : ∀ M v, preLoss u yt M v = weightedFullLoss (fun _ => 1) u yt M v := by
    intro M v; simp [preLoss, weightedFullLoss]
  rw [hpre, hpre, weightedFullLoss_decomp hN, weightedFullLoss_decomp hN, h.2]
  have hbias_zero : ∑ k : Fin n, (1 : ℝ) ^ 2 * (optBias u yt A k - optBias u yt A k) ^ 2 = 0 := by
    simp
  have hbias_nn : 0 ≤ (N : ℝ) * ∑ k : Fin n, (1 : ℝ) ^ 2 * (optBias u yt B k - b' k) ^ 2 := by
    positivity
  rw [hbias_zero, mul_zero, add_zero]
  linarith [h.1.2 B hB]

/-- Baseline pre-activation residual `e⁰_{i,k} = (A₁ yt_i + b₁)_k - u_{i,k}`. -/
def res0 (yt u : Fin N → Fin n → ℝ) (A₁ : Matrix (Fin n) (Fin n) ℝ) (b₁ : Fin n → ℝ)
    (i : Fin N) (k : Fin n) : ℝ :=
  preAct A₁ b₁ (yt i) k - u i k

/-- Exact drift decomposition of `res0`: `e⁰_i = (A₁ - A₂)(yt_i - yt̄) + A₂(δ_i - δ̄)`. -/
lemma res0_eq_drift_decomp (hN : 0 < N) (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) (b₂ : Fin n → ℝ)
    (y yt u : Fin N → Fin n → ℝ)
    (hu : ∀ i, u i = preAct A₂ b₂ (y i)) :
    let δ : Fin N → Fin n → ℝ := fun i => yt i - y i
    ∀ i k, res0 yt u A₁ (optBias u yt A₁) i k =
      ((A₁ - A₂).mulVec (centered yt i)) k + (A₂.mulVec (centered δ i)) k := by
  intro δ i k
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hmean_u : meanVec u k = (A₂.mulVec (meanVec y)) k + b₂ k := by
    simp only [meanVec, hu, preAct, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    have hpull : ∀ j : Fin n, ∑ i : Fin N, A₂ k j * y i j = A₂ k j * ∑ i : Fin N, y i j :=
      fun j => by rw [← Finset.mul_sum]
    simp_rw [hpull]
    rw [add_div, mul_div_cancel_left₀ _ hN0, Finset.sum_div]
    congr 1; apply Finset.sum_congr rfl; intro j _; rw [mul_div_assoc]
  have hcy : ∀ j, centered y j = fun m => centered yt j m - centered δ j m := by
    intro j; funext m
    simp only [centered, δ, Pi.sub_apply, meanVec, Finset.sum_sub_distrib]
    ring
  have hsub1 : (A₁.mulVec (yt i)) k - (A₁.mulVec (meanVec yt)) k = (A₁.mulVec (centered yt i)) k := by
    simp only [Matrix.mulVec, dotProduct, centered, mul_sub, Finset.sum_sub_distrib]
  have hsub2 : (A₂.mulVec (y i)) k - (A₂.mulVec (meanVec y)) k = (A₂.mulVec (centered y i)) k := by
    simp only [Matrix.mulVec, dotProduct, centered, mul_sub, Finset.sum_sub_distrib]
  have hsub3 : (A₂.mulVec (centered y i)) k =
      (A₂.mulVec (centered yt i)) k - (A₂.mulVec (centered δ i)) k := by
    rw [hcy i]; simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  have hsub4 : ((A₁ - A₂).mulVec (centered yt i)) k =
      (A₁.mulVec (centered yt i)) k - (A₂.mulVec (centered yt i)) k := by
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
  simp only [res0, preAct, Pi.add_apply, optBias, hmean_u, hu]
  linarith

/-- Residual variance equals the diagonal of `Σ_{e⁰} = covMat res0`, coupling directly to `Σ_{δδ}`. -/
lemma res0_cov_expansion (hN : 0 < N) (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) (b₂ : Fin n → ℝ)
    (y yt u : Fin N → Fin n → ℝ) (hu : ∀ i, u i = preAct A₂ b₂ (y i)) :
    let δ : Fin N → Fin n → ℝ := fun i => yt i - y i
    let e₀ := res0 yt u A₁ (optBias u yt A₁)
    let E := A₁ - A₂
    ∀ k, (∑ i : Fin N, (e₀ i k) ^ 2) / (N : ℝ) =
      (E * covMat (centered yt) * Eᵀ) k k +
        2 * (E * crossCovMat (centered yt) (centered δ) * A₂ᵀ) k k +
        (A₂ * covMat (centered δ) * A₂ᵀ) k k := by
  intro δ e₀ E k
  have he : ∀ i, e₀ i k = (E.mulVec (centered yt i)) k + (A₂.mulVec (centered δ i)) k :=
    fun i => res0_eq_drift_decomp hN A₁ A₂ b₂ y yt u hu i k
  have hquad : ∀ (M P : Matrix (Fin n) (Fin n) ℝ) (V W : Fin N → Fin n → ℝ),
      (M * crossCovMat V W * Pᵀ) k k =
        (∑ i : Fin N, (M.mulVec (V i)) k * (P.mulVec (W i)) k) / (N : ℝ) := by
    intro M P V W
    simp only [crossCovMat, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct]
    have hlhs : ∑ j : Fin n, (∑ m : Fin n, M k m * ((∑ i : Fin N, V i m * W i j) / (N : ℝ))) * P k j =
        (∑ j : Fin n, ∑ m : Fin n, ∑ i : Fin N, (M k m * V i m) * (P k j * W i j)) / (N : ℝ) := by
      have hterm : ∀ j m : Fin n,
          M k m * ((∑ i : Fin N, V i m * W i j) / (N : ℝ)) * P k j =
            (∑ i : Fin N, (M k m * V i m) * (P k j * W i j)) / (N : ℝ) := by
        intro j m
        rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
        apply Finset.sum_congr rfl; intro i _; ring
      simp_rw [Finset.sum_mul, hterm, ← Finset.sum_div]
    rw [hlhs]; congr 1
    calc ∑ j : Fin n, ∑ m : Fin n, ∑ i : Fin N, (M k m * V i m) * (P k j * W i j)
        = ∑ j : Fin n, ∑ i : Fin N, ∑ m : Fin n, (M k m * V i m) * (P k j * W i j) := by
            apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_comm]
      _ = ∑ i : Fin N, ∑ j : Fin n, ∑ m : Fin n, (M k m * V i m) * (P k j * W i j) := by
            rw [Finset.sum_comm]
      _ = ∑ i : Fin N, (∑ m : Fin n, M k m * V i m) * (∑ j : Fin n, P k j * W i j) := by
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
  have h1 := hquad E E (centered yt) (centered yt)
  have h2 := hquad E A₂ (centered yt) (centered δ)
  have h3 := hquad A₂ A₂ (centered δ) (centered δ)
  unfold covMat
  rw [h1, h2, h3]
  have hsum : ∑ i : Fin N, (e₀ i k) ^ 2 =
      ∑ i : Fin N, (E.mulVec (centered yt i)) k * (E.mulVec (centered yt i)) k +
      2 * ∑ i : Fin N, (E.mulVec (centered yt i)) k * (A₂.mulVec (centered δ i)) k +
      ∑ i : Fin N, (A₂.mulVec (centered δ i)) k * (A₂.mulVec (centered δ i)) k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; rw [he i]; ring
  rw [hsum]; ring

/-- Curvature-coupled effective slope `s_{i,k} = Dψ₂(u_{i,k}) + D²ψ₂(u_{i,k}) · e⁰_{i,k}`. -/
def effSlope (dψ d2ψ : ℝ → ℝ) (yt u : Fin N → Fin n → ℝ)
    (A₁ : Matrix (Fin n) (Fin n) ℝ) (b₁ : Fin n → ℝ) (i : Fin N) (k : Fin n) : ℝ :=
  dψ (u i k) + d2ψ (u i k) * res0 yt u A₁ b₁ i k

/-- Second-order curvature-induced output residual
`r⁰_{i,k} = Dψ₂(u_{i,k}) · e⁰_{i,k} + ½ D²ψ₂(u_{i,k}) · (e⁰_{i,k})²`. -/
def secondOrderRes (dψ d2ψ : ℝ → ℝ) (yt u : Fin N → Fin n → ℝ)
    (A₁ : Matrix (Fin n) (Fin n) ℝ) (b₁ : Fin n → ℝ) (i : Fin N) (k : Fin n) : ℝ :=
  dψ (u i k) * res0 yt u A₁ b₁ i k + (1 / 2) * d2ψ (u i k) * (res0 yt u A₁ b₁ i k) ^ 2

/-- Curvature-coupled bias numerator `G_k = ∑_i s_{i,k} r⁰_{i,k}`. -/
def curvBiasNum (dψ d2ψ : ℝ → ℝ) (yt u : Fin N → Fin n → ℝ)
    (A₁ : Matrix (Fin n) (Fin n) ℝ) (b₁ : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∑ i : Fin N, effSlope dψ d2ψ yt u A₁ b₁ i k * secondOrderRes dψ d2ψ yt u A₁ b₁ i k

/-- Exact algebraic decomposition of `G_k` into Jacobian-weighted bias,
the `(3/2) g h e₀²` curvature-variance bias, and the `(1/2) h² e₀³` skewness bias. -/
theorem curvBiasNum_decomp (dψ d2ψ : ℝ → ℝ) (yt u : Fin N → Fin n → ℝ)
    (A₁ : Matrix (Fin n) (Fin n) ℝ) (b₁ : Fin n → ℝ) (k : Fin n) :
    curvBiasNum dψ d2ψ yt u A₁ b₁ k =
      (∑ i : Fin N, (dψ (u i k)) ^ 2 * res0 yt u A₁ b₁ i k) +
      (3 / 2) * (∑ i : Fin N, dψ (u i k) * d2ψ (u i k) * (res0 yt u A₁ b₁ i k) ^ 2) +
      (1 / 2) * (∑ i : Fin N, (d2ψ (u i k)) ^ 2 * (res0 yt u A₁ b₁ i k) ^ 3) := by
  unfold curvBiasNum effSlope secondOrderRes
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; ring

/-- Canonical closed-form spectral majorizer weight `W_k = max(max_i |s_{i,k}|, 0)` (set to `1` if all `0`). -/
def channelWeightMax (hN : 0 < N) (dψ d2ψ : ℝ → ℝ) (yt u : Fin N → Fin n → ℝ)
    (A₁ : Matrix (Fin n) (Fin n) ℝ) (b₁ : Fin n → ℝ) (k : Fin n) : ℝ :=
  let m := Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
    (fun i : Fin N => |effSlope dψ d2ψ yt u A₁ b₁ i k|)
  if m = 0 then 1 else m

lemma channelWeightMax_pos (hN : 0 < N) (dψ d2ψ : ℝ → ℝ) (yt u : Fin N → Fin n → ℝ)
    (A₁ : Matrix (Fin n) (Fin n) ℝ) (b₁ : Fin n → ℝ) (k : Fin n) :
    0 < channelWeightMax hN dψ d2ψ yt u A₁ b₁ k := by
  unfold channelWeightMax
  dsimp only
  split_ifs with h
  · norm_num
  · have hnn : 0 ≤ Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
        (fun i : Fin N => |effSlope dψ d2ψ yt u A₁ b₁ i k|) :=
      le_trans (abs_nonneg _) (Finset.le_sup' (f := fun i => |effSlope dψ d2ψ yt u A₁ b₁ i k|)
        (Finset.mem_univ ⟨0, hN⟩))
    exact lt_of_le_of_ne hnn (Ne.symm h)

lemma abs_effSlope_le_channelWeightMax (hN : 0 < N) (dψ d2ψ : ℝ → ℝ) (yt u : Fin N → Fin n → ℝ)
    (A₁ : Matrix (Fin n) (Fin n) ℝ) (b₁ : Fin n → ℝ) (i : Fin N) (k : Fin n) :
    |effSlope dψ d2ψ yt u A₁ b₁ i k| ≤ channelWeightMax hN dψ d2ψ yt u A₁ b₁ k := by
  unfold channelWeightMax
  dsimp only
  have hle : |effSlope dψ d2ψ yt u A₁ b₁ i k| ≤
      Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
        (fun j : Fin N => |effSlope dψ d2ψ yt u A₁ b₁ j k|) :=
    Finset.le_sup' (f := fun j => |effSlope dψ d2ψ yt u A₁ b₁ j k|) (Finset.mem_univ i)
  split_ifs with h
  · rw [h] at hle; linarith
  · exact hle

/-- Curvature-corrected pre-activation target `t_{i,k} = ũ⁰_{i,k} - s_{i,k} r⁰_{i,k} / W_k²`. -/
def curvTarget (dψ d2ψ : ℝ → ℝ) (W : Fin n → ℝ) (yt u : Fin N → Fin n → ℝ)
    (A₁ : Matrix (Fin n) (Fin n) ℝ) (b₁ : Fin n → ℝ) (i : Fin N) (k : Fin n) : ℝ :=
  preAct A₁ b₁ (yt i) k -
    effSlope dψ d2ψ yt u A₁ b₁ i k * secondOrderRes dψ d2ψ yt u A₁ b₁ i k / (W k) ^ 2

/-- Closed-form curvature-coupled alignment predicate:
`A_curv` has `rank ≤ r` and minimizes the `D_W`-weighted centered loss on `curvTarget`,
and `b_curv = optBias curvTarget yt A_curv`. -/
def IsCurvatureAligned (r : ℕ) (dψ d2ψ : ℝ → ℝ) (W : Fin n → ℝ)
    (yt u : Fin N → Fin n → ℝ)
    (A₁ : Matrix (Fin n) (Fin n) ℝ) (b₁ : Fin n → ℝ)
    (A₂ : Matrix (Fin n) (Fin n) ℝ) (b₂ : Fin n → ℝ) : Prop :=
  let t := curvTarget dψ d2ψ W yt u A₁ b₁
  (∀ k, 0 < W k) ∧
  (∀ i k, |effSlope dψ d2ψ yt u A₁ b₁ i k| ≤ W k) ∧
  IsRankLeROpt r W t yt A₂ ∧
  b₂ = optBias t yt A₂

/-- Second-order output quadratic model `J_quad(A, b) = ∑_{i,k} (r⁰_{i,k} + s_{i,k} d_{i,k})²`. -/
def quadLoss (dψ d2ψ : ℝ → ℝ) (yt u : Fin N → Fin n → ℝ)
    (A₁ : Matrix (Fin n) (Fin n) ℝ) (b₁ : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ k : Fin n,
    (secondOrderRes dψ d2ψ yt u A₁ b₁ i k +
      effSlope dψ d2ψ yt u A₁ b₁ i k * (preAct A b (yt i) k - preAct A₁ b₁ (yt i) k)) ^ 2

/-- Spectral quadratic majorizer `M(A, b)` of `quadLoss(A, b)`. -/
def majorizer (dψ d2ψ : ℝ → ℝ) (W : Fin n → ℝ) (yt u : Fin N → Fin n → ℝ)
    (A₁ : Matrix (Fin n) (Fin n) ℝ) (b₁ : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ k : Fin n,
    let r0 := secondOrderRes dψ d2ψ yt u A₁ b₁ i k
    let s := effSlope dψ d2ψ yt u A₁ b₁ i k
    let d := preAct A b (yt i) k - preAct A₁ b₁ (yt i) k
    r0 ^ 2 + 2 * s * r0 * d + (W k) ^ 2 * d ^ 2

/-- Exact completing-the-square identity linking `majorizer` to `weightedFullLoss` on `curvTarget`. -/
lemma majorizer_eq_const_add_weightedFullLoss (dψ d2ψ : ℝ → ℝ) (W : Fin n → ℝ)
    (hW : ∀ k, 0 < W k) (yt u : Fin N → Fin n → ℝ)
    (A₁ : Matrix (Fin n) (Fin n) ℝ) (b₁ : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    majorizer dψ d2ψ W yt u A₁ b₁ A b =
      (∑ i : Fin N, ∑ k : Fin n,
        let r0 := secondOrderRes dψ d2ψ yt u A₁ b₁ i k
        let s := effSlope dψ d2ψ yt u A₁ b₁ i k
        r0 ^ 2 - s ^ 2 * r0 ^ 2 / (W k) ^ 2) +
      weightedFullLoss W (curvTarget dψ d2ψ W yt u A₁ b₁) yt A b := by
  unfold majorizer weightedFullLoss curvTarget
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _
  have hWk : W k ≠ 0 := (hW k).ne'
  field_simp
  ring

/-- Three exact non-negative gain components of the curvature-coupled MM update. -/
def biasGain (dψ d2ψ : ℝ → ℝ) (W : Fin n → ℝ) (yt u : Fin N → Fin n → ℝ)
    (A₁ : Matrix (Fin n) (Fin n) ℝ) (b₁ : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, (curvBiasNum dψ d2ψ yt u A₁ b₁ k) ^ 2 / ((N : ℝ) * (W k) ^ 2)

def matGain (dψ d2ψ : ℝ → ℝ) (W : Fin n → ℝ) (yt u : Fin N → Fin n → ℝ)
    (A₁ : Matrix (Fin n) (Fin n) ℝ) (b₁ : Fin n → ℝ)
    (A₂ : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  weightedCenteredLoss W (curvTarget dψ d2ψ W yt u A₁ b₁) yt A₁ -
    weightedCenteredLoss W (curvTarget dψ d2ψ W yt u A₁ b₁) yt A₂

def slackGain (dψ d2ψ : ℝ → ℝ) (W : Fin n → ℝ) (yt u : Fin N → Fin n → ℝ)
    (A₁ : Matrix (Fin n) (Fin n) ℝ) (b₁ : Fin n → ℝ)
    (A₂ : Matrix (Fin n) (Fin n) ℝ) (b₂ : Fin n → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ k : Fin n,
    ((W k) ^ 2 - (effSlope dψ d2ψ yt u A₁ b₁ i k) ^ 2) *
      (preAct A₂ b₂ (yt i) k - preAct A₁ b₁ (yt i) k) ^ 2

def totalGain (dψ d2ψ : ℝ → ℝ) (W : Fin n → ℝ) (yt u : Fin N → Fin n → ℝ)
    (A₁ : Matrix (Fin n) (Fin n) ℝ) (b₁ : Fin n → ℝ)
    (A₂ : Matrix (Fin n) (Fin n) ℝ) (b₂ : Fin n → ℝ) : ℝ :=
  biasGain dψ d2ψ W yt u A₁ b₁ +
  matGain dψ d2ψ W yt u A₁ b₁ A₂ +
  slackGain dψ d2ψ W yt u A₁ b₁ A₂ b₂

lemma biasGain_nonneg (dψ d2ψ : ℝ → ℝ) (W : Fin n → ℝ) (yt u : Fin N → Fin n → ℝ)
    (A₁ : Matrix (Fin n) (Fin n) ℝ) (b₁ : Fin n → ℝ) :
    0 ≤ biasGain dψ d2ψ W yt u A₁ b₁ := by
  unfold biasGain; positivity

lemma matGain_nonneg {r : ℕ} (dψ d2ψ : ℝ → ℝ) (W : Fin n → ℝ) (yt u : Fin N → Fin n → ℝ)
    (A₁ : Matrix (Fin n) (Fin n) ℝ) (b₁ : Fin n → ℝ)
    (A₂ : Matrix (Fin n) (Fin n) ℝ) (b₂ : Fin n → ℝ)
    (hA₁ : A₁.rank ≤ r)
    (hcurv : IsCurvatureAligned r dψ d2ψ W yt u A₁ b₁ A₂ b₂) :
    0 ≤ matGain dψ d2ψ W yt u A₁ b₁ A₂ := by
  unfold matGain
  exact sub_nonneg.mpr (hcurv.2.2.1.2 A₁ hA₁)

lemma slackGain_nonneg (dψ d2ψ : ℝ → ℝ) (W : Fin n → ℝ) (yt u : Fin N → Fin n → ℝ)
    (A₁ : Matrix (Fin n) (Fin n) ℝ) (b₁ : Fin n → ℝ)
    (A₂ : Matrix (Fin n) (Fin n) ℝ) (b₂ : Fin n → ℝ)
    (hW_le : ∀ i k, |effSlope dψ d2ψ yt u A₁ b₁ i k| ≤ W k) :
    0 ≤ slackGain dψ d2ψ W yt u A₁ b₁ A₂ b₂ := by
  unfold slackGain
  apply Finset.sum_nonneg; intro i _
  apply Finset.sum_nonneg; intro k _
  have hsq : (effSlope dψ d2ψ yt u A₁ b₁ i k) ^ 2 ≤ (W k) ^ 2 := by
    have h1 := hW_le i k
    have hnn : 0 ≤ W k := le_trans (abs_nonneg _) h1
    nlinarith [sq_abs (effSlope dψ d2ψ yt u A₁ b₁ i k), abs_nonneg (effSlope dψ d2ψ yt u A₁ b₁ i k)]
  nlinarith [sq_nonneg (preAct A₂ b₂ (yt i) k - preAct A₁ b₁ (yt i) k)]

/-- Exact identity for the quadratic output loss reduction of the closed-form curvature update. -/
theorem quadLoss_gain_eq (hN : 0 < N) {r : ℕ} (dψ d2ψ : ℝ → ℝ) (W : Fin n → ℝ)
    (yt u : Fin N → Fin n → ℝ)
    (A₁ : Matrix (Fin n) (Fin n) ℝ) (b₁ : Fin n → ℝ)
    (A₂ : Matrix (Fin n) (Fin n) ℝ) (b₂ : Fin n → ℝ)
    (hcurv : IsCurvatureAligned r dψ d2ψ W yt u A₁ b₁ A₂ b₂) :
    quadLoss dψ d2ψ yt u A₁ b₁ A₁ b₁ - quadLoss dψ d2ψ yt u A₁ b₁ A₂ b₂ =
      totalGain dψ d2ψ W yt u A₁ b₁ A₂ b₂ := by
  rcases hcurv with ⟨hW, _, _, hb₂⟩
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hmaj_first : majorizer dψ d2ψ W yt u A₁ b₁ A₁ b₁ = quadLoss dψ d2ψ yt u A₁ b₁ A₁ b₁ := by
    simp [majorizer, quadLoss]
  have hmaj_diff : majorizer dψ d2ψ W yt u A₁ b₁ A₂ b₂ - quadLoss dψ d2ψ yt u A₁ b₁ A₂ b₂ =
      slackGain dψ d2ψ W yt u A₁ b₁ A₂ b₂ := by
    unfold majorizer quadLoss slackGain
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  have hbias_term : ∀ k : Fin n,
      (N : ℝ) * ((W k) ^ 2 * (optBias (curvTarget dψ d2ψ W yt u A₁ b₁) yt A₁ k - b₁ k) ^ 2) =
        (curvBiasNum dψ d2ψ yt u A₁ b₁ k) ^ 2 / ((N : ℝ) * (W k) ^ 2) := by
    intro k
    have hWk : W k ≠ 0 := (hW k).ne'
    have hmean_t : optBias (curvTarget dψ d2ψ W yt u A₁ b₁) yt A₁ k - b₁ k =
        -(curvBiasNum dψ d2ψ yt u A₁ b₁ k / ((N : ℝ) * (W k) ^ 2)) := by
      simp only [optBias, meanVec, curvTarget, curvBiasNum, preAct, Pi.add_apply,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Matrix.mulVec, dotProduct, ← Finset.sum_div]
      rw [Finset.sum_comm]
      have hpull : ∀ j : Fin n, ∑ i : Fin N, A₁ k j * yt i j = A₁ k j * ∑ i : Fin N, yt i j :=
        fun j => by rw [← Finset.mul_sum]
      simp_rw [hpull]
      rw [sub_div, add_div, mul_div_cancel_left₀ _ hN0]
      have hsum_eq : (∑ x : Fin n, A₁ k x * ∑ i : Fin N, yt i x) / (N : ℝ) =
          ∑ x : Fin n, A₁ k x * ((∑ i : Fin N, yt i x) / (N : ℝ)) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun j _ => mul_div_assoc _ _ _)
      rw [hsum_eq, div_div, mul_comm (W k ^ 2) (N : ℝ)]
      ring
    rw [hmean_t]
    field_simp
    ring
  have hmaj_gap : majorizer dψ d2ψ W yt u A₁ b₁ A₁ b₁ - majorizer dψ d2ψ W yt u A₁ b₁ A₂ b₂ =
      biasGain dψ d2ψ W yt u A₁ b₁ + matGain dψ d2ψ W yt u A₁ b₁ A₂ := by
    rw [majorizer_eq_const_add_weightedFullLoss dψ d2ψ W hW yt u A₁ b₁ A₁ b₁,
      majorizer_eq_const_add_weightedFullLoss dψ d2ψ W hW yt u A₁ b₁ A₂ b₂]
    have hcancel : ∀ C x y : ℝ, (C + x) - (C + y) = x - y := fun _ _ _ => by ring
    rw [hcancel, weightedFullLoss_decomp hN, weightedFullLoss_decomp hN, hb₂]
    have hzero : ∑ k : Fin n, (W k) ^ 2 *
        (optBias (curvTarget dψ d2ψ W yt u A₁ b₁) yt A₂ k -
          optBias (curvTarget dψ d2ψ W yt u A₁ b₁) yt A₂ k) ^ 2 = 0 := by simp
    rw [hzero, mul_zero, add_zero]
    have hbg : (N : ℝ) * ∑ k : Fin n, (W k) ^ 2 *
        (optBias (curvTarget dψ d2ψ W yt u A₁ b₁) yt A₁ k - b₁ k) ^ 2 =
          biasGain dψ d2ψ W yt u A₁ b₁ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => hbias_term k)
    rw [hbg]
    unfold matGain; ring
  unfold totalGain
  linarith

/-- Explicit third-order Taylor remainder bound between `L_out` difference and `quadLoss` difference. -/
def taylorRemBound (dψ d2ψ : ℝ → ℝ) (M₂ M₃ : ℝ) (yt u : Fin N → Fin n → ℝ)
    (A₁ : Matrix (Fin n) (Fin n) ℝ) (b₁ : Fin n → ℝ)
    (A₂ : Matrix (Fin n) (Fin n) ℝ) (b₂ : Fin n → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ k : Fin n,
    let e := res0 yt u A₁ b₁ i k
    let d := preAct A₂ b₂ (yt i) k - preAct A₁ b₁ (yt i) k
    let s := effSlope dψ d2ψ yt u A₁ b₁ i k
    let r0 := secondOrderRes dψ d2ψ yt u A₁ b₁ i k
    let etaB := (M₃ / 6) * |e| ^ 3
    let xiB := (M₃ / 2) * e ^ 2 * |d| + (M₂ / 2) * d ^ 2
    2 * |s * d| * etaB + 2 * |r0 + s * d| * xiB + 2 * etaB * xiB + xiB ^ 2

/-- **Main Approximation Transfer Theorem (Exact True Output Loss Bound):**
`L_out(A_first, b_first) - L_out(A_curv, b_curv) ≥ totalGain - taylorRemBound`. -/
theorem outputLoss_diff_ge (hN : 0 < N) {r : ℕ} {ψ₂ dψ d2ψ : ℝ → ℝ} {M₂ M₃ : ℝ}
    (hT : HasTaylorBounds ψ₂ dψ d2ψ M₂ M₃)
    (W : Fin n → ℝ) (yt u : Fin N → Fin n → ℝ)
    (A₁ : Matrix (Fin n) (Fin n) ℝ) (b₁ : Fin n → ℝ)
    (A₂ : Matrix (Fin n) (Fin n) ℝ) (b₂ : Fin n → ℝ)
    (hcurv : IsCurvatureAligned r dψ d2ψ W yt u A₁ b₁ A₂ b₂) :
    totalGain dψ d2ψ W yt u A₁ b₁ A₂ b₂ -
        taylorRemBound dψ d2ψ M₂ M₃ yt u A₁ b₁ A₂ b₂ ≤
      outputLoss ψ₂ u yt A₁ b₁ - outputLoss ψ₂ u yt A₂ b₂ := by
  have hqg := quadLoss_gain_eq hN dψ d2ψ W yt u A₁ b₁ A₂ b₂ hcurv
  rw [← hqg]
  have hdiff : (quadLoss dψ d2ψ yt u A₁ b₁ A₁ b₁ - quadLoss dψ d2ψ yt u A₁ b₁ A₂ b₂) -
      (outputLoss ψ₂ u yt A₁ b₁ - outputLoss ψ₂ u yt A₂ b₂) ≤
      taylorRemBound dψ d2ψ M₂ M₃ yt u A₁ b₁ A₂ b₂ := by
    unfold quadLoss outputLoss taylorRemBound
    simp_rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro k _
    set uik := u i k
    set ut0 := preAct A₁ b₁ (yt i) k
    set ut2 := preAct A₂ b₂ (yt i) k
    set e := res0 yt u A₁ b₁ i k
    set d := ut2 - ut0
    set s := effSlope dψ d2ψ yt u A₁ b₁ i k
    set r0 := secondOrderRes dψ d2ψ yt u A₁ b₁ i k
    set η := (ψ₂ ut0 - ψ₂ uik) - r0
    set ζ := dψ ut0 - s
    set ρ := ψ₂ ut2 - ψ₂ ut0 - dψ ut0 * d
    set ξ := ζ * d + ρ
    set etaB := (M₃ / 6) * |e| ^ 3
    set xiB := (M₃ / 2) * e ^ 2 * |d| + (M₂ / 2) * d ^ 2
    have hut0 : ut0 = uik + e := by simp only [ut0, uik, e, res0]; ring
    have hut2 : ut2 = ut0 + d := by simp only [ut2, ut0, d]; ring
    have hη : |η| ≤ etaB := by
      have := hT.taylor2 uik e
      have heq : η = ψ₂ (uik + e) - ψ₂ uik - dψ uik * e - (1 / 2) * d2ψ uik * e ^ 2 := by
        simp only [η, hut0, r0, secondOrderRes, uik, e]; ring
      rw [heq]; exact this
    have hζ : |ζ| ≤ (M₃ / 2) * e ^ 2 := by
      have := hT.d_taylor1 uik e
      have heq : ζ = dψ (uik + e) - dψ uik - d2ψ uik * e := by
        simp only [ζ, hut0, s, effSlope, uik, e]; ring
      rw [heq]; exact this
    have hρ : |ρ| ≤ (M₂ / 2) * d ^ 2 := by
      have := hT.taylor1 ut0 d
      have heq : ρ = ψ₂ (ut0 + d) - ψ₂ ut0 - dψ ut0 * d := by
        simp only [ρ, hut2]
      rw [heq]; exact this
    have hξ : |ξ| ≤ xiB := by
      calc |ζ * d + ρ| ≤ |ζ * d| + |ρ| := abs_add_le _ _
        _ = |ζ| * |d| + |ρ| := by rw [abs_mul]
        _ ≤ (M₃ / 2) * e ^ 2 * |d| + (M₂ / 2) * d ^ 2 := by
            have := mul_le_mul_of_nonneg_right hζ (abs_nonneg d)
            linarith
    have hsq1 : (ψ₂ uik - ψ₂ ut0) ^ 2 = r0 ^ 2 + 2 * r0 * η + η ^ 2 := by
      have : ψ₂ uik - ψ₂ ut0 = -(r0 + η) := by simp only [η]; ring
      rw [this]; ring
    have hsq2 : (ψ₂ uik - ψ₂ ut2) ^ 2 = (r0 + s * d) ^ 2 + 2 * (r0 + s * d) * (η + ξ) + (η + ξ) ^ 2 := by
      have : ψ₂ uik - ψ₂ ut2 = -((r0 + s * d) + (η + ξ)) := by
        simp only [η, ζ, ρ, ξ]; ring
      rw [this]; ring
    have hzero_d : ut0 - ut0 = 0 := sub_self ut0
    have hlhs : ((r0 + s * (ut0 - ut0)) ^ 2 - (r0 + s * d) ^ 2) -
        ((ψ₂ uik - ψ₂ ut0) ^ 2 - (ψ₂ uik - ψ₂ ut2) ^ 2) =
        2 * (s * d) * η + 2 * (r0 + s * d) * ξ + 2 * η * ξ + ξ ^ 2 := by
      rw [hzero_d, hsq1, hsq2]; ring
    have hetaB_nn : 0 ≤ etaB := by have := hT.M₃_nonneg; positivity
    have hxiB_nn : 0 ≤ xiB := by have := hT.M₂_nonneg; have := hT.M₃_nonneg; positivity
    have hb1 : 2 * (s * d) * η ≤ 2 * |s * d| * etaB := by
      have h1 := le_abs_self ((s * d) * η)
      rw [abs_mul] at h1
      have hm := mul_le_mul_of_nonneg_left hη (abs_nonneg (s * d))
      linarith only [h1, hm]
    have hb2 : 2 * (r0 + s * d) * ξ ≤ 2 * |r0 + s * d| * xiB := by
      have h1 := le_abs_self ((r0 + s * d) * ξ)
      rw [abs_mul] at h1
      have hm := mul_le_mul_of_nonneg_left hξ (abs_nonneg (r0 + s * d))
      linarith only [h1, hm]
    have hb3 : 2 * η * ξ ≤ 2 * etaB * xiB := by
      have h1 := le_abs_self (η * ξ)
      rw [abs_mul] at h1
      have hm := mul_le_mul hη hξ (abs_nonneg ξ) hetaB_nn
      linarith only [h1, hm]
    have hb4 : ξ ^ 2 ≤ xiB ^ 2 := by
      rw [← sq_abs ξ]
      exact pow_le_pow_left₀ (abs_nonneg ξ) hξ 2
    change ((r0 + s * (ut0 - ut0)) ^ 2 - (r0 + s * d) ^ 2) -
        ((ψ₂ uik - ψ₂ ut0) ^ 2 - (ψ₂ uik - ψ₂ ut2) ^ 2) ≤
        2 * |s * d| * etaB + 2 * |r0 + s * d| * xiB + 2 * etaB * xiB + xiB ^ 2
    rw [hlhs]
    linarith only [hb1, hb2, hb3, hb4]
  linarith

/-- **Main Strict Dominance Theorem on the True Nonlinear Output Loss `L_out`:**
Under the closed-form curvature-coupled update `(A_curv, b_curv)`, `Matrix.rank A_curv ≤ r`
and whenever `totalGain > taylorRemBound`, we obtain strict dominance
`L_out(A_curv, b_curv) < L_out(A_first, b_first)` over optimal first-order alignment. -/
theorem strict_dominance_theorem (hN : 0 < N) {r : ℕ} {ψ₂ dψ d2ψ : ℝ → ℝ} {M₂ M₃ : ℝ}
    (hT : HasTaylorBounds ψ₂ dψ d2ψ M₂ M₃)
    (W : Fin n → ℝ) (yt u : Fin N → Fin n → ℝ)
    (A_first : Matrix (Fin n) (Fin n) ℝ) (b_first : Fin n → ℝ)
    (A_curv : Matrix (Fin n) (Fin n) ℝ) (b_curv : Fin n → ℝ)
    (hfirst : IsFirstOrderAligned r yt u A_first b_first)
    (hcurv : IsCurvatureAligned r dψ d2ψ W yt u A_first b_first A_curv b_curv)
    (hmargin : taylorRemBound dψ d2ψ M₂ M₃ yt u A_first b_first A_curv b_curv <
      totalGain dψ d2ψ W yt u A_first b_first A_curv b_curv) :
    A_first.rank ≤ r ∧
    A_curv.rank ≤ r ∧
    outputLoss ψ₂ u yt A_curv b_curv < outputLoss ψ₂ u yt A_first b_first := by
  refine ⟨hfirst.1.1, hcurv.2.2.1.1, ?_⟩
  have hge := outputLoss_diff_ge hN hT W yt u A_first b_first A_curv b_curv hcurv
  linarith

/-- Closed-form curvature-coupled bias-only shift `Δb_k = -G_k / (∑_i s_{i,k}²)`
(capturing the exact `3/2` curvature-variance bias factor when `Ã₂` is kept at `A_first`). -/
def curvBiasShift (dψ d2ψ : ℝ → ℝ) (yt u : Fin N → Fin n → ℝ)
    (A₁ : Matrix (Fin n) (Fin n) ℝ) (b₁ : Fin n → ℝ) (k : Fin n) : ℝ :=
  let G := curvBiasNum dψ d2ψ yt u A₁ b₁ k
  let H := ∑ i : Fin N, (effSlope dψ d2ψ yt u A₁ b₁ i k) ^ 2
  if H = 0 then 0 else -(G / H)

theorem bias_only_quadLoss_gain (dψ d2ψ : ℝ → ℝ) (yt u : Fin N → Fin n → ℝ)
    (A₁ : Matrix (Fin n) (Fin n) ℝ) (b₁ : Fin n → ℝ) :
    let b₂ := fun k => b₁ k + curvBiasShift dψ d2ψ yt u A₁ b₁ k
    quadLoss dψ d2ψ yt u A₁ b₁ A₁ b₁ - quadLoss dψ d2ψ yt u A₁ b₁ A₁ b₂ =
      ∑ k : Fin n,
        (curvBiasNum dψ d2ψ yt u A₁ b₁ k) ^ 2 /
          (∑ i : Fin N, (effSlope dψ d2ψ yt u A₁ b₁ i k) ^ 2) := by
  intro b₂
  unfold quadLoss
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (f := fun i k =>
    (secondOrderRes dψ d2ψ yt u A₁ b₁ i k +
      effSlope dψ d2ψ yt u A₁ b₁ i k * (preAct A₁ b₂ (yt i) k - preAct A₁ b₁ (yt i) k)) ^ 2),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro k _
  set G := curvBiasNum dψ d2ψ yt u A₁ b₁ k
  set H := ∑ i : Fin N, (effSlope dψ d2ψ yt u A₁ b₁ i k) ^ 2
  have hd : ∀ i : Fin N, preAct A₁ b₂ (yt i) k - preAct A₁ b₁ (yt i) k =
      curvBiasShift dψ d2ψ yt u A₁ b₁ k := by
    intro i; simp [preAct, b₂]
  have h1 : ∑ i : Fin N, (secondOrderRes dψ d2ψ yt u A₁ b₁ i k +
      effSlope dψ d2ψ yt u A₁ b₁ i k * (preAct A₁ b₁ (yt i) k - preAct A₁ b₁ (yt i) k)) ^ 2 =
      ∑ i : Fin N, (secondOrderRes dψ d2ψ yt u A₁ b₁ i k) ^ 2 := by
    apply Finset.sum_congr rfl; intro i _; ring
  set Δ := curvBiasShift dψ d2ψ yt u A₁ b₁ k
  have h2 : ∑ i : Fin N, (secondOrderRes dψ d2ψ yt u A₁ b₁ i k +
      effSlope dψ d2ψ yt u A₁ b₁ i k * (preAct A₁ b₂ (yt i) k - preAct A₁ b₁ (yt i) k)) ^ 2 =
      (∑ i : Fin N, (secondOrderRes dψ d2ψ yt u A₁ b₁ i k) ^ 2) + 2 * G * Δ + H * Δ ^ 2 := by
    have hexp : ∑ i : Fin N, (secondOrderRes dψ d2ψ yt u A₁ b₁ i k +
        effSlope dψ d2ψ yt u A₁ b₁ i k * Δ) ^ 2 =
        (∑ i : Fin N, (secondOrderRes dψ d2ψ yt u A₁ b₁ i k) ^ 2) +
        2 * (∑ i : Fin N, effSlope dψ d2ψ yt u A₁ b₁ i k *
          secondOrderRes dψ d2ψ yt u A₁ b₁ i k) * Δ +
        (∑ i : Fin N, (effSlope dψ d2ψ yt u A₁ b₁ i k) ^ 2) * Δ ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    simp_rw [hd]
    exact hexp
  rw [h1, h2]
  by_cases hH : H = 0
  · have hΔ : Δ = 0 := by
      change (if H = 0 then 0 else -(G / H)) = 0
      rw [if_pos hH]
    rw [hΔ, hH]; ring
  · have hΔ : Δ = -(G / H) := by
      change (if H = 0 then 0 else -(G / H)) = -(G / H)
      rw [if_neg hH]
    rw [hΔ]; field_simp [hH]; ring

/-! ## Section 3: Explicit Closed-Form `2 × 2` Rank-1 Reduced-Rank Regression -/

/-- Elementary proof that any outer product `vecMulVec v w` has `Matrix.rank ≤ 1`. -/
lemma rank_vecMulVec_le_one {m p : ℕ} (v : Fin m → ℝ) (w : Fin p → ℝ) :
    (Matrix.vecMulVec v w).rank ≤ 1 := by
  unfold Matrix.rank
  have hsub : LinearMap.range (Matrix.vecMulVec v w).mulVecLin ≤ Submodule.span ℝ {v} := by
    rintro y ⟨x, rfl⟩
    have heq : (Matrix.vecMulVec v w).mulVec x = (∑ j : Fin p, w j * x j) • v := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [Matrix.mulVecLin_apply, heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
  refine le_trans (Submodule.finrank_mono hsub) ?_
  by_cases hv : v = 0
  · rw [hv, Submodule.span_zero_singleton, finrank_bot]; norm_num
  · rw [finrank_span_singleton hv]

/-- Elementary proof that `rank (A * B) ≤ rank B`. -/
lemma rank_mul_le_right_fin {m p q : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin q) ℝ) : (A * B).rank ≤ B.rank := by
  unfold Matrix.rank
  have heq : (A * B).mulVecLin = A.mulVecLin.comp B.mulVecLin := Matrix.mulVecLin_mul A B
  rw [heq, LinearMap.range_comp]
  exact Submodule.finrank_map_le A.mulVecLin (LinearMap.range B.mulVecLin)

/-- Elementary proof that `rank (A * B) ≤ rank A`. -/
lemma rank_mul_le_left_fin {m p q : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin q) ℝ) : (A * B).rank ≤ A.rank := by
  unfold Matrix.rank
  have heq : (A * B).mulVecLin = A.mulVecLin.comp B.mulVecLin := Matrix.mulVecLin_mul A B
  rw [heq]
  exact Submodule.finrank_mono (LinearMap.range_comp_le_range B.mulVecLin A.mulVecLin)

/-- For a `2 × 2` matrix, nonzero determinant implies `rank = 2`. -/
lemma rank_eq_two_of_det_ne_zero (A : Matrix (Fin 2) (Fin 2) ℝ) (hdet : A.det ≠ 0) :
    A.rank = 2 := by
  unfold Matrix.rank
  have htop : LinearMap.range A.mulVecLin = ⊤ := by
    rw [eq_top_iff]
    intro y _
    refine ⟨A⁻¹.mulVec y, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  rw [htop, finrank_top, Module.finrank_fin_fun]

/-- For a `2 × 2` matrix, `rank ≤ 1` implies `det = 0`. -/
lemma det_eq_zero_of_rank_le_one (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.rank ≤ 1) :
    B.det = 0 := by
  by_contra hdet
  have h2 := rank_eq_two_of_det_ne_zero B hdet
  omega

/-- Every `2 × 2` matrix with `det = 0` annihilates some unit vector `z`. -/
lemma exists_unit_ker_of_det_eq_zero (B : Matrix (Fin 2) (Fin 2) ℝ) (hdet : B.det = 0) :
    ∃ z : Fin 2 → ℝ, (z 0) ^ 2 + (z 1) ^ 2 = 1 ∧ B.mulVec z = 0 := by
  have hd : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 0 := by
    simpa [Matrix.det_fin_two] using hdet
  by_cases h0 : B 0 0 ^ 2 + B 0 1 ^ 2 ≠ 0
  · have hpos : 0 < B 0 0 ^ 2 + B 0 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    let r := Real.sqrt (B 0 0 ^ 2 + B 0 1 ^ 2)
    have hr : r ^ 2 = B 0 0 ^ 2 + B 0 1 ^ 2 := Real.sq_sqrt hpos.le
    have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    refine ⟨![-B 0 1 / r, B 0 0 / r], ?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      field_simp; linarith
    · funext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Pi.zero_apply]
        ring
      · simp only [Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Pi.zero_apply]
        field_simp; linear_combination r * hd
  · push_neg at h0
    have h00 : B 0 0 = 0 := by nlinarith [sq_nonneg (B 0 0), sq_nonneg (B 0 1)]
    have h01 : B 0 1 = 0 := by nlinarith [sq_nonneg (B 0 0), sq_nonneg (B 0 1)]
    by_cases h1 : B 1 0 ^ 2 + B 1 1 ^ 2 ≠ 0
    · have hpos : 0 < B 1 0 ^ 2 + B 1 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h1)
      let r := Real.sqrt (B 1 0 ^ 2 + B 1 1 ^ 2)
      have hr : r ^ 2 = B 1 0 ^ 2 + B 1 1 ^ 2 := Real.sq_sqrt hpos.le
      have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      refine ⟨![-B 1 1 / r, B 1 0 / r], ?_, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        field_simp; linarith
      · funext i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            h00, h01, zero_mul, add_zero, Pi.zero_apply]
        · simp only [Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Pi.zero_apply]
          ring
    · push_neg at h1
      have h10 : B 1 0 = 0 := by nlinarith [sq_nonneg (B 1 0), sq_nonneg (B 1 1)]
      have h11 : B 1 1 = 0 := by nlinarith [sq_nonneg (B 1 0), sq_nonneg (B 1 1)]
      refine ⟨![1, 0], by norm_num, ?_⟩
      funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01, h10, h11]

/-- Squared Frobenius norm of a `2 × 2` real matrix. -/
def frobSq2 (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (M 0 0) ^ 2 + (M 0 1) ^ 2 + (M 1 0) ^ 2 + (M 1 1) ^ 2

/-- Closed-form Cayley–Hamilton square root of a symmetric positive-definite `2 × 2` matrix. -/
def sqrt2 (S : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let a := S 0 0; let c := S 0 1; let b := S 1 1
  let d := Real.sqrt (a * b - c ^ 2)
  let s := Real.sqrt (a + b + 2 * d)
  !![(a + d) / s, c / s; c / s, (b + d) / s]

/-- Closed-form Cayley–Hamilton inverse square root of a symmetric positive-definite `2 × 2` matrix. -/
def invSqrt2 (S : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let a := S 0 0; let c := S 0 1; let b := S 1 1
  let d := Real.sqrt (a * b - c ^ 2)
  let s := Real.sqrt (a + b + 2 * d)
  let ds := d * s
  !![(b + d) / ds, -c / ds; -c / ds, (a + d) / ds]

lemma sqrt2_symm (S : Matrix (Fin 2) (Fin 2) ℝ) : (sqrt2 S)ᵀ = sqrt2 S := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sqrt2]

lemma invSqrt2_symm (S : Matrix (Fin 2) (Fin 2) ℝ) : (invSqrt2 S)ᵀ = invSqrt2 S := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [invSqrt2]

lemma sqrt2_mul_self (S : Matrix (Fin 2) (Fin 2) ℝ) (hsym : S 1 0 = S 0 1)
    (hdet : 0 < S.det) (htr : 0 < S 0 0 + S 1 1) :
    sqrt2 S * sqrt2 S = S := by
  have hd_pos : 0 < S 0 0 * S 1 1 - S 0 1 ^ 2 := by
    have : S.det = S 0 0 * S 1 1 - S 0 1 ^ 2 := by rw [Matrix.det_fin_two, hsym]; ring
    linarith
  set d := Real.sqrt (S 0 0 * S 1 1 - S 0 1 ^ 2)
  have hd_nn : 0 < d := Real.sqrt_pos.mpr hd_pos
  have hd_sq : d ^ 2 = S 0 0 * S 1 1 - S 0 1 ^ 2 := Real.sq_sqrt hd_pos.le
  have hs_pos : 0 < S 0 0 + S 1 1 + 2 * d := by linarith
  set s := Real.sqrt (S 0 0 + S 1 1 + 2 * d)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
  have hs_sq : s ^ 2 = S 0 0 + S 1 1 + 2 * d := Real.sq_sqrt hs_pos.le
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, sqrt2, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hsym]
  · change (S 0 0 + d) / s * ((S 0 0 + d) / s) + S 0 1 / s * (S 0 1 / s) = S 0 0
    have hnum : (S 0 0 + d) ^ 2 + S 0 1 ^ 2 = S 0 0 * s ^ 2 := by
      rw [hs_sq]; linear_combination hd_sq
    calc (S 0 0 + d) / s * ((S 0 0 + d) / s) + S 0 1 / s * (S 0 1 / s)
        = ((S 0 0 + d) ^ 2 + S 0 1 ^ 2) / s ^ 2 := by ring
      _ = S 0 0 * s ^ 2 / s ^ 2 := by rw [hnum]
      _ = S 0 0 := by field_simp
  · change (S 0 0 + d) / s * (S 0 1 / s) + S 0 1 / s * ((S 1 1 + d) / s) = S 0 1
    have hnum : (S 0 0 + d) * S 0 1 + S 0 1 * (S 1 1 + d) = S 0 1 * s ^ 2 := by
      rw [hs_sq]; ring
    calc (S 0 0 + d) / s * (S 0 1 / s) + S 0 1 / s * ((S 1 1 + d) / s)
        = ((S 0 0 + d) * S 0 1 + S 0 1 * (S 1 1 + d)) / s ^ 2 := by ring
      _ = S 0 1 * s ^ 2 / s ^ 2 := by rw [hnum]
      _ = S 0 1 := by field_simp
  · change S 0 1 / s * ((S 0 0 + d) / s) + (S 1 1 + d) / s * (S 0 1 / s) = S 0 1
    have hnum : S 0 1 * (S 0 0 + d) + (S 1 1 + d) * S 0 1 = S 0 1 * s ^ 2 := by
      rw [hs_sq]; ring
    calc S 0 1 / s * ((S 0 0 + d) / s) + (S 1 1 + d) / s * (S 0 1 / s)
        = (S 0 1 * (S 0 0 + d) + (S 1 1 + d) * S 0 1) / s ^ 2 := by ring
      _ = S 0 1 * s ^ 2 / s ^ 2 := by rw [hnum]
      _ = S 0 1 := by field_simp
  · change S 0 1 / s * (S 0 1 / s) + (S 1 1 + d) / s * ((S 1 1 + d) / s) = S 1 1
    have hnum : S 0 1 ^ 2 + (S 1 1 + d) ^ 2 = S 1 1 * s ^ 2 := by
      rw [hs_sq]; linear_combination hd_sq
    calc S 0 1 / s * (S 0 1 / s) + (S 1 1 + d) / s * ((S 1 1 + d) / s)
        = (S 0 1 ^ 2 + (S 1 1 + d) ^ 2) / s ^ 2 := by ring
      _ = S 1 1 * s ^ 2 / s ^ 2 := by rw [hnum]
      _ = S 1 1 := by field_simp

lemma sqrt2_mul_invSqrt2 (S : Matrix (Fin 2) (Fin 2) ℝ) (hsym : S 1 0 = S 0 1)
    (hdet : 0 < S.det) (htr : 0 < S 0 0 + S 1 1) :
    sqrt2 S * invSqrt2 S = 1 := by
  have hd_pos : 0 < S 0 0 * S 1 1 - S 0 1 ^ 2 := by
    have : S.det = S 0 0 * S 1 1 - S 0 1 ^ 2 := by rw [Matrix.det_fin_two, hsym]; ring
    linarith
  set d := Real.sqrt (S 0 0 * S 1 1 - S 0 1 ^ 2)
  have hd_nn : 0 < d := Real.sqrt_pos.mpr hd_pos
  have hd_ne : d ≠ 0 := hd_nn.ne'
  have hd_sq : d ^ 2 = S 0 0 * S 1 1 - S 0 1 ^ 2 := Real.sq_sqrt hd_pos.le
  have hs_pos : 0 < S 0 0 + S 1 1 + 2 * d := by linarith
  set s := Real.sqrt (S 0 0 + S 1 1 + 2 * d)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
  have hs_sq : s ^ 2 = S 0 0 + S 1 1 + 2 * d := Real.sq_sqrt hs_pos.le
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, sqrt2, invSqrt2, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
  · change (S 0 0 + d) / s * ((S 1 1 + d) / (d * s)) + S 0 1 / s * (-S 0 1 / (d * s)) = 1
    have hnum : (S 0 0 + d) * (S 1 1 + d) - S 0 1 ^ 2 = d * s ^ 2 := by
      rw [hs_sq]; linear_combination -hd_sq
    calc (S 0 0 + d) / s * ((S 1 1 + d) / (d * s)) + S 0 1 / s * (-S 0 1 / (d * s))
        = ((S 0 0 + d) * (S 1 1 + d) - S 0 1 ^ 2) / (d * s ^ 2) := by ring
      _ = (d * s ^ 2) / (d * s ^ 2) := by rw [hnum]
      _ = 1 := by field_simp
  · change (S 0 0 + d) / s * (-S 0 1 / (d * s)) + S 0 1 / s * ((S 0 0 + d) / (d * s)) = 0
    ring
  · change S 0 1 / s * ((S 1 1 + d) / (d * s)) + (S 1 1 + d) / s * (-S 0 1 / (d * s)) = 0
    ring
  · change S 0 1 / s * (-S 0 1 / (d * s)) + (S 1 1 + d) / s * ((S 0 0 + d) / (d * s)) = 1
    have hnum : (S 1 1 + d) * (S 0 0 + d) - S 0 1 ^ 2 = d * s ^ 2 := by
      rw [hs_sq]; linear_combination -hd_sq
    calc S 0 1 / s * (-S 0 1 / (d * s)) + (S 1 1 + d) / s * ((S 0 0 + d) / (d * s))
        = ((S 1 1 + d) * (S 0 0 + d) - S 0 1 ^ 2) / (d * s ^ 2) := by ring
      _ = (d * s ^ 2) / (d * s ^ 2) := by rw [hnum]
      _ = 1 := by field_simp

lemma invSqrt2_mul_sqrt2 (S : Matrix (Fin 2) (Fin 2) ℝ) (hsym : S 1 0 = S 0 1)
    (hdet : 0 < S.det) (htr : 0 < S 0 0 + S 1 1) :
    invSqrt2 S * sqrt2 S = 1 := by
  have h := congrArg Matrix.transpose (sqrt2_mul_invSqrt2 S hsym hdet htr)
  rw [Matrix.transpose_mul, invSqrt2_symm, sqrt2_symm, Matrix.transpose_one] at h
  exact h

/-- Closed-form second singular value squared `λ₂(M)` of a `2 × 2` matrix `M`. -/
def lam2Of2 (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  let p := M 0 0 ^ 2 + M 1 0 ^ 2
  let q := M 0 0 * M 0 1 + M 1 0 * M 1 1
  let w := M 0 1 ^ 2 + M 1 1 ^ 2
  let Δ := Real.sqrt ((p - w) ^ 2 + 4 * q ^ 2)
  (p + w - Δ) / 2

/-- Closed-form first singular value squared `λ₁(M)` of a `2 × 2` matrix `M`. -/
def lam1Of2 (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  let p := M 0 0 ^ 2 + M 1 0 ^ 2
  let q := M 0 0 * M 0 1 + M 1 0 * M 1 1
  let w := M 0 1 ^ 2 + M 1 1 ^ 2
  let Δ := Real.sqrt ((p - w) ^ 2 + 4 * q ^ 2)
  (p + w + Δ) / 2

/-- Exact closed-form unit top right singular vector `v₁` of a `2 × 2` matrix `M`. -/
def topRightSingVec2 (M : Matrix (Fin 2) (Fin 2) ℝ) : Fin 2 → ℝ :=
  let p := M 0 0 ^ 2 + M 1 0 ^ 2
  let q := M 0 0 * M 0 1 + M 1 0 * M 1 1
  let w := M 0 1 ^ 2 + M 1 1 ^ 2
  let Δ := Real.sqrt ((p - w) ^ 2 + 4 * q ^ 2)
  let lam1 := (p + w + Δ) / 2
  if q ≠ 0 then
    let nrm := Real.sqrt (q ^ 2 + (lam1 - p) ^ 2)
    ![q / nrm, (lam1 - p) / nrm]
  else if w ≤ p then ![1, 0] else ![0, 1]

lemma topRightSingVec2_unit (M : Matrix (Fin 2) (Fin 2) ℝ) :
    let v := topRightSingVec2 M
    (v 0) ^ 2 + (v 1) ^ 2 = 1 := by
  unfold topRightSingVec2
  dsimp only
  split_ifs with hq hwp
  · set p := M 0 0 ^ 2 + M 1 0 ^ 2
    set q := M 0 0 * M 0 1 + M 1 0 * M 1 1
    set w := M 0 1 ^ 2 + M 1 1 ^ 2
    set Δ := Real.sqrt ((p - w) ^ 2 + 4 * q ^ 2)
    set lam1 := (p + w + Δ) / 2
    have hpos : 0 < q ^ 2 + (lam1 - p) ^ 2 := by positivity
    set nrm := Real.sqrt (q ^ 2 + (lam1 - p) ^ 2)
    have hnsq : nrm ^ 2 = q ^ 2 + (lam1 - p) ^ 2 := Real.sq_sqrt hpos.le
    have hnne : nrm ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    field_simp; linarith
  · norm_num
  · norm_num

lemma topRightSingVec2_eigen (M : Matrix (Fin 2) (Fin 2) ℝ) :
    let v := topRightSingVec2 M
    let p := M 0 0 ^ 2 + M 1 0 ^ 2
    let q := M 0 0 * M 0 1 + M 1 0 * M 1 1
    let w := M 0 1 ^ 2 + M 1 1 ^ 2
    let lam1 := lam1Of2 M
    p * v 0 + q * v 1 = lam1 * v 0 ∧ q * v 0 + w * v 1 = lam1 * v 1 := by
  unfold topRightSingVec2 lam1Of2
  dsimp only
  set p := M 0 0 ^ 2 + M 1 0 ^ 2
  set q := M 0 0 * M 0 1 + M 1 0 * M 1 1
  set w := M 0 1 ^ 2 + M 1 1 ^ 2
  set Δ := Real.sqrt ((p - w) ^ 2 + 4 * q ^ 2)
  have hΔsq : Δ ^ 2 = (p - w) ^ 2 + 4 * q ^ 2 := Real.sq_sqrt (by positivity)
  have hΔnn : 0 ≤ Δ := Real.sqrt_nonneg _
  split_ifs with hq hwp
  · set lam1 := (p + w + Δ) / 2
    have hpos : 0 < q ^ 2 + (lam1 - p) ^ 2 := by positivity
    set nrm := Real.sqrt (q ^ 2 + (lam1 - p) ^ 2)
    have hnne : nrm ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    constructor
    · field_simp; ring
    · field_simp; linear_combination -(1 / 4) * hΔsq
  · push_neg at hq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hq]
    have hΔeq : Δ = p - w := by
      have : Δ ^ 2 = (p - w) ^ 2 := by rw [hΔsq, hq]; ring
      nlinarith
    constructor <;> (rw [hΔeq]; ring)
  · push_neg at hq hwp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hq]
    have hΔeq : Δ = w - p := by
      have : Δ ^ 2 = (w - p) ^ 2 := by rw [hΔsq, hq]; ring
      nlinarith
    constructor <;> (rw [hΔeq]; ring)

/-- Exact closed-form best rank-`≤ 1` SVD truncation `[M]₁ = (M v₁) v₁ᵀ` of a `2 × 2` matrix. -/
def bestRank1Approx2 (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.vecMulVec (M.mulVec (topRightSingVec2 M)) (topRightSingVec2 M)

lemma bestRank1Approx2_rank_le_one (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (bestRank1Approx2 M).rank ≤ 1 :=
  rank_vecMulVec_le_one _ _

/-- **2 × 2 Eckart–Young–Mirsky Theorem (Elementary Proof):**
`bestRank1Approx2 M` achieves `frobSq2 (M - [M]₁) = λ₂(M) ≤ frobSq2 (M - B)`
for every `2 × 2` matrix `B` with `B.rank ≤ 1`. -/
theorem bestRank1Approx2_optimal (M B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.rank ≤ 1) :
    frobSq2 (M - bestRank1Approx2 M) ≤ frobSq2 (M - B) := by
  set p := M 0 0 ^ 2 + M 1 0 ^ 2
  set q := M 0 0 * M 0 1 + M 1 0 * M 1 1
  set w := M 0 1 ^ 2 + M 1 1 ^ 2
  set Δ := Real.sqrt ((p - w) ^ 2 + 4 * q ^ 2)
  set lam1 := lam1Of2 M
  set lam2 := lam2Of2 M
  set v := topRightSingVec2 M
  have hunit : v 0 ^ 2 + v 1 ^ 2 = 1 := topRightSingVec2_unit M
  have ⟨he1, he2⟩ := topRightSingVec2_eigen M
  have htr : lam1 + lam2 = p + w := by simp only [lam1, lam2, lam1Of2, lam2Of2]; ring
  have hgap : 0 ≤ lam1 - lam2 := by
    have : lam1 - lam2 = Δ := by simp only [lam1, lam2, lam1Of2, lam2Of2]; ring
    rw [this]; exact Real.sqrt_nonneg _
  -- Step 1: frobSq2 (M - bestRank1Approx2 M) = lam2
  have hlhs : frobSq2 (M - bestRank1Approx2 M) = lam2 := by
    have hvG : p * v 0 ^ 2 + 2 * q * v 0 * v 1 + w * v 1 ^ 2 = lam1 := by
      linear_combination v 0 * he1 + v 1 * he2 + lam1 * hunit
    have hexp : frobSq2 (M - bestRank1Approx2 M) =
        (p + w) - (p * v 0 ^ 2 + 2 * q * v 0 * v 1 + w * v 1 ^ 2) * (2 - (v 0 ^ 2 + v 1 ^ 2)) := by
      simp only [frobSq2, bestRank1Approx2, Matrix.sub_apply, Matrix.vecMulVec_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, p, q, w, v]
      ring
    rw [hexp, hvG, hunit]; linarith
  -- Step 2: ∃ unit z with B.mulVec z = 0, and frobSq2 (M - B) ≥ ‖M z‖² ≥ lam2
  obtain ⟨z, hz_unit, hz_ker⟩ := exists_unit_ker_of_det_eq_zero B (det_eq_zero_of_rank_le_one B hB)
  have hcs : ((M - B).mulVec z 0) ^ 2 + ((M - B).mulVec z 1) ^ 2 ≤ frobSq2 (M - B) := by
    have hlag : frobSq2 (M - B) - (((M - B).mulVec z 0) ^ 2 + ((M - B).mulVec z 1) ^ 2) =
        ((M - B) 0 0 * z 1 - (M - B) 0 1 * z 0) ^ 2 +
        ((M - B) 1 0 * z 1 - (M - B) 1 1 * z 0) ^ 2 := by
      simp only [frobSq2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination ((M - B) 0 0 ^ 2 + (M - B) 0 1 ^ 2 + (M - B) 1 0 ^ 2 + (M - B) 1 1 ^ 2) * (-hz_unit)
    linarith [sq_nonneg ((M - B) 0 0 * z 1 - (M - B) 0 1 * z 0),
      sq_nonneg ((M - B) 1 0 * z 1 - (M - B) 1 1 * z 0)]
  have hMBz : (M - B).mulVec z = M.mulVec z := by
    rw [Matrix.sub_mulVec, hz_ker, sub_zero]
  rw [hMBz] at hcs
  have hMz : (M.mulVec z 0) ^ 2 + (M.mulVec z 1) ^ 2 =
      p * z 0 ^ 2 + 2 * q * z 0 * z 1 + w * z 1 ^ 2 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, p, q, w]; ring
  -- Orthogonal decomposition of z in basis {v, v_perp}
  let c1 := v 0 * z 0 + v 1 * z 1
  let c2 := -v 1 * z 0 + v 0 * z 1
  have hz_eq0 : z 0 = c1 * v 0 - c2 * v 1 := by
    simp only [c1, c2]; linear_combination -z 0 * hunit
  have hz_eq1 : z 1 = c1 * v 1 + c2 * v 0 := by
    simp only [c1, c2]; linear_combination -z 1 * hunit
  have hc_unit : c1 ^ 2 + c2 ^ 2 = 1 := by
    simp only [c1, c2]; linear_combination (z 0 ^ 2 + z 1 ^ 2) * hunit + hz_unit
  -- v_perp is eigenvector for lam2
  have hpv1 : p * (-v 1) + q * v 0 = lam2 * (-v 1) := by
    linear_combination he2 + v 1 * htr
  have hpv2 : q * (-v 1) + w * v 0 = lam2 * v 0 := by
    linear_combination -he1 - v 0 * htr
  have hray : p * z 0 ^ 2 + 2 * q * z 0 * z 1 + w * z 1 ^ 2 =
      lam1 * c1 ^ 2 + lam2 * c2 ^ 2 := by
    have hGz0 : p * z 0 + q * z 1 = lam1 * c1 * v 0 + lam2 * c2 * (-v 1) := by
      rw [hz_eq0, hz_eq1]; linear_combination c1 * he1 + c2 * hpv1
    have hGz1 : q * z 0 + w * z 1 = lam1 * c1 * v 1 + lam2 * c2 * v 0 := by
      rw [hz_eq0, hz_eq1]; linear_combination c1 * he2 + c2 * hpv2
    calc p * z 0 ^ 2 + 2 * q * z 0 * z 1 + w * z 1 ^ 2
        = (p * z 0 + q * z 1) * z 0 + (q * z 0 + w * z 1) * z 1 := by ring
      _ = (lam1 * c1 * v 0 + lam2 * c2 * (-v 1)) * (c1 * v 0 - c2 * v 1) +
          (lam1 * c1 * v 1 + lam2 * c2 * v 0) * (c1 * v 1 + c2 * v 0) := by
            rw [hGz0, hGz1, hz_eq0, hz_eq1]
      _ = (lam1 * c1 ^ 2 + lam2 * c2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
      _ = lam1 * c1 ^ 2 + lam2 * c2 ^ 2 := by rw [hunit, mul_one]
  rw [hlhs]
  have hge : lam2 ≤ lam1 * c1 ^ 2 + lam2 * c2 ^ 2 := by
    have : lam1 * c1 ^ 2 + lam2 * c2 ^ 2 - lam2 = (lam1 - lam2) * c1 ^ 2 := by
      linear_combination lam2 * hc_unit
    linarith [mul_nonneg hgap (sq_nonneg c1)]
  linarith

/-- Closed-form weighted reduced-rank regression (rank `≤ 1`) for `n = 2`:
`Ã₂ = D_W⁻¹ · [D_W · Cov(T_c, Y_c) · Σ_Y^{-1/2}]₁ · Σ_Y^{-1/2}`. -/
def closedFormRRR2 (W : Fin 2 → ℝ) (T Y : Fin N → Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let Smh := invSqrt2 (covMat (centered Y))
  let covTY : Matrix (Fin 2) (Fin 2) ℝ := crossCovMat (centered T) (centered Y)
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal W * covTY * Smh
  Matrix.diagonal (fun k => (W k)⁻¹) * bestRank1Approx2 M * Smh

/-- Exact closed-form optimal bias paired with `closedFormRRR2`. -/
def closedFormBias2 (W : Fin 2 → ℝ) (T Y : Fin N → Fin 2 → ℝ) : Fin 2 → ℝ :=
  optBias T Y (closedFormRRR2 W T Y)

theorem closedFormRRR2_rank_le_one (W : Fin 2 → ℝ) (T Y : Fin N → Fin 2 → ℝ) :
    (closedFormRRR2 W T Y).rank ≤ 1 := by
  unfold closedFormRRR2
  exact le_trans (rank_mul_le_left_fin _ _)
    (le_trans (rank_mul_le_right_fin _ _) (bestRank1Approx2_rank_le_one _))

/-- Exact Pythagoras identity relating `weightedCenteredLoss` to `frobSq2`. -/
lemma weightedCenteredLoss_eq_pythagoras (hN : 0 < N) (W : Fin 2 → ℝ) (T Y : Fin N → Fin 2 → ℝ)
    (hdet : 0 < (covMat (centered Y)).det)
    (htr : 0 < covMat (centered Y) 0 0 + covMat (centered Y) 1 1)
    (B : Matrix (Fin 2) (Fin 2) ℝ) :
    let S := covMat (centered Y)
    let Sh := sqrt2 S
    let Smh := invSqrt2 S
    let covTY : Matrix (Fin 2) (Fin 2) ℝ := crossCovMat (centered T) (centered Y)
    let M := Matrix.diagonal W * covTY * Smh
    weightedCenteredLoss W T Y B =
      (weightedCenteredLoss W T Y 0 - (N : ℝ) * frobSq2 M) +
      (N : ℝ) * frobSq2 (M - Matrix.diagonal W * B * Sh) := by
  intro S Sh Smh covTY M
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsym : S 1 0 = S 0 1 := by
    simp only [S, covMat, crossCovMat, Matrix.of_apply]; congr 1
    apply Finset.sum_congr rfl; intro i _; ring
  have hSh_sq : Sh * Sh = S := sqrt2_mul_self S hsym hdet htr
  have hSh_sym : Shᵀ = Sh := sqrt2_symm S
  have hfrob_tr : ∀ X : Matrix (Fin 2) (Fin 2) ℝ, frobSq2 X = (X * Xᵀ).trace := by
    intro X; simp only [frobSq2, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two]; ring
  have hcross : (M * (Matrix.diagonal W * B * Sh)ᵀ).trace =
      (∑ i : Fin N, ∑ k : Fin 2, (W k) ^ 2 * centered T i k * (B.mulVec (centered Y i)) k) / (N : ℝ) := by
    have htr_eq : (M * (Matrix.diagonal W * B * Sh)ᵀ).trace =
        (Matrix.diagonal W * covTY * (Matrix.diagonal W * B)ᵀ).trace := by
      rw [Matrix.transpose_mul (Matrix.diagonal W * B) Sh, hSh_sym]
      calc (Matrix.diagonal W * covTY * Smh * (Sh * (Matrix.diagonal W * B)ᵀ)).trace
          = (Matrix.diagonal W * covTY * (Smh * Sh) * (Matrix.diagonal W * B)ᵀ).trace := by
              simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal W * covTY * (Matrix.diagonal W * B)ᵀ).trace := by
              rw [invSqrt2_mul_sqrt2 S hsym hdet htr, Matrix.mul_one]
    rw [htr_eq]
    have hterm : ∀ i : Fin N,
        (W 0 * (centered T i 0 * centered Y i 0) * (W 0 * B 0 0) +
         W 0 * (centered T i 0 * centered Y i 1) * (W 0 * B 0 1) +
         W 1 * (centered T i 1 * centered Y i 0) * (W 1 * B 1 0) +
         W 1 * (centered T i 1 * centered Y i 1) * (W 1 * B 1 1)) =
        (W 0 ^ 2 * centered T i 0 * (B 0 0 * centered Y i 0 + B 0 1 * centered Y i 1) +
         W 1 ^ 2 * centered T i 1 * (B 1 0 * centered Y i 0 + B 1 1 * centered Y i 1)) := by
      intro i; ring
    have hlhs : (Matrix.diagonal W * covTY * (Matrix.diagonal W * B)ᵀ).trace =
        (W 0 * (∑ i : Fin N, centered T i 0 * centered Y i 0) * (W 0 * B 0 0) +
         W 0 * (∑ i : Fin N, centered T i 0 * centered Y i 1) * (W 0 * B 0 1) +
         W 1 * (∑ i : Fin N, centered T i 1 * centered Y i 0) * (W 1 * B 1 0) +
         W 1 * (∑ i : Fin N, centered T i 1 * centered Y i 1) * (W 1 * B 1 1)) / (N : ℝ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, Fin.sum_univ_two, covTY, crossCovMat, Matrix.of_apply,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero,
        Finset.sum_ite_eq']
      ring
    rw [hlhs]; congr 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => hterm i)
  have hquad : ((Matrix.diagonal W * B * Sh) * (Matrix.diagonal W * B * Sh)ᵀ).trace =
      (∑ i : Fin N, ∑ k : Fin 2, (W k) ^ 2 * ((B.mulVec (centered Y i)) k) ^ 2) / (N : ℝ) := by
    have htr_eq : ((Matrix.diagonal W * B * Sh) * (Matrix.diagonal W * B * Sh)ᵀ).trace =
        (Matrix.diagonal W * B * S * (Matrix.diagonal W * B)ᵀ).trace := by
      rw [Matrix.transpose_mul (Matrix.diagonal W * B) Sh, hSh_sym]
      calc (Matrix.diagonal W * B * Sh * (Sh * (Matrix.diagonal W * B)ᵀ)).trace
          = (Matrix.diagonal W * B * (Sh * Sh) * (Matrix.diagonal W * B)ᵀ).trace := by
              simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal W * B * S * (Matrix.diagonal W * B)ᵀ).trace := by rw [hSh_sq]
    rw [htr_eq]
    have hlhs : (Matrix.diagonal W * B * S * (Matrix.diagonal W * B)ᵀ).trace =
        ((W 0 * B 0 0) ^ 2 * (∑ i : Fin N, centered Y i 0 * centered Y i 0) +
         2 * (W 0 * B 0 0) * (W 0 * B 0 1) * (∑ i : Fin N, centered Y i 0 * centered Y i 1) +
         (W 0 * B 0 1) ^ 2 * (∑ i : Fin N, centered Y i 1 * centered Y i 1) +
         (W 1 * B 1 0) ^ 2 * (∑ i : Fin N, centered Y i 0 * centered Y i 0) +
         2 * (W 1 * B 1 0) * (W 1 * B 1 1) * (∑ i : Fin N, centered Y i 0 * centered Y i 1) +
         (W 1 * B 1 1) ^ 2 * (∑ i : Fin N, centered Y i 1 * centered Y i 1)) / (N : ℝ) := by
      have hsym_sum : ∑ i : Fin N, centered Y i 1 * centered Y i 0 =
          ∑ i : Fin N, centered Y i 0 * centered Y i 1 :=
        Finset.sum_congr rfl (fun i _ => mul_comm _ _)
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, Fin.sum_univ_two, S, covMat, crossCovMat, Matrix.of_apply,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero,
        Finset.sum_ite_eq', hsym_sum]
      ring
    rw [hlhs]; congr 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hsub_frob : frobSq2 (M - Matrix.diagonal W * B * Sh) =
      frobSq2 M - 2 * (M * (Matrix.diagonal W * B * Sh)ᵀ).trace +
      ((Matrix.diagonal W * B * Sh) * (Matrix.diagonal W * B * Sh)ᵀ).trace := by
    rw [hfrob_tr M]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.sub_apply, frobSq2, Fin.sum_univ_two]
    ring
  rw [hsub_frob, hcross, hquad]
  have hloss_exp : weightedCenteredLoss W T Y B =
      weightedCenteredLoss W T Y 0 -
      2 * (∑ i : Fin N, ∑ k : Fin 2, (W k) ^ 2 * centered T i k * (B.mulVec (centered Y i)) k) +
      (∑ i : Fin N, ∑ k : Fin 2, (W k) ^ 2 * ((B.mulVec (centered Y i)) k) ^ 2) := by
    unfold weightedCenteredLoss
    simp only [Matrix.zero_mulVec, Pi.zero_apply, sub_zero, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro k _; ring
  rw [hloss_exp]
  field_simp
  ring

/-- **Global Optimality Theorem for `closedFormRRR2`:**
For any positive weights `W` and any ensemble with invertible `2 × 2` covariance `Σ_Y`,
`closedFormRRR2 W T Y` has `rank ≤ 1` and globally minimizes `weightedCenteredLoss W T Y`
over **all** `B : Matrix (Fin 2) (Fin 2) ℝ` with `B.rank ≤ 1`. -/
theorem closedFormRRR2_isRankLeROpt (hN : 0 < N) (W : Fin 2 → ℝ) (hW : ∀ k, 0 < W k)
    (T Y : Fin N → Fin 2 → ℝ)
    (hdet : 0 < (covMat (centered Y)).det)
    (htr : 0 < covMat (centered Y) 0 0 + covMat (centered Y) 1 1) :
    IsRankLeROpt 1 W T Y (closedFormRRR2 W T Y) := by
  refine ⟨closedFormRRR2_rank_le_one W T Y, fun B hB => ?_⟩
  set S := covMat (centered Y)
  set Sh := sqrt2 S
  set Smh := invSqrt2 S
  set covTY : Matrix (Fin 2) (Fin 2) ℝ := crossCovMat (centered T) (centered Y)
  set M := Matrix.diagonal W * covTY * Smh
  have hsym : S 1 0 = S 0 1 := by
    simp only [S, covMat, crossCovMat, Matrix.of_apply]; congr 1
    apply Finset.sum_congr rfl; intro i _; ring
  have hDw_mul : Matrix.diagonal W * Matrix.diagonal (fun k => (W k)⁻¹) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, (hW 0).ne', (hW 1).ne']
  have hcancel : Matrix.diagonal W * closedFormRRR2 W T Y * Sh = bestRank1Approx2 M := by
    unfold closedFormRRR2
    calc Matrix.diagonal W * (Matrix.diagonal (fun k => (W k)⁻¹) * bestRank1Approx2 M * Smh) * Sh
        = (Matrix.diagonal W * Matrix.diagonal (fun k => (W k)⁻¹)) * bestRank1Approx2 M * (Smh * Sh) := by
            simp only [Matrix.mul_assoc]
      _ = bestRank1Approx2 M := by
            rw [hDw_mul, invSqrt2_mul_sqrt2 S hsym hdet htr, Matrix.one_mul, Matrix.mul_one]
  have hrank_C : (Matrix.diagonal W * B * Sh).rank ≤ 1 :=
    le_trans (rank_mul_le_left_fin _ _) (le_trans (rank_mul_le_right_fin _ _) hB)
  rw [weightedCenteredLoss_eq_pythagoras hN W T Y hdet htr (closedFormRRR2 W T Y),
    weightedCenteredLoss_eq_pythagoras hN W T Y hdet htr B, hcancel]
  have hopt := bestRank1Approx2_optimal M (Matrix.diagonal W * B * Sh) hrank_C
  have hNn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  linarith [mul_le_mul_of_nonneg_left hopt hNn]

/-- Complete strictly closed-form `2 × 2` curvature-coupled update (zero iterative solvers). -/
def closedFormCurvUpdate2 (hN : 0 < N) (dψ d2ψ : ℝ → ℝ) (yt u : Fin N → Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ × (Fin 2 → ℝ) :=
  let A₀ := closedFormRRR2 (fun _ => 1) u yt
  let b₀ := closedFormBias2 (fun _ => 1) u yt
  let W := channelWeightMax hN dψ d2ψ yt u A₀ b₀
  let t := curvTarget dψ d2ψ W yt u A₀ b₀
  (closedFormRRR2 W t yt, closedFormBias2 W t yt)

/-- **Closed-Form `2 × 2` Strict Dominance Theorem:**
Connects the explicit closed-form baseline `(closedFormRRR2, closedFormBias2)` and the
explicit closed-form curvature update `closedFormCurvUpdate2` directly to `strict_dominance_theorem`. -/
theorem closedFormCurvUpdate2_dominates (hN : 0 < N) {ψ₂ dψ d2ψ : ℝ → ℝ} {M₂ M₃ : ℝ}
    (hT : HasTaylorBounds ψ₂ dψ d2ψ M₂ M₃)
    (yt u : Fin N → Fin 2 → ℝ)
    (hdet : 0 < (covMat (centered yt)).det)
    (htr : 0 < covMat (centered yt) 0 0 + covMat (centered yt) 1 1)
    (hmargin :
      let A₀ := closedFormRRR2 (fun _ => 1) u yt
      let b₀ := closedFormBias2 (fun _ => 1) u yt
      let W := channelWeightMax hN dψ d2ψ yt u A₀ b₀
      let (A_c, b_c) := closedFormCurvUpdate2 hN dψ d2ψ yt u
      taylorRemBound dψ d2ψ M₂ M₃ yt u A₀ b₀ A_c b_c <
        totalGain dψ d2ψ W yt u A₀ b₀ A_c b_c) :
    let A₀ := closedFormRRR2 (fun _ => 1) u yt
    let b₀ := closedFormBias2 (fun _ => 1) u yt
    let (A_c, b_c) := closedFormCurvUpdate2 hN dψ d2ψ yt u
    A₀.rank ≤ 1 ∧
    A_c.rank ≤ 1 ∧
    outputLoss ψ₂ u yt A_c b_c < outputLoss ψ₂ u yt A₀ b₀ := by
  intro A₀ b₀
  let W := channelWeightMax hN dψ d2ψ yt u A₀ b₀
  have hfirst : IsFirstOrderAligned 1 yt u A₀ b₀ :=
    ⟨closedFormRRR2_isRankLeROpt hN (fun _ => 1) (fun _ => by norm_num) u yt hdet htr, rfl⟩
  have hcurv : IsCurvatureAligned 1 dψ d2ψ W yt u A₀ b₀
      (closedFormCurvUpdate2 hN dψ d2ψ yt u).1 (closedFormCurvUpdate2 hN dψ d2ψ yt u).2 :=
    ⟨channelWeightMax_pos hN dψ d2ψ yt u A₀ b₀,
      abs_effSlope_le_channelWeightMax hN dψ d2ψ yt u A₀ b₀,
      closedFormRRR2_isRankLeROpt hN W (channelWeightMax_pos hN dψ d2ψ yt u A₀ b₀) _ yt hdet htr,
      rfl⟩
  exact strict_dominance_theorem hN hT W yt u A₀ b₀ _ _ hfirst hcurv hmargin

/-! ## Section 4: Verified Interval Arithmetic Helper (Pure Kernel Proofs) -/

/-- Certified real enclosure `lo ≤ x ≤ hi`. -/
structure Ival (x : ℝ) where
  lo : ℝ
  hi : ℝ
  hlo : lo ≤ x
  hhi : x ≤ hi

def Ival.pt (x : ℝ) : Ival x := ⟨x, x, le_rfl, le_rfl⟩

def Ival.widen {x : ℝ} (a : Ival x) (l h : ℝ) (hl : l ≤ a.lo) (hh : a.hi ≤ h) : Ival x :=
  ⟨l, h, hl.trans a.hlo, a.hhi.trans hh⟩

def Ival.add {x y : ℝ} (a : Ival x) (b : Ival y) : Ival (x + y) :=
  ⟨a.lo + b.lo, a.hi + b.hi, add_le_add a.hlo b.hlo, add_le_add a.hhi b.hhi⟩

def Ival.sub {x y : ℝ} (a : Ival x) (b : Ival y) : Ival (x - y) :=
  ⟨a.lo - b.hi, a.hi - b.lo, sub_le_sub a.hlo b.hhi, sub_le_sub a.hhi b.hlo⟩

def Ival.neg {x : ℝ} (a : Ival x) : Ival (-x) :=
  ⟨-a.hi, -a.lo, neg_le_neg a.hhi, neg_le_neg a.hlo⟩

def Ival.mul_pos_pos {x y : ℝ} (a : Ival x) (b : Ival y)
    (ha : 0 ≤ a.lo) (hb : 0 ≤ b.lo) : Ival (x * y) :=
  ⟨a.lo * b.lo, a.hi * b.hi,
    mul_le_mul a.hlo b.hlo hb (ha.trans a.hlo),
    mul_le_mul a.hhi b.hhi (hb.trans b.hlo) (ha.trans (a.hlo.trans a.hhi))⟩

def Ival.mul {x y : ℝ} (a : Ival x) (b : Ival y) : Ival (x * y) :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4), by
    have hleft : ∀ t : ℝ, a.lo ≤ t → t ≤ a.hi →
        min (a.lo * y) (a.hi * y) ≤ t * y := fun t h1 h2 => by
      by_cases hy : 0 ≤ y
      · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right h1 hy)
      · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right h2 (le_of_not_ge hy))
    have hmid1 : min p1 p2 ≤ a.lo * y := by
      by_cases ha : 0 ≤ a.lo
      · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left b.hlo ha)
      · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left b.hhi (le_of_not_ge ha))
    have hmid2 : min p3 p4 ≤ a.hi * y := by
      by_cases ha : 0 ≤ a.hi
      · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left b.hlo ha)
      · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left b.hhi (le_of_not_ge ha))
    exact le_trans (min_le_min hmid1 hmid2) (hleft x a.hlo a.hhi),
   by
    have hleft : ∀ t : ℝ, a.lo ≤ t → t ≤ a.hi →
        t * y ≤ max (a.lo * y) (a.hi * y) := fun t h1 h2 => by
      by_cases hy : 0 ≤ y
      · exact le_trans (mul_le_mul_of_nonneg_right h2 hy) (le_max_right _ _)
      · exact le_trans (mul_le_mul_of_nonpos_right h1 (le_of_not_ge hy)) (le_max_left _ _)
    have hmid1 : a.lo * y ≤ max p1 p2 := by
      by_cases ha : 0 ≤ a.lo
      · exact le_trans (mul_le_mul_of_nonneg_left b.hhi ha) (le_max_right _ _)
      · exact le_trans (mul_le_mul_of_nonpos_left b.hlo (le_of_not_ge ha)) (le_max_left _ _)
    have hmid2 : a.hi * y ≤ max p3 p4 := by
      by_cases ha : 0 ≤ a.hi
      · exact le_trans (mul_le_mul_of_nonneg_left b.hhi ha) (le_max_right _ _)
      · exact le_trans (mul_le_mul_of_nonpos_left b.hlo (le_of_not_ge ha)) (le_max_left _ _)
    exact le_trans (hleft x a.hlo a.hhi) (max_le_max hmid1 hmid2)⟩

def Ival.sq {x : ℝ} (a : Ival x) : Ival (x ^ 2) :=
  ⟨if 0 ≤ a.lo then a.lo ^ 2 else if a.hi ≤ 0 then a.hi ^ 2 else 0,
   max (a.lo ^ 2) (a.hi ^ 2),
   by
    split_ifs with h1 h2
    · nlinarith [a.hlo]
    · nlinarith [a.hhi]
    · exact sq_nonneg x,
   by
    have h1 := a.hlo; have h2 := a.hhi
    by_cases hx : 0 ≤ x
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · push_neg at hx; exact le_trans (by nlinarith) (le_max_left _ _)⟩

def Ival.abs {x : ℝ} (a : Ival x) : Ival |x| :=
  ⟨if 0 ≤ a.lo then a.lo else if a.hi ≤ 0 then -a.hi else 0,
   max (-a.lo) a.hi,
   by
    split_ifs with h1 h2
    · rw [abs_of_nonneg (h1.trans a.hlo)]; exact a.hlo
    · rw [abs_of_nonpos (a.hhi.trans h2)]; linarith [a.hhi]
    · exact abs_nonneg x,
   abs_le.mpr ⟨by linarith [a.hlo, le_max_left (-a.lo) a.hi],
     by linarith [a.hhi, le_max_right (-a.lo) a.hi]⟩⟩

def Ival.inv_pos {x : ℝ} (a : Ival x) (hpos : 0 < a.lo) : Ival x⁻¹ :=
  ⟨a.hi⁻¹, a.lo⁻¹,
    inv_anti₀ (lt_of_lt_of_le hpos a.hlo) a.hhi,
    inv_anti₀ hpos a.hlo⟩

def Ival.div_pos {x y : ℝ} (a : Ival x) (b : Ival y) (hpos : 0 < b.lo) : Ival (x / y) := by
  have := a.mul (b.inv_pos hpos)
  rw [← div_eq_mul_inv] at this
  exact this

def Ival.sqrt {x : ℝ} (a : Ival x) (l h : ℝ) (hl0 : 0 ≤ l) (hh0 : 0 ≤ h)
    (hl : l ^ 2 ≤ a.lo) (hh : a.hi ≤ h ^ 2) : Ival (Real.sqrt x) :=
  ⟨l, h,
    by rw [← Real.sqrt_sq hl0]; exact Real.sqrt_le_sqrt (hl.trans a.hlo),
    by rw [← Real.sqrt_sq hh0]; exact Real.sqrt_le_sqrt (a.hhi.trans hh)⟩

def Ival.mul_w {x y : ℝ} (a : Ival x) (b : Ival y) (l h : ℝ)
    (hl : l ≤ a.lo * b.lo ∧ l ≤ a.lo * b.hi ∧ l ≤ a.hi * b.lo ∧ l ≤ a.hi * b.hi)
    (hh : a.lo * b.lo ≤ h ∧ a.lo * b.hi ≤ h ∧ a.hi * b.lo ≤ h ∧ a.hi * b.hi ≤ h) :
    Ival (x * y) :=
  (a.mul b).widen l h
    (le_min (le_min hl.1 hl.2.1) (le_min hl.2.2.1 hl.2.2.2))
    (max_le (max_le hh.1 hh.2.1) (max_le hh.2.2.1 hh.2.2.2))

def Ival.add_w {x y : ℝ} (a : Ival x) (b : Ival y) (l h : ℝ)
    (hl : l ≤ a.lo + b.lo) (hh : a.hi + b.hi ≤ h) : Ival (x + y) :=
  (a.add b).widen l h hl hh

def Ival.sub_w {x y : ℝ} (a : Ival x) (b : Ival y) (l h : ℝ)
    (hl : l ≤ a.lo - b.hi) (hh : a.hi - b.lo ≤ h) : Ival (x - y) :=
  (a.sub b).widen l h hl hh

def Ival.sq_pos_w {x : ℝ} (a : Ival x) (ha : 0 ≤ a.lo) (l h : ℝ)
    (hl : l ≤ a.lo ^ 2) (hh : a.hi ^ 2 ≤ h) : Ival (x ^ 2) :=
  ⟨l, h, by nlinarith [a.hlo], by nlinarith [a.hlo, a.hhi]⟩

def Ival.sq_neg_w {x : ℝ} (a : Ival x) (ha : a.hi ≤ 0) (l h : ℝ)
    (hl : l ≤ a.hi ^ 2) (hh : a.lo ^ 2 ≤ h) : Ival (x ^ 2) :=
  ⟨l, h, by nlinarith [a.hhi], by nlinarith [a.hlo, a.hhi]⟩

def Ival.sq_mix_w {x : ℝ} (a : Ival x) (l h : ℝ)
    (hl : l ≤ 0) (hh1 : a.lo ^ 2 ≤ h) (hh2 : a.hi ^ 2 ≤ h) : Ival (x ^ 2) :=
  ⟨l, h, hl.trans (sq_nonneg x), by
    by_cases hx : 0 ≤ x
    · nlinarith [a.hhi]
    · nlinarith [a.hlo]⟩

def Ival.abs_pos_w {x : ℝ} (a : Ival x) (ha : 0 ≤ a.lo) (l h : ℝ)
    (hl : l ≤ a.lo) (hh : a.hi ≤ h) : Ival |x| :=
  ⟨l, h, by rw [abs_of_nonneg (ha.trans a.hlo)]; exact hl.trans a.hlo,
    by rw [abs_of_nonneg (ha.trans a.hlo)]; exact a.hhi.trans hh⟩

def Ival.abs_neg_w {x : ℝ} (a : Ival x) (ha : a.hi ≤ 0) (l h : ℝ)
    (hl : l ≤ -a.hi) (hh : -a.lo ≤ h) : Ival |x| :=
  ⟨l, h, by rw [abs_of_nonpos (a.hhi.trans ha)]; linarith [a.hhi],
    by rw [abs_of_nonpos (a.hhi.trans ha)]; linarith [a.hlo]⟩

def Ival.abs_mix_w {x : ℝ} (a : Ival x) (l h : ℝ)
    (hl : l ≤ 0) (hh1 : -a.lo ≤ h) (hh2 : a.hi ≤ h) : Ival |x| :=
  ⟨l, h, hl.trans (abs_nonneg x), abs_le.mpr ⟨by linarith [a.hlo], by linarith [a.hhi]⟩⟩

def Ival.div_pos_w {x y : ℝ} (a : Ival x) (b : Ival y) (hb : 0 < b.lo) (l h : ℝ)
    (hl : l * b.hi ≤ a.lo ∧ l * b.lo ≤ a.lo)
    (hh : a.hi ≤ h * b.hi ∧ a.hi ≤ h * b.lo) :
    Ival (x / y) := by
  have hy_pos : 0 < y := lt_of_lt_of_le hb b.hlo
  refine ⟨l, h, ?_, ?_⟩
  · rw [le_div_iff₀ hy_pos]
    by_cases hl0 : 0 ≤ l
    · exact (mul_le_mul_of_nonneg_left b.hhi hl0).trans (hl.1.trans a.hlo)
    · push_neg at hl0
      exact (mul_le_mul_of_nonpos_left b.hlo hl0.le).trans (hl.2.trans a.hlo)
  · rw [div_le_iff₀ hy_pos]
    by_cases hh0 : 0 ≤ h
    · exact a.hhi.trans (hh.2.trans (mul_le_mul_of_nonneg_left b.hlo hh0))
    · push_neg at hh0
      exact a.hhi.trans (hh.1.trans (mul_le_mul_of_nonpos_left b.hhi hh0.le))

end CurvComp

end
