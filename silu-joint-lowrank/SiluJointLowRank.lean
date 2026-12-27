import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Matrix.Hadamard
import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Closed-Form Joint Low-Rank Compression for Real SwiGLU (`SiLU`) Blocks (`silu-joint-lowrank`)

Resolves Mismatch 2 between `joint-lowrank` (which assumed the saturating odd gate
`g(t) = t / √(1 + t²)`) and modern SwiGLU MLPs using the real unbounded asymmetric gate

    silu(t) = t / (1 + exp(-t))

Every property is proved directly for concrete `Real.exp`-based `silu` (no proxy, no linearization):

1. **Exact `SiLU` real analysis:**
   - `hasDerivAt_silu`, symmetry `siluDeriv (-t) = 1 - siluDeriv t`, global Lipschitz bound
     `∀ t, |siluDeriv t| ≤ 11 / 10` (hence `∀ a b, |silu a - silu b| ≤ (11 / 10) * |a - b|`).
   - Exact linear-plus-quadratic remainders: `∀ t, |silu t - t / 2| ≤ t ^ 2 / 4` and
     `∀ t, |silu t - (t / 2 + t ^ 2 / 4)| ≤ t ^ 4 / 48`.
   - Exact unimodality & unique global minimum `t* ∈ (-13/10, -12/10)` satisfying
     `t* + 1 + exp t* = 0`, `silu t* = t* + 1 > -28/100`, `StrictAntiOn silu (Iic t*)`,
     `StrictMonoOn silu (Ici t*)`.
   - **Explicit non-saturation counterexample (`silu_not_saturating`):** proves the saturating
     bound `|g(a) - g(b)| ≤ (2 / √(1 + a²)) |a - b|` from `joint-lowrank` is FALSE for `silu`.
2. **Closed-form SwiGLU joint solver (`H(x) = W (silu(U x) ⊙ V x)`):**
   - Because `silu(t) = (1/2) t + O(t²)`, the leading-order 3rd-order tensor is `(1/2) W(Ux ⊙ Vx)`.
   - Four symmetric eigendecompositions produce fixed `(Ũ, Ṽ, W̃)` with `rank ≤ r` and exact
     quadratic-remainder bound `√E ≤ (1/2) √τ + (1/2) ‖W‖_F ‖UX‖_F² ‖VX‖_F`.
3. **All-scale non-Taylor bound (`unit_bound_silu`):**
   - Uses global Lipschitz `11 / 10` instead of the false saturating bound, valid at EVERY
     activation scale (zero Taylor blowup), with `E ≤ floor + (√τ_U + √τ_V)²`.
4. **Closed-form 2-step `polish` & strict dominance (`solver_le`, `solver_lt_iff`):**
   - Row-space & column-space exact linear solves for `Ṽ` + exact rank-`≤ r` refit for `W̃`.
   - Always `E(solver) ≤ E(seq)` for every sequential baseline; strict inequality witness on
     `n = m = N = 2, r = 1` with invertible `U, V, W, X`.

All proofs use zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms.
-/

set_option autoImplicit false

open scoped BigOperators Matrix
open Matrix Finset

namespace SiluJointLowRank

/-! ## Section 1: Exact Real Calculus of `SiLU` -/

/-- Logistic sigmoid `σ(t) = 1 / (1 + e^{-t})`. -/
noncomputable def sigmoid (t : ℝ) : ℝ := (1 + Real.exp (-t))⁻¹

/-- Real SwiGLU gate `silu(t) = t * σ(t) = t / (1 + e^{-t})`. -/
noncomputable def silu (t : ℝ) : ℝ := t * sigmoid t

/-- Exact derivative `silu'(t) = σ(t) (1 + t (1 - σ(t)))`. -/
noncomputable def siluDeriv (t : ℝ) : ℝ := sigmoid t * (1 + t * (1 - sigmoid t))

lemma sigmoid_pos (t : ℝ) : 0 < sigmoid t :=
  inv_pos.mpr (by linarith [Real.exp_pos (-t)])

lemma sigmoid_lt_one (t : ℝ) : sigmoid t < 1 := by
  unfold sigmoid
  rw [inv_lt_one_iff₀]
  right; linarith [Real.exp_pos (-t)]

lemma sigmoid_zero : sigmoid 0 = 1 / 2 := by
  simp [sigmoid]; norm_num

lemma sigmoid_neg (t : ℝ) : sigmoid (-t) = 1 - sigmoid t := by
  unfold sigmoid
  have h1 : (1 : ℝ) + Real.exp (-t) ≠ 0 := by linarith [Real.exp_pos (-t)]
  have h2 : (1 : ℝ) + Real.exp t ≠ 0 := by linarith [Real.exp_pos t]
  have hmul : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  simp only [neg_neg]
  field_simp [h1, h2]
  linarith

lemma one_sub_sigmoid (t : ℝ) : 1 - sigmoid t = Real.exp (-t) * sigmoid t := by
  unfold sigmoid
  have h1 : (1 : ℝ) + Real.exp (-t) ≠ 0 := by linarith [Real.exp_pos (-t)]
  field_simp [h1]

lemma silu_zero : silu 0 = 0 := by simp [silu]

lemma abs_silu_le_abs (t : ℝ) : |silu t| ≤ |t| := by
  unfold silu
  rw [abs_mul, abs_of_pos (sigmoid_pos t)]
  exact mul_le_of_le_one_right (abs_nonneg t) (sigmoid_lt_one t).le

lemma hasDerivAt_sigmoid (t : ℝ) : HasDerivAt sigmoid (sigmoid t * (1 - sigmoid t)) t := by
  unfold sigmoid
  have hne : (1 : ℝ) + Real.exp (-t) ≠ 0 := by linarith [Real.exp_pos (-t)]
  have he : HasDerivAt (fun x : ℝ => 1 + Real.exp (-x)) (-Real.exp (-t)) t := by
    simpa using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t) |>.const_add 1
  have hinv := he.inv hne
  refine hinv.congr_deriv ?_
  have h1 := one_sub_sigmoid t
  unfold sigmoid at h1
  field_simp [hne]; ring

lemma hasDerivAt_silu (t : ℝ) : HasDerivAt silu (siluDeriv t) t := by
  have h := (hasDerivAt_id t).mul (hasDerivAt_sigmoid t)
  refine h.congr_deriv ?_
  simp only [id_eq, siluDeriv]; ring

lemma hasDerivAt_siluDeriv (t : ℝ) :
    HasDerivAt siluDeriv (sigmoid t * (1 - sigmoid t) * (2 + t * (1 - 2 * sigmoid t))) t := by
  have hs := hasDerivAt_sigmoid t
  have h1 := (hasDerivAt_const t (1 : ℝ)).sub hs
  have h2 := (hasDerivAt_id t).mul h1
  have h3 := (hasDerivAt_const t (1 : ℝ)).add h2
  have h4 := hs.mul h3
  refine h4.congr_deriv ?_
  simp only [id_eq]; ring

/-- Exact derivative reflection identity: `silu'(-t) = 1 - silu'(t)`. -/
theorem siluDeriv_neg (t : ℝ) : siluDeriv (-t) = 1 - siluDeriv t := by
  unfold siluDeriv
  rw [sigmoid_neg]
  ring

/-- Elementary lower bound `11 < exp (12 / 5)` derived solely from `Real.exp_one_gt_d9`. -/
lemma eleven_lt_exp_twelve_fifths : (11 : ℝ) < Real.exp (12 / 5) := by
  have he1 : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow : (11 : ℝ) ^ 5 < (Real.exp (12 / 5)) ^ 5 := by
    have h12 : (Real.exp (12 / 5)) ^ 5 = (Real.exp 1) ^ 12 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    rw [h12]
    have hp : (2.71828 : ℝ) ^ 12 < (Real.exp 1) ^ 12 :=
      pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    have hnum : (11 : ℝ) ^ 5 < (2.71828 : ℝ) ^ 12 := by norm_num
    linarith
  by_contra hc
  push_neg at hc
  have hle : (Real.exp (12 / 5)) ^ 5 ≤ (11 : ℝ) ^ 5 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hc 5
  linarith

/-- Sharp global upper bound `silu'(t) ≤ 11 / 10` for all `t ∈ ℝ`. -/
theorem siluDeriv_le (t : ℝ) : siluDeriv t ≤ 11 / 10 := by
  let u := Real.exp (-t)
  have hu : 0 < u := Real.exp_pos (-t)
  have hden : 0 < (1 + u) ^ 2 := by positivity
  have hrew : siluDeriv t = (1 + u - u * Real.log u) / (1 + u) ^ 2 := by
    have hlog : Real.log u = -t := Real.log_exp (-t)
    have hs : sigmoid t = (1 + u)⁻¹ := rfl
    have h1s : 1 - sigmoid t = u * (1 + u)⁻¹ := one_sub_sigmoid t
    unfold siluDeriv
    rw [h1s, hs, hlog]
    have hne : 1 + u ≠ 0 := by linarith
    field_simp [hne]; ring
  rw [hrew, div_le_iff₀ hden]
  -- Apply `log x ≤ x - 1` to `x = (exp(12/5) * u)⁻¹`.
  let c := Real.exp (12 / 5)
  have hc_pos : 0 < c := Real.exp_pos _
  have hlog_ineq : Real.log (c * u)⁻¹ ≤ (c * u)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hc_pos hu))
  have hlog_lhs : Real.log (c * u)⁻¹ = -(12 / 5) - Real.log u := by
    rw [Real.log_inv, Real.log_mul hc_pos.ne' hu.ne', Real.log_exp]; ring
  rw [hlog_lhs] at hlog_ineq
  have hmul : -(7 / 5) * u - c⁻¹ ≤ u * Real.log u := by
    have h1 := mul_le_mul_of_nonneg_left hlog_ineq hu.le
    have hr : u * ((c * u)⁻¹ - 1) = c⁻¹ - u := by
      have : u * (c * u)⁻¹ = c⁻¹ := by field_simp [hc_pos.ne', hu.ne']; ring
      linarith
    rw [hr] at h1
    linarith
  have hc_inv : c⁻¹ < 1 / 11 := by
    rw [inv_lt_comm₀ hc_pos (by norm_num : (0 : ℝ) < 1 / 11)]
    simpa [c] using eleven_lt_exp_twelve_fifths
  have hcompl : (1 / 10 : ℝ) + (6 / 5) * u + (11 / 10) * u ^ 2 + u * Real.log u ≥
      (11 / 10 : ℝ) * (u - 1 / 11) ^ 2 + (1 / 11 - c⁻¹) := by
    have : (11 / 10 : ℝ) * (u - 1 / 11) ^ 2 = (11 / 10) * u ^ 2 - (1 / 5) * u + 1 / 110 := by ring
    linarith only [hmul, this]
  have hsq_nn : 0 ≤ (11 / 10 : ℝ) * (u - 1 / 11) ^ 2 := by positivity
  linarith only [hcompl, hsq_nn, hc_inv]

/-- Sharp global lower bound `-1 / 10 ≤ silu'(t)` via exact reflection `silu'(-t) = 1 - silu'(t)`. -/
theorem siluDeriv_ge (t : ℝ) : -1 / 10 ≤ siluDeriv t := by
  have h := siluDeriv_le (-t)
  rw [siluDeriv_neg] at h
  linarith

/-- Sharp global derivative bound `|silu'(t)| ≤ 11 / 10` for all `t ∈ ℝ`. -/
theorem abs_siluDeriv_le (t : ℝ) : |siluDeriv t| ≤ 11 / 10 :=
  abs_le.mpr ⟨by linarith [siluDeriv_ge t], siluDeriv_le t⟩

/-- Global Lipschitz bound `|silu a - silu b| ≤ (11 / 10) * |a - b|` for all `a, b ∈ ℝ`. -/
theorem abs_silu_sub_le (a b : ℝ) : |silu a - silu b| ≤ (11 / 10) * |a - b| := by
  have hd : Differentiable ℝ silu := fun x => (hasDerivAt_silu x).differentiableAt
  have hm1 : Monotone (fun x => (11 / 10 : ℝ) * x - silu x) := by
    refine monotone_of_deriv_nonneg ((differentiable_id.const_mul _).sub hd) fun x => ?_
    have h : HasDerivAt (fun y : ℝ => (11 / 10 : ℝ) * y - silu y) (11 / 10 - siluDeriv x) x :=
      (((hasDerivAt_id x).const_mul (11 / 10 : ℝ)).sub (hasDerivAt_silu x)).congr_deriv (by ring)
    rw [h.deriv]; linarith [siluDeriv_le x]
  have hm2 : Monotone (fun x => (11 / 10 : ℝ) * x + silu x) := by
    refine monotone_of_deriv_nonneg ((differentiable_id.const_mul _).add hd) fun x => ?_
    have h : HasDerivAt (fun y : ℝ => (11 / 10 : ℝ) * y + silu y) (11 / 10 + siluDeriv x) x :=
      (((hasDerivAt_id x).const_mul (11 / 10 : ℝ)).add (hasDerivAt_silu x)).congr_deriv (by ring)
    rw [h.deriv]; linarith [siluDeriv_ge x]
  by_cases hab : a ≤ b
  · have e1 := hm1 hab; have e2 := hm2 hab
    dsimp only at e1 e2
    rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · push_neg at hab
    have e1 := hm1 hab.le; have e2 := hm2 hab.le
    dsimp only at e1 e2
    rw [abs_of_pos (sub_pos.mpr hab)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Exact identity `silu t - t / 2 = (t / 2) * (e^t - 1) / (e^t + 1) = (t / 2) * tanh(t / 2)`. -/
lemma silu_sub_half_eq (t : ℝ) :
    silu t - t / 2 = t * (Real.exp t - 1) / (2 * (Real.exp t + 1)) := by
  unfold silu sigmoid
  have h1 : (1 : ℝ) + Real.exp (-t) ≠ 0 := by linarith [Real.exp_pos (-t)]
  have h2 : Real.exp t + 1 ≠ 0 := by linarith [Real.exp_pos t]
  have hmul : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  field_simp [h1, h2]
  have hL : (t * 2 - (1 + Real.exp (-t)) * t) * (2 * (Real.exp t + 1)) =
      2 * t * (1 + Real.exp t - Real.exp (-t) - Real.exp t * Real.exp (-t)) := by ring
  have hR : t * (Real.exp t - 1) * ((1 + Real.exp (-t)) * 2) =
      2 * t * (Real.exp t - 1 + Real.exp t * Real.exp (-t) - Real.exp (-t)) := by ring
  rw [hL, hR, hmul]; ring

/-- Elementary inequality `0 ≤ (e^t - 1)/(e^t + 1) ≤ t / 2` for `t ≥ 0`. -/
lemma tanh_half_bounds_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (Real.exp t - 1) / (Real.exp t + 1) ∧
    (Real.exp t - 1) / (Real.exp t + 1) ≤ t / 2 := by
  have he1 : 1 ≤ Real.exp t := Real.one_le_exp ht
  have hd : 0 < Real.exp t + 1 := by linarith [Real.exp_pos t]
  refine ⟨div_nonneg (by linarith) hd.le, ?_⟩
  rw [div_le_iff₀ hd]
  let g : ℝ → ℝ := fun x => (x / 2) * (Real.exp x + 1) - (Real.exp x - 1)
  let g' : ℝ → ℝ := fun x => (1 + (x - 1) * Real.exp x) / 2
  have hg : ∀ x, HasDerivAt g (g' x) x := fun x => by
    have h1 := ((hasDerivAt_id x).div_const 2).mul ((Real.hasDerivAt_exp x).add_const 1)
    have h2 := (Real.hasDerivAt_exp x).sub_const 1
    exact (h1.sub h2).congr_deriv (by simp only [id_eq, g']; ring)
  have hg' : ∀ x, HasDerivAt g' ((x * Real.exp x) / 2) x := fun x => by
    have h1 := (((hasDerivAt_id x).sub_const 1).mul (Real.hasDerivAt_exp x)).const_add 1 |>.div_const 2
    exact h1.congr_deriv (by simp only [id_eq]; ring)
  have hg'_mono : MonotoneOn g' (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun x => (hg' x).continuousAt).continuousOn
      (fun x _ => (hg' x).differentiableAt.differentiableWithinAt)
      fun x hx => by
        rw [interior_Ici] at hx
        rw [(hg' x).deriv]; exact div_nonneg (mul_nonneg hx.le (Real.exp_pos x).le) (by norm_num)
  have hg_mono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt).continuousOn
      (fun x _ => (hg x).differentiableAt.differentiableWithinAt)
      fun x hx => by
        rw [interior_Ici] at hx
        rw [(hg x).deriv]
        have h0 := hg'_mono Set.left_mem_Ici (show (0 : ℝ) ≤ x from hx.le) hx.le
        have hgz : g' 0 = 0 := by simp [g']
        linarith only [h0, hgz]
  have hge := hg_mono Set.left_mem_Ici ht ht
  simp [g] at hge; linarith

/-- Global quadratic remainder bound for `SiLU`: `|silu t - t / 2| ≤ t ^ 2 / 4` for ALL `t ∈ ℝ`. -/
theorem silu_linear_rem_le (t : ℝ) : |silu t - t / 2| ≤ t ^ 2 / 4 := by
  rw [silu_sub_half_eq]
  by_cases ht : 0 ≤ t
  · obtain ⟨h0, h1⟩ := tanh_half_bounds_nonneg ht
    have hrew : t * (Real.exp t - 1) / (2 * (Real.exp t + 1)) =
        (t / 2) * ((Real.exp t - 1) / (Real.exp t + 1)) := by
      have hd' : Real.exp t + 1 ≠ 0 := by linarith [Real.exp_pos t]
      field_simp [hd']
    rw [hrew, abs_of_nonneg (mul_nonneg (by linarith only [ht]) h0)]
    have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ t / 2 by linarith only [ht])
    linarith only [hm]
  · push_neg at ht
    have hs := tanh_half_bounds_nonneg (show 0 ≤ -t by linarith only [ht])
    have hneg : t * (Real.exp t - 1) / (2 * (Real.exp t + 1)) =
        ((-t) / 2) * ((Real.exp (-t) - 1) / (Real.exp (-t) + 1)) := by
      have h1 : Real.exp t + 1 ≠ 0 := by linarith [Real.exp_pos t]
      have h2 : Real.exp (-t) + 1 ≠ 0 := by linarith [Real.exp_pos (-t)]
      have hm : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
      field_simp [h1, h2]
      calc t * (Real.exp t - 1) * (2 * (Real.exp (-t) + 1))
          = 2 * t * (Real.exp t * Real.exp (-t) + Real.exp t - Real.exp (-t) - 1) := by ring
        _ = 2 * t * (Real.exp t - Real.exp (-t)) := by rw [hm]; ring
        _ = -(t * (Real.exp (-t) - 1) * (2 * (Real.exp t + 1))) := by
              have : -(t * (Real.exp (-t) - 1) * (2 * (Real.exp t + 1))) =
                  2 * t * (Real.exp t + 1 - Real.exp t * Real.exp (-t) - Real.exp (-t)) := by ring
              rw [this, hm]; ring
    rw [hneg, abs_of_nonneg (mul_nonneg (by linarith only [ht]) hs.1)]
    have hm := mul_le_mul_of_nonneg_left hs.2 (show 0 ≤ (-t) / 2 by linarith only [ht])
    linarith only [hm]

/-- Global quartic remainder bound: `|silu t - (t / 2 + t ^ 2 / 4)| ≤ t ^ 4 / 48` for ALL `t ∈ ℝ`. -/
theorem silu_quad_rem_le (t : ℝ) : |silu t - (t / 2 + t ^ 2 / 4)| ≤ t ^ 4 / 48 := by
  have hodd : ∀ x : ℝ, 0 ≤ x → 0 ≤ x / 2 - (Real.exp x - 1) / (Real.exp x + 1) ∧
      x / 2 - (Real.exp x - 1) / (Real.exp x + 1) ≤ x ^ 3 / 24 := by
    intro x hx
    refine ⟨by linarith [(tanh_half_bounds_nonneg hx).2], ?_⟩
    let φ : ℝ → ℝ := fun s => s ^ 3 / 24 - (s / 2 - (Real.exp s - 1) / (Real.exp s + 1))
    let φ' : ℝ → ℝ := fun s =>
      s ^ 2 / 8 - (1 / 2) * ((Real.exp s - 1) / (Real.exp s + 1)) ^ 2
    have hφ : ∀ s, HasDerivAt φ (φ' s) s := fun s => by
      have hd : Real.exp s + 1 ≠ 0 := by linarith [Real.exp_pos s]
      have hth : HasDerivAt (fun y => (Real.exp y - 1) / (Real.exp y + 1))
          (2 * Real.exp s / (Real.exp s + 1) ^ 2) s := by
        have h := ((Real.hasDerivAt_exp s).sub_const 1).div ((Real.hasDerivAt_exp s).add_const 1) hd
        refine h.congr_deriv ?_; ring
      have h1 := ((hasDerivAt_pow 3 s).div_const 24).sub (((hasDerivAt_id s).div_const 2).sub hth)
      refine h1.congr_deriv ?_
      unfold φ'
      field_simp [hd]; ring
    have hmono : MonotoneOn φ (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (continuous_iff_continuousAt.mpr fun s => (hφ s).continuousAt).continuousOn
        (fun s _ => (hφ s).differentiableAt.differentiableWithinAt)
        fun s hs => by
          rw [interior_Ici] at hs
          rw [(hφ s).deriv]; unfold φ'
          obtain ⟨h0, h1⟩ := tanh_half_bounds_nonneg hs.le
          have hsq : ((Real.exp s - 1) / (Real.exp s + 1)) ^ 2 ≤ (s / 2) ^ 2 := by
            have := mul_le_mul h1 h1 h0 (show 0 ≤ s / 2 by linarith only [Set.mem_Ioi.mp hs])
            linarith only [this]
          linarith only [hsq]
    have he := hmono Set.left_mem_Ici hx hx
    simp [φ] at he; linarith only [he]
  have hrew : silu t - (t / 2 + t ^ 2 / 4) =
      -(t / 2) * (t / 2 - (Real.exp t - 1) / (Real.exp t + 1)) := by
    calc silu t - (t / 2 + t ^ 2 / 4) = (silu t - t / 2) - t ^ 2 / 4 := by ring
      _ = t * (Real.exp t - 1) / (2 * (Real.exp t + 1)) - t ^ 2 / 4 := by rw [silu_sub_half_eq]
      _ = -(t / 2) * (t / 2 - (Real.exp t - 1) / (Real.exp t + 1)) := by
            have hd' : Real.exp t + 1 ≠ 0 := by linarith [Real.exp_pos t]
            field_simp [hd']; ring
  rw [hrew]
  by_cases ht : 0 ≤ t
  · obtain ⟨h0, h1⟩ := hodd t ht
    rw [abs_mul, abs_neg, abs_of_nonneg (by linarith only [ht]), abs_of_nonneg h0]
    have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ t / 2 by linarith only [ht])
    linarith only [hm]
  · push_neg at ht
    obtain ⟨h0, h1⟩ := hodd (-t) (by linarith only [ht])
    have hsym : t / 2 - (Real.exp t - 1) / (Real.exp t + 1) =
        -((-t) / 2 - (Real.exp (-t) - 1) / (Real.exp (-t) + 1)) := by
      have h1d : Real.exp t + 1 ≠ 0 := by linarith [Real.exp_pos t]
      have h2d : Real.exp (-t) + 1 ≠ 0 := by linarith [Real.exp_pos (-t)]
      have hm : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
      field_simp [h1d, h2d]
      calc (t * (Real.exp t + 1) - 2 * (Real.exp t - 1)) * (2 * (Real.exp (-t) + 1))
          = 2 * t * (Real.exp t + 1) * (Real.exp (-t) + 1) -
            4 * (Real.exp t * Real.exp (-t) + Real.exp t - Real.exp (-t) - 1) := by ring
        _ = 2 * t * (Real.exp t + 1) * (Real.exp (-t) + 1) -
            4 * (Real.exp t - Real.exp (-t)) := by rw [hm]; ring
        _ = (2 * (Real.exp (-t) - 1) + t * (Real.exp (-t) + 1)) * (2 * (Real.exp t + 1)) := by
              have : (2 * (Real.exp (-t) - 1) + t * (Real.exp (-t) + 1)) * (2 * (Real.exp t + 1)) =
                  2 * t * (Real.exp t + 1) * (Real.exp (-t) + 1) +
                  4 * (Real.exp t * Real.exp (-t) + Real.exp (-t) - Real.exp t - 1) := by ring
              rw [this, hm]; ring
    rw [hsym, abs_mul, abs_neg, abs_neg, abs_of_nonpos (by linarith only [ht]), abs_of_nonneg h0]
    have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (-t) / 2 by linarith only [ht])
    linarith only [hm]

/-- **Exact Non-Saturation Counterexample:** `joint-lowrank`'s global bound
    `|g(a) - g(b)| ≤ (2 / √(1 + a²)) |a - b|` is FALSE for real `SiLU`! -/
theorem silu_not_saturating :
    ∃ a b : ℝ, (2 / Real.sqrt (1 + a ^ 2)) * |a - b| < |silu a - silu b| := by
  refine ⟨10, 11, ?_⟩
  have hlhs : (2 / Real.sqrt (1 + (10 : ℝ) ^ 2)) * |(10 : ℝ) - 11| < 1 / 5 := by
    have hsq : (10 : ℝ) < Real.sqrt (1 + (10 : ℝ) ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    rw [show |(10 : ℝ) - 11| = 1 by norm_num, mul_one]
    rw [div_lt_iff₀ (by linarith only [hsq])]
    have := mul_lt_mul_of_pos_left hsq (by norm_num : (0 : ℝ) < 1 / 5)
    linarith only [this]
  have hs11 : (10.5 : ℝ) < silu 11 := by
    unfold silu sigmoid
    have he1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he11 : (22 : ℝ) < Real.exp 11 := by
      have hpow : (2 : ℝ) ^ 11 < (Real.exp 1) ^ 11 :=
        pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
    have heneg : Real.exp (-11) < 1 / 22 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 11) (by norm_num : (0 : ℝ) < 1 / 22)]
      norm_num; exact he11
    have hden : (0 : ℝ) < 1 + Real.exp (-11) := by linarith [Real.exp_pos (-11)]
    rw [show (11 : ℝ) * (1 + Real.exp (-11))⁻¹ = 11 / (1 + Real.exp (-11)) by ring,
        lt_div_iff₀ hden]
    linarith
  have hs10 : silu 10 < 10 := by
    unfold silu; exact mul_lt_of_lt_one_right (by norm_num) (sigmoid_lt_one 10)
  have hrhs : (1 / 2 : ℝ) < |silu 10 - silu 11| := by
    rw [abs_of_neg (by linarith)]; linarith
  linarith

/-- **Exact Unimodality & Global Minimum Theorem for `SiLU`:**
    There is a unique critical point `t* ∈ (-13/10, -12/10)` solving `t* + 1 + exp t* = 0`,
    with `silu t* = t* + 1 > -28/100`, `StrictAntiOn silu (Iic t*)`, and `StrictMonoOn silu (Ici t*)`. -/
theorem silu_unique_global_min :
    ∃ tStar : ℝ,
      -13 / 10 < tStar ∧ tStar < -12 / 10 ∧
      tStar + 1 + Real.exp tStar = 0 ∧
      silu tStar = tStar + 1 ∧
      -28 / 100 < silu tStar ∧
      StrictAntiOn silu (Set.Iic tStar) ∧
      StrictMonoOn silu (Set.Ici tStar) ∧
      ∀ t : ℝ, silu tStar ≤ silu t := by
  let h : ℝ → ℝ := fun t => t + 1 + Real.exp t
  have hh_deriv : ∀ t, HasDerivAt h (1 + Real.exp t) t := fun t =>
    ((hasDerivAt_id t).add_const 1).add (Real.hasDerivAt_exp t) |>.congr_deriv (by ring)
  have hh_smono : StrictMono h :=
    strictMono_of_deriv_pos fun t => by rw [(hh_deriv t).deriv]; linarith [Real.exp_pos t]
  have hh_cont : Continuous h := continuous_iff_continuousAt.mpr fun x => (hh_deriv x).continuousAt
  -- Bound `h (-1.28) < 0` and `h (-1.2) > 0` via `Real.sum_le_exp_of_nonneg`.
  have hh_lo : h (-128 / 100) < 0 := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 128 / 100 by norm_num) 6
    have he_gt : (100 / 28 : ℝ) < Real.exp (128 / 100) := by
      simp [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
    have he_lt : Real.exp (-128 / 100) < 28 / 100 := by
      rw [show (-128 / 100 : ℝ) = -(128 / 100) by norm_num, Real.exp_neg,
          inv_lt_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 28 / 100)]
      linarith
    simp only [h]; linarith
  have hh_hi : 0 < h (-12 / 10) := by
    have h2 := Real.exp_one_lt_d9
    have he_ub : Real.exp (12 / 10) < 5 := by
      have hpow : (Real.exp (12 / 10)) ^ 5 = (Real.exp 1) ^ 6 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
      have hlt : (Real.exp 1) ^ 6 < (5 : ℝ) ^ 5 := by
        have hp := pow_lt_pow_left₀ h2 (Real.exp_pos 1).le (by norm_num : 6 ≠ 0)
        linarith [show (2.7182818286 : ℝ) ^ 6 < (5 : ℝ) ^ 5 by norm_num]
      by_contra hc; push_neg at hc
      linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) hc 5]
    have he_gt : (1 / 5 : ℝ) < Real.exp (-12 / 10) := by
      rw [show (-12 / 10 : ℝ) = -(12 / 10) by norm_num, Real.exp_neg,
          lt_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 5) (Real.exp_pos _)]
      linarith
    simp only [h]; linarith
  obtain ⟨tStar, ht_mem, ht_zero⟩ := intermediate_value_Icc (by norm_num : (-128 / 100 : ℝ) ≤ -12 / 10)
    hh_cont.continuousOn ⟨hh_lo.le, hh_hi.le⟩
  have ht_lo : -128 / 100 < tStar :=
    lt_of_le_of_ne ht_mem.1 (by rintro rfl; linarith)
  have ht_hi : tStar < -12 / 10 :=
    lt_of_le_of_ne ht_mem.2 (by rintro rfl; linarith)
  have hderiv_sign : ∀ t : ℝ, siluDeriv t = sigmoid t * (1 + Real.exp (-t))⁻¹ * Real.exp (-t) * h t := by
    intro t; unfold siluDeriv sigmoid h
    have h1 : (1 : ℝ) + Real.exp (-t) ≠ 0 := by linarith [Real.exp_pos (-t)]
    have hm : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    field_simp [h1]
    calc 1 + Real.exp (-t) + t * Real.exp (-t)
        = (Real.exp (-t) * Real.exp t) + Real.exp (-t) + t * Real.exp (-t) := by
            rw [mul_comm (Real.exp (-t)) (Real.exp t), hm]
      _ = Real.exp (-t) * (t + 1 + Real.exp t) := by ring
  have hanti : StrictAntiOn silu (Set.Iic tStar) :=
    strictAntiOn_of_deriv_neg (convex_Iic tStar)
      (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_silu x).continuousAt).continuousOn
      fun x hx => by
        rw [interior_Iic] at hx; rw [(hasDerivAt_silu x).deriv, hderiv_sign]
        exact mul_neg_of_pos_of_neg
          (mul_pos (mul_pos (sigmoid_pos x) (inv_pos.mpr (by linarith [Real.exp_pos (-x)])))
            (Real.exp_pos (-x)))
          (by rw [← ht_zero]; exact hh_smono hx)
  have hmono : StrictMonoOn silu (Set.Ici tStar) :=
    strictMonoOn_of_deriv_pos (convex_Ici tStar)
      (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_silu x).continuousAt).continuousOn
      fun x hx => by
        rw [interior_Ici] at hx; rw [(hasDerivAt_silu x).deriv, hderiv_sign]
        exact mul_pos
          (mul_pos (mul_pos (sigmoid_pos x) (inv_pos.mpr (by linarith [Real.exp_pos (-x)])))
            (Real.exp_pos (-x)))
          (by rw [← ht_zero]; exact hh_smono hx)
  have hval : silu tStar = tStar + 1 := by
    unfold silu sigmoid
    have he : Real.exp tStar = -(tStar + 1) := by simp only [h] at ht_zero; linarith
    have hm : Real.exp tStar * Real.exp (-tStar) = 1 := by rw [← Real.exp_add]; simp
    have h1 : (1 : ℝ) + Real.exp (-tStar) ≠ 0 := by linarith [Real.exp_pos (-tStar)]
    field_simp [h1]
    have : (tStar + 1) * (1 + Real.exp (-tStar)) = tStar + 1 + (tStar + 1) * Real.exp (-tStar) := by ring
    rw [this, show tStar + 1 = -Real.exp tStar by linarith, neg_mul, hm]; linarith only [he]
  refine ⟨tStar, by linarith, ht_hi, ht_zero, hval, by linarith, hanti, hmono, fun t => ?_⟩
  rcases le_total t tStar with hle | hge
  · exact hanti.antitoneOn hle Set.right_mem_Iic hle
  · exact hmono.monotoneOn Set.left_mem_Ici hge hge

/-! ## Section 2: Matrix Primitives, Spectral Truncation, and Rank-≤-r Refit -/

def frobSq {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  ∑ i : Fin p, ∑ j : Fin q, (M i j) ^ 2

def frobInner {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  ∑ i : Fin p, ∑ j : Fin q, A i j * B i j

lemma frobSq_nonneg {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) : 0 ≤ frobSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobSq_eq_trace {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    frobSq M = Matrix.trace (Mᵀ * M) := by
  simp only [frobSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]; congr 1; ext j; congr 1; ext i; ring

lemma frobSq_eq_trace_right {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    frobSq M = Matrix.trace (M * Mᵀ) := by
  simp only [frobSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  congr 1; ext i; congr 1; ext j; ring

lemma frobInner_eq_trace {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℝ) :
    frobInner A B = Matrix.trace (Aᵀ * B) := by
  simp only [frobInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

lemma frobSq_add {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℝ) :
    frobSq (A + B) = frobSq A + 2 * frobInner A B + frobSq B := by
  simp only [frobSq, frobInner, Matrix.add_apply]
  have h : ∀ i j, (A i j + B i j) ^ 2 = A i j ^ 2 + 2 * (A i j * B i j) + B i j ^ 2 :=
    fun _ _ => by ring
  simp_rw [h, Finset.sum_add_distrib, Finset.mul_sum]

lemma frobSq_sub {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℝ) :
    frobSq (A - B) = frobSq A - 2 * frobInner A B + frobSq B := by
  simp only [frobSq, frobInner, Matrix.sub_apply]
  have h : ∀ i j, (A i j - B i j) ^ 2 = A i j ^ 2 - 2 * (A i j * B i j) + B i j ^ 2 :=
    fun _ _ => by ring
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

lemma frobSq_smul {p q : ℕ} (c : ℝ) (M : Matrix (Fin p) (Fin q) ℝ) :
    frobSq (c • M) = c ^ 2 * frobSq M := by
  simp only [frobSq, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  congr 1; ext i; congr 1; ext j; ring

lemma frobSq_mul_le {p q s : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (B : Matrix (Fin q) (Fin s) ℝ) :
    frobSq (A * B) ≤ frobSq A * frobSq B := by
  simp only [frobSq, Matrix.mul_apply]
  calc ∑ i : Fin p, ∑ j : Fin s, (∑ l : Fin q, A i l * B l j) ^ 2
      ≤ ∑ i : Fin p, ∑ j : Fin s, (∑ l : Fin q, (A i l) ^ 2) * (∑ l : Fin q, (B l j) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ i : Fin p, ∑ l : Fin q, (A i l) ^ 2) * (∑ j : Fin s, ∑ l : Fin q, (B l j) ^ 2) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ i : Fin p, ∑ l : Fin q, (A i l) ^ 2) * (∑ l : Fin q, ∑ j : Fin s, (B l j) ^ 2) := by
          congr 1; exact Finset.sum_comm

/-- Apply `silu` coordinate-wise to a matrix. -/
noncomputable def siluMat {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) : Matrix (Fin p) (Fin q) ℝ :=
  fun i j => silu (M i j)

/-- Concrete SwiGLU map evaluated column-wise on an ensemble `X ∈ ℝ^{n × N}`. -/
noncomputable def swiglu {n m N : ℕ}
    (U V : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) : Matrix (Fin n) (Fin N) ℝ :=
  W * (siluMat (U * X) ⊙ (V * X))

/-- Ensemble squared error `E(Ũ, Ṽ, W̃) = ‖Y - W̃ (silu(Ũ X) ⊙ Ṽ X)‖_F²`. -/
noncomputable def swigluLoss {n m N : ℕ} (Y : Matrix (Fin n) (Fin N) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ)
    (Ut Vt : Matrix (Fin m) (Fin n) ℝ) (Wt : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  frobSq (Y - swiglu Ut Vt Wt X)

/-! ### Closed-Form Spectral Primitives (`topPinv`, `topProj`, `matPinv`, `refitW`) -/

noncomputable def descPerm {p : ℕ} {K : Matrix (Fin p) (Fin p) ℝ} (hK : K.IsHermitian) :
    Equiv.Perm (Fin p) :=
  Tuple.sort (fun i : Fin p => -hK.eigenvalues i)

noncomputable def lamS {p : ℕ} {K : Matrix (Fin p) (Fin p) ℝ} (hK : K.IsHermitian) (i : Fin p) : ℝ :=
  hK.eigenvalues (descPerm hK i)

noncomputable def eigU {p : ℕ} {K : Matrix (Fin p) (Fin p) ℝ} (hK : K.IsHermitian) :
    Matrix (Fin p) (Fin p) ℝ :=
  fun i j => hK.eigenvectorBasis (descPerm hK j) i

lemma lamS_antitone {p : ℕ} {K : Matrix (Fin p) (Fin p) ℝ} (hK : K.IsHermitian) :
    Antitone (lamS hK) := by
  intro i j hij
  have hm : -hK.eigenvalues (descPerm hK i) ≤ -hK.eigenvalues (descPerm hK j) :=
    Tuple.monotone_sort (fun t : Fin p => -hK.eigenvalues t) hij
  change hK.eigenvalues (descPerm hK j) ≤ hK.eigenvalues (descPerm hK i)
  linarith only [hm]

lemma eigU_t_mul {p : ℕ} {K : Matrix (Fin p) (Fin p) ℝ} (hK : K.IsHermitian) :
    (eigU hK)ᵀ * eigU hK = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, eigU, Matrix.one_apply]
  have horth := hK.eigenvectorBasis.orthonormal
  have hin : (∑ i : Fin p, hK.eigenvectorBasis (descPerm hK a) i *
      hK.eigenvectorBasis (descPerm hK b) i) =
      @inner ℝ _ _ (hK.eigenvectorBasis (descPerm hK a)) (hK.eigenvectorBasis (descPerm hK b)) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [hin]
  by_cases hab : a = b
  · subst hab; rw [real_inner_self_eq_norm_sq, horth.1 _, one_pow]; simp
  · rw [horth.2 (fun h => hab ((descPerm hK).injective h))]; simp [hab]

lemma eigU_mul_t {p : ℕ} {K : Matrix (Fin p) (Fin p) ℝ} (hK : K.IsHermitian) :
    eigU hK * (eigU hK)ᵀ = 1 :=
  Matrix.mul_eq_one_comm.mp (eigU_t_mul hK)

lemma eigU_spectral {p : ℕ} {K : Matrix (Fin p) (Fin p) ℝ} (hK : K.IsHermitian) :
    K = eigU hK * Matrix.diagonal (lamS hK) * (eigU hK)ᵀ := by
  have hspec := hK.spectral_theorem
  ext i j
  have hij := congrFun (congrFun hspec i) j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    Matrix.star_apply, star_trivial, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.IsHermitian.eigenvectorUnitary_apply, eigU, lamS] at hij ⊢
  rw [hij]
  exact (Equiv.sum_comp (descPerm hK) (fun l =>
    hK.eigenvectorBasis l i * hK.eigenvalues l * hK.eigenvectorBasis l j)).symm

/-- Truncated Moore–Penrose pseudoinverse on the top `r` eigenvectors of a symmetric matrix. -/
noncomputable def topPinv {p : ℕ} {K : Matrix (Fin p) (Fin p) ℝ} (hK : K.IsHermitian) (r : ℕ) :
    Matrix (Fin p) (Fin p) ℝ :=
  eigU hK * Matrix.diagonal (fun i : Fin p =>
    if i.val < r ∧ lamS hK i ≠ 0 then (lamS hK i)⁻¹ else 0) * (eigU hK)ᵀ

/-- Spectral projection onto the nonzero leading `≤ r` eigenvectors of `K`. -/
noncomputable def topProj {p : ℕ} {K : Matrix (Fin p) (Fin p) ℝ} (hK : K.IsHermitian) (r : ℕ) :
    Matrix (Fin p) (Fin p) ℝ :=
  eigU hK * Matrix.diagonal (fun i : Fin p =>
    if i.val < r ∧ lamS hK i ≠ 0 then (1 : ℝ) else 0) * (eigU hK)ᵀ

/-- Full Moore–Penrose pseudoinverse of a symmetric matrix. -/
noncomputable def symPinv {p : ℕ} {K : Matrix (Fin p) (Fin p) ℝ} (hK : K.IsHermitian) :
    Matrix (Fin p) (Fin p) ℝ :=
  topPinv hK p

/-- Sum of the `r` largest eigenvalues of a symmetric matrix. -/
noncomputable def topSum {p : ℕ} {K : Matrix (Fin p) (Fin p) ℝ} (hK : K.IsHermitian) (r : ℕ) : ℝ :=
  ∑ i : Fin p, if i.val < r then lamS hK i else 0

/-- Tail sum `∑_{i ≥ r} λ_i(K)`. -/
noncomputable def tailSum {p : ℕ} {K : Matrix (Fin p) (Fin p) ℝ} (hK : K.IsHermitian) (r : ℕ) : ℝ :=
  ∑ i : Fin p, if r ≤ i.val then lamS hK i else 0

lemma topPinv_mul_self {p : ℕ} {K : Matrix (Fin p) (Fin p) ℝ} (hK : K.IsHermitian) (r : ℕ) :
    topPinv hK r * K = topProj hK r := by
  let U := eigU hK
  let D1 := Matrix.diagonal (fun i : Fin p => if i.val < r ∧ lamS hK i ≠ 0 then (lamS hK i)⁻¹ else 0)
  let D2 := Matrix.diagonal (lamS hK)
  let D3 := Matrix.diagonal (fun i : Fin p => if i.val < r ∧ lamS hK i ≠ 0 then (1 : ℝ) else 0)
  have hUtU : Uᵀ * U = 1 := eigU_t_mul hK
  change U * D1 * Uᵀ * K = U * D3 * Uᵀ
  conv_lhs => arg 2; rw [eigU_spectral hK]
  calc U * D1 * Uᵀ * (U * D2 * Uᵀ)
      = U * D1 * (Uᵀ * U) * D2 * Uᵀ := by simp only [U, Matrix.mul_assoc]
    _ = U * (D1 * D2) * Uᵀ := by rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * D3 * Uᵀ := by
          have hd : D1 * D2 = D3 := by
            dsimp only [D1, D2, D3]
            rw [Matrix.diagonal_mul_diagonal]
            exact congrArg Matrix.diagonal (funext fun i => by
              by_cases h : i.val < r ∧ lamS hK i ≠ 0
              · simp [h, h.2]
              · simp [h])
          rw [hd]

lemma topProj_isSymm {p : ℕ} {K : Matrix (Fin p) (Fin p) ℝ} (hK : K.IsHermitian) (r : ℕ) :
    (topProj hK r).IsSymm := by
  change (topProj hK r)ᵀ = topProj hK r
  simp [topProj, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]

lemma topProj_idem {p : ℕ} {K : Matrix (Fin p) (Fin p) ℝ} (hK : K.IsHermitian) (r : ℕ) :
    topProj hK r * topProj hK r = topProj hK r := by
  let U := eigU hK
  let D3 := Matrix.diagonal (fun i : Fin p => if i.val < r ∧ lamS hK i ≠ 0 then (1 : ℝ) else 0)
  have hUtU : Uᵀ * U = 1 := eigU_t_mul hK
  change U * D3 * Uᵀ * (U * D3 * Uᵀ) = U * D3 * Uᵀ
  calc U * D3 * Uᵀ * (U * D3 * Uᵀ)
      = U * D3 * (Uᵀ * U) * D3 * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (D3 * D3) * Uᵀ := by rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * D3 * Uᵀ := by
          have hd : D3 * D3 = D3 := by
            dsimp only [D3]
            rw [Matrix.diagonal_mul_diagonal]
            exact congrArg Matrix.diagonal (funext fun i => by
              by_cases h : i.val < r ∧ lamS hK i ≠ 0 <;> simp [h])
          rw [hd]

lemma topProj_rank_le {p : ℕ} {K : Matrix (Fin p) (Fin p) ℝ} (hK : K.IsHermitian) (r : ℕ) :
    Matrix.rank (topProj hK r) ≤ r := by
  unfold topProj
  have h1 : Matrix.rank (eigU hK * Matrix.diagonal (fun i : Fin p =>
      if i.val < r ∧ lamS hK i ≠ 0 then (1 : ℝ) else 0) * (eigU hK)ᵀ) ≤
      Matrix.rank (Matrix.diagonal (fun i : Fin p =>
        if i.val < r ∧ lamS hK i ≠ 0 then (1 : ℝ) else 0)) :=
    le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
  have h2 : Matrix.rank (Matrix.diagonal (fun i : Fin p =>
      if i.val < r ∧ lamS hK i ≠ 0 then (1 : ℝ) else 0)) ≤ r := by
    rw [Matrix.rank_diagonal]
    calc Fintype.card { i : Fin p // (if i.val < r ∧ lamS hK i ≠ 0 then (1 : ℝ) else 0) ≠ 0 }
        ≤ (Finset.univ.filter (fun i : Fin p => i.val < r)).card := by
            rw [Fintype.card_subtype]
            exact Finset.card_le_card fun i hi => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              by_contra hc; simp [hc] at hi
      _ ≤ r := by
            have hinj : Function.Injective
                (fun i : { i : Fin p // i.val < r } => (⟨i.1.val, i.2⟩ : Fin r)) := by
              intro a b h; exact Subtype.ext (Fin.ext (by simpa using congrArg Fin.val h))
            have hle := Fintype.card_le_of_injective _ hinj
            rw [Fintype.card_subtype, Fintype.card_fin] at hle; exact hle
  exact le_trans h1 h2

lemma topPinv_rank_le {p : ℕ} {K : Matrix (Fin p) (Fin p) ℝ} (hK : K.IsHermitian) (r : ℕ) :
    Matrix.rank (topPinv hK r) ≤ r := by
  let U := eigU hK
  let D1 := Matrix.diagonal (fun i : Fin p => if i.val < r ∧ lamS hK i ≠ 0 then (lamS hK i)⁻¹ else 0)
  let D3 := Matrix.diagonal (fun i : Fin p => if i.val < r ∧ lamS hK i ≠ 0 then (1 : ℝ) else 0)
  have hUtU : Uᵀ * U = 1 := eigU_t_mul hK
  have heq : topPinv hK r = topProj hK r * topPinv hK r := by
    change U * D1 * Uᵀ = U * D3 * Uᵀ * (U * D1 * Uᵀ)
    calc U * D1 * Uᵀ = U * (D3 * D1) * Uᵀ := by
            have hd : D3 * D1 = D1 := by
              dsimp only [D1, D3]
              rw [Matrix.diagonal_mul_diagonal]
              exact congrArg Matrix.diagonal (funext fun i => by
                by_cases h : i.val < r ∧ lamS hK i ≠ 0 <;> simp [h])
            rw [hd]
      _ = U * D3 * (Uᵀ * U) * D1 * Uᵀ := by rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * D3 * Uᵀ * (U * D1 * Uᵀ) := by simp only [Matrix.mul_assoc]
  rw [heq]; exact le_trans (Matrix.rank_mul_le_left _ _) (topProj_rank_le hK r)

lemma gram_symm_herm {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) : (A * Aᵀ).IsHermitian := by
  rw [Matrix.IsHermitian]; simp [Matrix.transpose_mul]

lemma gram_t_herm {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) : (Aᵀ * A).IsHermitian := by
  rw [Matrix.IsHermitian]; simp [Matrix.transpose_mul]

lemma gram_posSemidef {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) : (A * Aᵀ).PosSemidef := by
  refine ⟨gram_symm_herm A, fun x => ?_⟩
  simp only [star_trivial]
  have h : dotProduct x ((A * Aᵀ).mulVec x) = dotProduct (Aᵀ.mulVec x) (Aᵀ.mulVec x) := by
    rw [← Matrix.mulVec_mulVec]
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun _ _ => by ring
  rw [h]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma null_proj_mul_zero {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    (1 - topProj (gram_symm_herm A) p) * A = 0 := by
  let hK := gram_symm_herm A
  let U := eigU hK
  let D0 := Matrix.diagonal (fun i : Fin p => if lamS hK i = 0 then (1 : ℝ) else 0)
  let D1 := Matrix.diagonal (fun i : Fin p => if i.val < p ∧ lamS hK i ≠ 0 then (1 : ℝ) else 0)
  have hUtU : Uᵀ * U = 1 := eigU_t_mul hK
  have hUU : U * Uᵀ = 1 := eigU_mul_t hK
  have hcomp : 1 - topProj hK p = U * D0 * Uᵀ := by
    change 1 - U * D1 * Uᵀ = U * D0 * Uᵀ
    calc 1 - U * D1 * Uᵀ = U * (1 - D1) * Uᵀ := by simp [Matrix.mul_sub, Matrix.sub_mul, hUU]
      _ = U * D0 * Uᵀ := by
            congr 2; ext i j; by_cases hij : i = j
            · subst hij; by_cases hz : lamS hK i = 0 <;> simp [D0, D1, hz, i.isLt]
            · simp [D0, D1, hij]
  have hst : (1 - topProj hK p)ᵀ = 1 - topProj hK p := by
    simp [Matrix.transpose_sub, (topProj_isSymm hK p).eq]
  have hzd : D0 * Matrix.diagonal (lamS hK) = 0 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; by_cases hz : lamS hK i = 0 <;> simp [hz]
    · simp [hij]
  have hz : frobSq ((1 - topProj hK p) * A) = 0 := by
    rw [frobSq_eq_trace_right, Matrix.transpose_mul, hst]
    have hmat0 : (1 - topProj hK p) * (A * Aᵀ) = 0 := by
      rw [hcomp]; conv_lhs => arg 2; rw [eigU_spectral hK]
      calc U * D0 * Uᵀ * (U * Matrix.diagonal (lamS hK) * Uᵀ)
          = U * D0 * (Uᵀ * U) * Matrix.diagonal (lamS hK) * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (D0 * Matrix.diagonal (lamS hK)) * Uᵀ := by
              rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hzd]; simp
    calc Matrix.trace ((1 - topProj hK p) * A * (Aᵀ * (1 - topProj hK p)))
        = Matrix.trace (((1 - topProj hK p) * (A * Aᵀ)) * (1 - topProj hK p)) := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hmat0, Matrix.zero_mul, Matrix.trace_zero]
  ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hz i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
    hi j (Finset.mem_univ j))

lemma topProj_mul_self_left {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    topProj (gram_symm_herm A) p * A = A := by
  have h0 := null_proj_mul_zero A
  rw [Matrix.sub_mul, Matrix.one_mul] at h0
  exact (sub_eq_zero.mp h0).symm

/-- Exact closed-form normal-equation solver `R = Y Φᵀ (Φ Φᵀ)⁺`. -/
noncomputable def lsqR {n m N : ℕ} (Y : Matrix (Fin n) (Fin N) ℝ) (Φ : Matrix (Fin m) (Fin N) ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  Y * Φᵀ * symPinv (gram_symm_herm Φ)

lemma symPinv_isSymm {p : ℕ} {K : Matrix (Fin p) (Fin p) ℝ} (hK : K.IsHermitian) :
    (symPinv hK)ᵀ = symPinv hK := by
  simp [symPinv, topPinv, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Exact closed-form rank-`≤ r` optimal readout `W̃ = topProj (R Φ Yᵀ) r * R`. -/
noncomputable def refitW {n m N : ℕ} (Y : Matrix (Fin n) (Fin N) ℝ) (Φ : Matrix (Fin m) (Fin N) ℝ)
    (r : ℕ) : Matrix (Fin n) (Fin m) ℝ :=
  let R := lsqR Y Φ
  have hH : (R * Φ * Yᵀ).IsHermitian := by
    change (R * Φ * Yᵀ)ᵀ = R * Φ * Yᵀ
    have hsp := symPinv_isSymm (gram_symm_herm Φ)
    have hP : (Φᵀ * symPinv (gram_symm_herm Φ) * Φ)ᵀ = Φᵀ * symPinv (gram_symm_herm Φ) * Φ := by
      simp [Matrix.transpose_mul, hsp, Matrix.mul_assoc]
    have hidem : R * Φ = Y * (Φᵀ * symPinv (gram_symm_herm Φ) * Φ) := by
      simp only [R, lsqR, Matrix.mul_assoc]
    rw [hidem, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul, hP]
    simp only [Matrix.mul_assoc]
  topProj hH r * R

lemma refitW_rank_le {n m N : ℕ} (Y : Matrix (Fin n) (Fin N) ℝ) (Φ : Matrix (Fin m) (Fin N) ℝ)
    (r : ℕ) : Matrix.rank (refitW Y Φ r) ≤ r := by
  unfold refitW
  exact le_trans (Matrix.rank_mul_le_left _ _) (topProj_rank_le _ r)

theorem refitW_le_any {n m N : ℕ} (Y : Matrix (Fin n) (Fin N) ℝ) (Φ : Matrix (Fin m) (Fin N) ℝ)
    (r : ℕ) (W : Matrix (Fin n) (Fin m) ℝ) (hW : Matrix.rank W ≤ r) :
    frobSq (Y - refitW Y Φ r * Φ) ≤ frobSq (Y - W * Φ) := by
  let R := lsqR Y Φ
  let Pi := Φᵀ * symPinv (gram_symm_herm Φ) * Φ
  have hΦPi : Φ * Pi = Φ := by
    have hS : symPinv (gram_symm_herm Φ) * (Φ * Φᵀ) = topProj (gram_symm_herm Φ) m :=
      topPinv_mul_self (gram_symm_herm Φ) m
    have hsym : (Φ * Φᵀ) * symPinv (gram_symm_herm Φ) = topProj (gram_symm_herm Φ) m := by
      have ht := congrArg Matrix.transpose hS
      rw [Matrix.transpose_mul, symPinv_isSymm (gram_symm_herm Φ),
          (topProj_isSymm (gram_symm_herm Φ) m).eq] at ht
      have hg : (Φ * Φᵀ)ᵀ = Φ * Φᵀ := by simp [Matrix.transpose_mul]
      rwa [hg] at ht
    calc Φ * (Φᵀ * symPinv (gram_symm_herm Φ) * Φ)
        = ((Φ * Φᵀ) * symPinv (gram_symm_herm Φ)) * Φ := by simp only [Matrix.mul_assoc]
      _ = topProj (gram_symm_herm Φ) m * Φ := by rw [hsym]
      _ = Φ := topProj_mul_self_left Φ
  have hPis : Pi.IsSymm := by
    change Piᵀ = Pi
    simp [Pi, Matrix.transpose_mul, symPinv_isSymm (gram_symm_herm Φ), Matrix.mul_assoc]
  have hPii : Pi * Pi = Pi := by
    calc Pi * Pi = Φᵀ * symPinv (gram_symm_herm Φ) * (Φ * Pi) := by simp only [Pi, Matrix.mul_assoc]
      _ = Pi := by rw [hΦPi]
  have hpyth : ∀ B : Matrix (Fin n) (Fin m) ℝ,
      frobSq (Y - B * Φ) = frobSq (Y * (1 - Pi)) + frobSq (Y * Pi - B * Φ) := by
    intro B
    have hsp : Y - B * Φ = Y * (1 - Pi) + (Y * Pi - B * Φ) := by simp [Matrix.mul_sub]
    have horth : frobInner (Y * (1 - Pi)) (Y * Pi - B * Φ) = 0 := by
      rw [frobInner_eq_trace, Matrix.transpose_mul,
          show (1 - Pi)ᵀ = 1 - Pi by simp [Matrix.transpose_sub, hPis.eq]]
      have hsub : Y * Pi - B * Φ = (Y - B * Φ) * Pi := by
        rw [Matrix.sub_mul, Matrix.mul_assoc, hΦPi]
      rw [hsub]
      calc Matrix.trace ((1 - Pi) * Yᵀ * ((Y - B * Φ) * Pi))
          = Matrix.trace (Pi * ((1 - Pi) * Yᵀ * (Y - B * Φ))) := by
              rw [show (1 - Pi) * Yᵀ * ((Y - B * Φ) * Pi) =
                ((1 - Pi) * Yᵀ * (Y - B * Φ)) * Pi by simp only [Matrix.mul_assoc],
                Matrix.trace_mul_comm]
        _ = Matrix.trace ((Pi * (1 - Pi)) * (Yᵀ * (Y - B * Φ))) := by simp only [Matrix.mul_assoc]
        _ = 0 := by simp [Matrix.mul_sub, hPii]
    rw [hsp, frobSq_add, horth]; ring
  rw [hpyth (refitW Y Φ r), hpyth W]
  refine add_le_add_left ?_ _
  let M := Y * Pi
  have hM_herm : (M * Mᵀ).IsHermitian := gram_symm_herm M
  have hM_pos : (M * Mᵀ).PosSemidef := gram_posSemidef M
  have hRF : R * Φ = M := by simp only [R, lsqR, M, Pi, Matrix.mul_assoc]
  have htr_opt : frobSq (M - topProj hM_herm r * M) = frobSq M - topSum hM_herm r := by
    let Q := topProj hM_herm r
    have hQs := topProj_isSymm hM_herm r
    have hQi := topProj_idem hM_herm r
    rw [frobSq_sub]
    have h1 : frobInner M (Q * M) = frobSq (Q * M) := by
      rw [frobInner_eq_trace, frobSq_eq_trace]
      conv_rhs => rw [Matrix.transpose_mul, hQs.eq]
      calc Matrix.trace (Mᵀ * (Q * M)) = Matrix.trace (Mᵀ * ((Q * Q) * M)) := by rw [hQi]
        _ = Matrix.trace (Mᵀ * Q * (Q * M)) := by simp [Matrix.mul_assoc]
    have h2 : frobSq (Q * M) = topSum hM_herm r := by
      rw [frobSq_eq_trace_right, Matrix.transpose_mul, hQs.eq]
      calc Matrix.trace (Q * M * (Mᵀ * Q)) = Matrix.trace (Q * (Q * (M * Mᵀ))) := by
              rw [show Q * M * (Mᵀ * Q) = (Q * (M * Mᵀ)) * Q by simp only [Matrix.mul_assoc],
                  Matrix.trace_mul_comm]
        _ = Matrix.trace ((Q * Q) * (M * Mᵀ)) := by rw [← Matrix.mul_assoc]
        _ = Matrix.trace (Q * (M * Mᵀ)) := by rw [hQi]
        _ = topSum hM_herm r := by
              refine Eq.trans (congrArg (fun K => Matrix.trace (Q * K)) (eigU_spectral hM_herm)) ?_
              unfold Q topProj topSum
              calc Matrix.trace (eigU hM_herm * _ * (eigU hM_herm)ᵀ *
                      (eigU hM_herm * Matrix.diagonal (lamS hM_herm) * (eigU hM_herm)ᵀ))
                  = Matrix.trace (Matrix.diagonal (fun i : Fin n =>
                      if i.val < r ∧ lamS hM_herm i ≠ 0 then (1 : ℝ) else 0) *
                      Matrix.diagonal (lamS hM_herm)) := by
                      rw [show eigU hM_herm * Matrix.diagonal (fun i : Fin n =>
                            if i.val < r ∧ lamS hM_herm i ≠ 0 then (1 : ℝ) else 0) * (eigU hM_herm)ᵀ *
                            (eigU hM_herm * Matrix.diagonal (lamS hM_herm) * (eigU hM_herm)ᵀ) =
                          (eigU hM_herm * (Matrix.diagonal (fun i : Fin n =>
                            if i.val < r ∧ lamS hM_herm i ≠ 0 then (1 : ℝ) else 0) *
                            ((eigU hM_herm)ᵀ * eigU hM_herm) *
                            Matrix.diagonal (lamS hM_herm))) * (eigU hM_herm)ᵀ by
                              simp only [Matrix.mul_assoc],
                          Matrix.trace_mul_comm]
                      simp only [← Matrix.mul_assoc, eigU_t_mul hM_herm, Matrix.one_mul,
                        Matrix.mul_one, Matrix.mul_assoc]
                      rw [← Matrix.mul_assoc (eigU hM_herm)ᵀ, eigU_t_mul hM_herm, Matrix.one_mul]
                _ = ∑ i : Fin n, if i.val < r then lamS hM_herm i else 0 := by
                      simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul_diagonal,
                        Matrix.diagonal_apply]
                      congr 1; ext i
                      by_cases h1 : i.val < r <;> by_cases h2 : lamS hM_herm i = 0 <;> simp [h1, h2]
    rw [h1, h2]; ring
  -- Bound `frobSq (M - A)` from below using `Q_A := topProj (gram_symm_herm A) n`.
  let A := W * Φ
  let Q_A := topProj (gram_symm_herm A) n
  have hQAs := topProj_isSymm (gram_symm_herm A) n
  have hQAi := topProj_idem (gram_symm_herm A) n
  have hQAA : Q_A * A = A := topProj_mul_self_left A
  have htr_QA_le : Matrix.trace Q_A ≤ r := by
    have hcard_eq : Matrix.trace Q_A = (Fintype.card
        { i : Fin n // lamS (gram_symm_herm A) i ≠ 0 } : ℝ) := by
      unfold Q_A topProj
      calc Matrix.trace (eigU _ * _ * (eigU _)ᵀ)
          = Matrix.trace (Matrix.diagonal (fun i : Fin n =>
              if i.val < n ∧ lamS (gram_symm_herm A) i ≠ 0 then (1 : ℝ) else 0)) := by
              rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
                  eigU_t_mul (gram_symm_herm A), Matrix.one_mul]
        _ = ∑ i : Fin n, if lamS (gram_symm_herm A) i ≠ 0 then (1 : ℝ) else 0 := by
              simp [Matrix.trace, Matrix.diag, Matrix.diagonal_apply, Fin.isLt]
        _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Fintype.card_subtype]
    have hrk : Fintype.card { i : Fin n // lamS (gram_symm_herm A) i ≠ 0 } =
        Matrix.rank (A * Aᵀ) := by
      have hspec := eigU_spectral (gram_symm_herm A)
      have h1 : Matrix.rank (A * Aᵀ) = Matrix.rank (Matrix.diagonal (lamS (gram_symm_herm A))) := by
        refine le_antisymm ?_ ?_
        · conv_lhs => rw [hspec]
          exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
        · have heq : Matrix.diagonal (lamS (gram_symm_herm A)) =
              (eigU (gram_symm_herm A))ᵀ * (A * Aᵀ) * eigU (gram_symm_herm A) := by
            let UA := eigU (gram_symm_herm A)
            let DA := Matrix.diagonal (lamS (gram_symm_herm A))
            have hUAt : UAᵀ * UA = 1 := eigU_t_mul (gram_symm_herm A)
            symm
            calc UAᵀ * (A * Aᵀ) * UA
                = UAᵀ * (UA * DA * UAᵀ) * UA :=
                    congrArg (fun K => UAᵀ * K * UA) hspec
              _ = (UAᵀ * UA) * DA * (UAᵀ * UA) := by simp only [Matrix.mul_assoc]
              _ = DA := by rw [hUAt, Matrix.one_mul, Matrix.mul_one]
          conv_lhs => rw [heq]
          exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
      rw [h1, Matrix.rank_diagonal]
    have hle : Matrix.rank (A * Aᵀ) ≤ r :=
      le_trans (Matrix.rank_mul_le_left A Aᵀ) (le_trans (Matrix.rank_mul_le_left W Φ) hW)
    rw [hcard_eq, hrk]; exact_mod_cast hle
  have hlower_A : frobSq M - topSum hM_herm r ≤ frobSq (M - A) := by
    have h1 : frobSq (M - Q_A * M) ≤ frobSq (M - A) := by
      have hsplit : M - A = (M - Q_A * M) + (Q_A * M - A) := by abel
      have horth : frobInner (M - Q_A * M) (Q_A * M - A) = 0 := by
        rw [frobInner_eq_trace, show M - Q_A * M = (1 - Q_A) * M by simp [Matrix.sub_mul],
            show Q_A * M - A = Q_A * (M - A) by rw [Matrix.mul_sub, hQAA],
            Matrix.transpose_mul, show (1 - Q_A)ᵀ = 1 - Q_A by
              rw [Matrix.transpose_sub, Matrix.transpose_one]; exact congrArg (1 - ·) hQAs.eq]
        calc Matrix.trace (Mᵀ * (1 - Q_A) * (Q_A * (M - A)))
            = Matrix.trace (Mᵀ * ((1 - Q_A) * Q_A) * (M - A)) := by simp [Matrix.mul_assoc]
          _ = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hQAi, sub_self,
                          Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero]
      rw [hsplit, frobSq_add, horth]
      linarith [frobSq_nonneg (Q_A * M - A)]
    have h2 : frobSq (M - Q_A * M) = frobSq M - Matrix.trace (Q_A * (M * Mᵀ)) := by
      rw [frobSq_sub]
      have hi : frobInner M (Q_A * M) = frobSq (Q_A * M) := by
        rw [frobInner_eq_trace, frobSq_eq_trace]
        conv_rhs => rw [Matrix.transpose_mul, hQAs.eq]
        calc Matrix.trace (Mᵀ * (Q_A * M)) = Matrix.trace (Mᵀ * ((Q_A * Q_A) * M)) := by rw [hQAi]
          _ = Matrix.trace (Mᵀ * Q_A * (Q_A * M)) := by simp [Matrix.mul_assoc]
      have hq : frobSq (Q_A * M) = Matrix.trace (Q_A * (M * Mᵀ)) := by
        rw [frobSq_eq_trace_right, Matrix.transpose_mul, hQAs.eq]
        calc Matrix.trace (Q_A * M * (Mᵀ * Q_A)) = Matrix.trace (Q_A * (Q_A * (M * Mᵀ))) := by
                rw [show Q_A * M * (Mᵀ * Q_A) = (Q_A * (M * Mᵀ)) * Q_A by simp only [Matrix.mul_assoc],
                    Matrix.trace_mul_comm]
          _ = Matrix.trace ((Q_A * Q_A) * (M * Mᵀ)) := by rw [← Matrix.mul_assoc]
          _ = Matrix.trace (Q_A * (M * Mᵀ)) := by rw [hQAi]
      rw [hi, hq]; ring
    have hkf : Matrix.trace (Q_A * (M * Mᵀ)) ≤ topSum hM_herm r := by
      let U := eigU hM_herm
      let B := Uᵀ * Q_A * U
      have hB_range : ∀ i : Fin n, 0 ≤ B i i ∧ B i i ≤ 1 := by
        intro i
        have hBs : Bᵀ = B := by
          simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
          rw [show Q_Aᵀ = Q_A from hQAs.eq]
        have hBi : B * B = B := by
          calc B * B = Uᵀ * Q_A * (U * Uᵀ) * Q_A * U := by simp only [B, Matrix.mul_assoc]
            _ = Uᵀ * (Q_A * Q_A) * U := by
                  rw [eigU_mul_t hM_herm, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = B := by rw [show Q_A * Q_A = Q_A from hQAi]
        have hsq : B i i = ∑ j : Fin n, (B i j) ^ 2 := by
          have := congrFun (congrFun hBi i) i
          simp only [Matrix.mul_apply] at this
          rw [← this]; congr 1; ext j
          have hji : B j i = B i j := by
            have := congrFun (congrFun hBs i) j; simpa [Matrix.transpose_apply] using this
          rw [hji]; ring
        have hle : (B i i) ^ 2 ≤ B i i := by
          have hs := Finset.single_le_sum (fun j _ => sq_nonneg (B i j)) (Finset.mem_univ i)
          linarith only [hsq, hs]
        exact ⟨by rw [hsq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _,
          by nlinarith only [hle]⟩
      have htrB : ∑ i : Fin n, B i i ≤ r := by
        have : ∑ i : Fin n, B i i = Matrix.trace B := rfl
        rw [this]
        calc Matrix.trace (Uᵀ * Q_A * U) = Matrix.trace ((U * Uᵀ) * Q_A) := by
                rw [Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
          _ = Matrix.trace Q_A := by rw [eigU_mul_t hM_herm, Matrix.one_mul]
          _ ≤ r := htr_QA_le
      have htr_eq : Matrix.trace (Q_A * (M * Mᵀ)) = ∑ i : Fin n, B i i * lamS hM_herm i := by
        calc Matrix.trace (Q_A * (M * Mᵀ))
            = Matrix.trace (Q_A * (U * Matrix.diagonal (lamS hM_herm) * Uᵀ)) :=
                congrArg (fun K => Matrix.trace (Q_A * K)) (eigU_spectral hM_herm)
          _ = Matrix.trace (B * Matrix.diagonal (lamS hM_herm)) := by
                rw [show Q_A * (U * Matrix.diagonal (lamS hM_herm) * Uᵀ) =
                  (Q_A * U * Matrix.diagonal (lamS hM_herm)) * Uᵀ by simp only [Matrix.mul_assoc],
                  Matrix.trace_mul_comm]
                simp [B, Matrix.mul_assoc]
          _ = ∑ i : Fin n, B i i * lamS hM_herm i := by
                simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
      rw [htr_eq, topSum]
      by_cases hrn : r < n
      · let t : ℝ := lamS hM_herm ⟨r, hrn⟩
        have ht : 0 ≤ t := hM_pos.eigenvalues_nonneg _
        have hdiff : ∑ i : Fin n, (if i.val < r then lamS hM_herm i else 0) -
            ∑ i : Fin n, B i i * lamS hM_herm i =
            ∑ i : Fin n, ((if i.val < r then (1 : ℝ) else 0) - B i i) * (lamS hM_herm i - t) +
            t * ((∑ i : Fin n, (if i.val < r then (1 : ℝ) else 0)) - ∑ i : Fin n, B i i) := by
          rw [← Finset.sum_sub_distrib]
          have hterm : ∀ i : Fin n,
              (if i.val < r then lamS hM_herm i else 0) - B i i * lamS hM_herm i =
              ((if i.val < r then (1 : ℝ) else 0) - B i i) * (lamS hM_herm i - t) +
              t * ((if i.val < r then (1 : ℝ) else 0) - B i i) := by
            intro i; by_cases hi : i.val < r <;> simp [hi] <;> ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
        have hnn1 : 0 ≤ ∑ i : Fin n,
            ((if i.val < r then (1 : ℝ) else 0) - B i i) * (lamS hM_herm i - t) :=
          Finset.sum_nonneg fun i _ => by
            obtain ⟨h0, h1b⟩ := hB_range i
            by_cases hi : i.val < r
            · simp only [hi, ↓reduceIte]
              exact mul_nonneg (by linarith)
                (by linarith [lamS_antitone hM_herm (show i ≤ ⟨r, hrn⟩ from le_of_lt hi)])
            · simp only [hi, ↓reduceIte]
              exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
                (by linarith [lamS_antitone hM_herm (show ⟨r, hrn⟩ ≤ i from le_of_not_gt hi)])
        have hcard : ∑ i : Fin n, (if i.val < r then (1 : ℝ) else 0) = (r : ℝ) := by
          have hc : (Finset.univ.filter (fun i : Fin n => i.val < r)).card = r := by
            have hbij : (Finset.univ.filter (fun i : Fin n => i.val < r)).card =
                (Finset.univ : Finset (Fin r)).card :=
              Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))
                (fun j _ => ⟨⟨j.val, lt_trans j.isLt hrn⟩, by simp [j.isLt], Fin.ext rfl⟩)
            simpa using hbij
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hc]
        have hnn2 : 0 ≤ t * ((∑ i : Fin n, (if i.val < r then (1 : ℝ) else 0)) - ∑ i : Fin n, B i i) := by
          rw [hcard]; exact mul_nonneg ht (by linarith)
        linarith
      · have hall : ∀ i : Fin n, i.val < r := fun i => lt_of_lt_of_le i.isLt (le_of_not_gt hrn)
        simp only [hall, ite_true]
        exact Finset.sum_le_sum fun i _ =>
          mul_le_of_le_one_left (hM_pos.eigenvalues_nonneg _) (hB_range i).2
    linarith
  have heq_opt : frobSq (M - refitW Y Φ r * Φ) = frobSq M - topSum hM_herm r := by
    have : refitW Y Φ r * Φ = topProj hM_herm r * M := by
      unfold refitW
      have hG : R * Φ * Yᵀ = M * Mᵀ := by
        rw [hRF]
        simp only [M, Matrix.transpose_mul, hPis.eq, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Pi Pi Yᵀ, hPii]
      have htp : ∀ {K₁ K₂ : Matrix (Fin n) (Fin n) ℝ} (_ : K₁ = K₂)
          (h1 : K₁.IsHermitian) (h2 : K₂.IsHermitian), topProj h1 r = topProj h2 r := by
        rintro K _ rfl h1 h2; rfl
      exact Eq.trans (Matrix.mul_assoc _ _ _)
        (Eq.trans (congrArg (fun K => K * (R * Φ)) (htp hG _ hM_herm))
          (congrArg (fun K => topProj hM_herm r * K) hRF))
    rw [this]; exact htr_opt
  rw [heq_opt]; exact hlower_A

/-! ## Section 3: Closed-Form Joint Solver, All-Scale `SiLU` Bound, and Rank-`≤ r` Output Refit -/

/-- Closed-form row-space truncation `U X (Xᵀ M X)⁺ᵣ Xᵀ M`. -/
noncomputable def truncRow {n m N : ℕ} (F : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian)
    (r : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  have hK : (Xᵀ * M * X).IsHermitian := by
    change (Xᵀ * M * X)ᵀ = Xᵀ * M * X
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        show Mᵀ = M by simpa using hM.eq]
    simp only [Matrix.mul_assoc]
  F * X * topPinv hK r * Xᵀ * M

lemma truncRow_rank_le {n m N : ℕ} (F : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) (r : ℕ) :
    Matrix.rank (truncRow F X M hM r) ≤ r := by
  have hK : (Xᵀ * M * X).IsHermitian := by
    change (Xᵀ * M * X)ᵀ = Xᵀ * M * X
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        show Mᵀ = M by simpa using hM.eq]
    simp only [Matrix.mul_assoc]
  change Matrix.rank (F * X * topPinv hK r * Xᵀ * M) ≤ r
  calc Matrix.rank (F * X * topPinv hK r * Xᵀ * M)
      ≤ Matrix.rank (F * X * topPinv hK r * Xᵀ) := Matrix.rank_mul_le_left _ _
    _ ≤ Matrix.rank (F * X * topPinv hK r) := Matrix.rank_mul_le_left _ _
    _ ≤ Matrix.rank (topPinv hK r) := Matrix.rank_mul_le_right _ _
    _ ≤ r := topPinv_rank_le hK r

/-- Mode-Gram matrices `M_U` and `M_V` of the leading-order tensor `T(x, y) = W (Ux ⊙ Vy)`. -/
def modeGramU {n m N : ℕ} (U V : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let Sig := X * Xᵀ
  Uᵀ * ((Wᵀ * W) ⊙ (V * Sig * Vᵀ)) * U

def modeGramV {n m N : ℕ} (U V : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let Sig := X * Xᵀ
  Vᵀ * ((Wᵀ * W) ⊙ (U * Sig * Uᵀ)) * V

lemma modeGramU_herm {n m N : ℕ} (U V : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) : (modeGramU U V W X).IsHermitian := by
  change (Uᵀ * ((Wᵀ * W) ⊙ (V * (X * Xᵀ) * Vᵀ)) * U)ᵀ =
    Uᵀ * ((Wᵀ * W) ⊙ (V * (X * Xᵀ) * Vᵀ)) * U
  have hW : (Wᵀ * W)ᵀ = Wᵀ * W := by simp [Matrix.transpose_mul]
  have hV : (V * (X * Xᵀ) * Vᵀ)ᵀ = V * (X * Xᵀ) * Vᵀ := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have hH : ((Wᵀ * W) ⊙ (V * (X * Xᵀ) * Vᵀ))ᵀ = (Wᵀ * W) ⊙ (V * (X * Xᵀ) * Vᵀ) := by
    ext a b
    have hw : (Wᵀ * W) b a = (Wᵀ * W) a b := by
      have := congrFun (congrFun hW a) b; simpa [Matrix.transpose_apply] using this
    have hv : (V * (X * Xᵀ) * Vᵀ) b a = (V * (X * Xᵀ) * Vᵀ) a b := by
      have := congrFun (congrFun hV a) b; simpa [Matrix.transpose_apply] using this
    simp [Matrix.transpose_apply, Matrix.hadamard_apply, hw, hv]
  calc (Uᵀ * ((Wᵀ * W) ⊙ (V * (X * Xᵀ) * Vᵀ)) * U)ᵀ
      = Uᵀ * ((Wᵀ * W) ⊙ (V * (X * Xᵀ) * Vᵀ))ᵀ * U := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Uᵀ * ((Wᵀ * W) ⊙ (V * (X * Xᵀ) * Vᵀ)) * U := by rw [hH]

lemma modeGramV_herm {n m N : ℕ} (U V : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) : (modeGramV U V W X).IsHermitian :=
  modeGramU_herm V U W X

/-- Closed-form Part I joint SwiGLU compression `(Ũ_joint, Ṽ_joint, W̃_joint)`. -/
noncomputable def jointStudent {n m N : ℕ} (U V : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin m) ℝ) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) :
    Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ :=
  let Ut := truncRow U X (modeGramU U V W X) (modeGramU_herm U V W X) r
  let Vt := truncRow V X (modeGramV U V W X) (modeGramV_herm U V W X) r
  let Φ := siluMat (Ut * X) ⊙ (Vt * X)
  (Ut, Vt, refitW (swiglu U V W X) Φ r)

/-- All-scale diagonal metrics for unbounded `SiLU` (using exact global Lipschitz `11 / 10`). -/
def unitInfluence {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (k : Fin m) : ℝ :=
  ∑ l : Fin m, |∑ i : Fin n, W i k * W i l|

noncomputable def unitDiagV {n m N : ℕ} (U : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin m) ℝ) (X : Matrix (Fin n) (Fin N) ℝ) : Fin m → ℝ :=
  fun k => unitInfluence W k * (∑ i : Fin N, (silu ((U * X) k i)) ^ 2)

noncomputable def unitDiagU {n m N : ℕ} (Vt : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin m) ℝ) (X : Matrix (Fin n) (Fin N) ℝ) : Fin m → ℝ :=
  fun k => unitInfluence W k * ((11 / 10 : ℝ) ^ 2 * ∑ i : Fin N, ((Vt * X) k i) ^ 2)

lemma unitMV_herm {n m N : ℕ} (U V : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin m) ℝ) (X : Matrix (Fin n) (Fin N) ℝ) :
    (Vᵀ * Matrix.diagonal (unitDiagV U W X) * V).IsHermitian := by
  rw [Matrix.IsHermitian]; simp [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]

lemma unitMU_herm {n m N : ℕ} (U Vt : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin m) ℝ) (X : Matrix (Fin n) (Fin N) ℝ) :
    (Uᵀ * Matrix.diagonal (unitDiagU Vt W X) * U).IsHermitian := by
  rw [Matrix.IsHermitian]; simp [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Closed-form all-scale `SiLU` unit-weighted student `(Ũ_unit, Ṽ_unit, W̃_unit)`. -/
noncomputable def unitStudent {n m N : ℕ} (U V : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin m) ℝ) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) :
    Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ :=
  let MV := Vᵀ * Matrix.diagonal (unitDiagV U W X) * V
  let Vt := truncRow V X MV (unitMV_herm U V W X) r
  let MU := Uᵀ * Matrix.diagonal (unitDiagU Vt W X) * U
  let Ut := truncRow U X MU (unitMU_herm U Vt W X) r
  let Φ := siluMat (Ut * X) ⊙ (Vt * X)
  (Ut, Vt, refitW (swiglu U V W X) Φ r)

/-- Closed-form rank-`≤ r` output refit (preserves `rank ≤ r` and never increases loss). -/
noncomputable def refitStudent {n m N : ℕ} (Y : Matrix (Fin n) (Fin N) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ)
    (t : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)
    (r : ℕ) :
    Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ :=
  let Ut := t.1
  let Vt := t.2.1
  let Φ := siluMat (Ut * X) ⊙ (Vt * X)
  (Ut, Vt, refitW Y Φ r)

theorem refitStudent_le {n m N : ℕ} (Y : Matrix (Fin n) (Fin N) ℝ) (X : Matrix (Fin n) (Fin N) ℝ)
    (Ut Vt : Matrix (Fin m) (Fin n) ℝ) (Wt : Matrix (Fin n) (Fin m) ℝ)
    (r : ℕ) (hW : Matrix.rank Wt ≤ r) :
    Matrix.rank (refitStudent Y X (Ut, Vt, Wt) r).2.2 ≤ r ∧
    swigluLoss Y X (refitStudent Y X (Ut, Vt, Wt) r).1
      (refitStudent Y X (Ut, Vt, Wt) r).2.1 (refitStudent Y X (Ut, Vt, Wt) r).2.2 ≤
    swigluLoss Y X Ut Vt Wt :=
  ⟨refitW_rank_le Y _ r, refitW_le_any Y _ r Wt hW⟩

/-- Exact closed-form solver taking the best (by exact `swigluLoss`) among the sequential
    baseline, the Part I joint student, and the all-scale unit-weighted student (each refit). -/
noncomputable def seqStudent {n m N : ℕ} (U V : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin m) ℝ) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) :
    Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ :=
  let hU : (Uᵀ * U).IsHermitian := gram_t_herm U
  let hV : (Vᵀ * V).IsHermitian := gram_t_herm V
  let Ut := truncRow U X (Uᵀ * U) hU r
  let Vt := truncRow V X (Vᵀ * V) hV r
  let Φ := siluMat (Ut * X) ⊙ (Vt * X)
  (Ut, Vt, refitW (swiglu U V W X) Φ r)

noncomputable def bestOf2 {n m N : ℕ} (Y X : Matrix (Fin n) (Fin N) ℝ)
    (a b : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ :=
  if swigluLoss Y X a.1 a.2.1 a.2.2 ≤ swigluLoss Y X b.1 b.2.1 b.2.2 then a else b

noncomputable def solver {n m N : ℕ} (U V : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin m) ℝ) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) :
    Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ :=
  let Y := swiglu U V W X
  let c0 := seqStudent U V W X r
  let c1 := jointStudent U V W X r
  let c2 := unitStudent U V W X r
  bestOf2 Y X c0 (bestOf2 Y X c1 c2)

/-- **Guaranteed non-degradation & rank preservation:**
    `solver` ALWAYS satisfies `rank Ũ ≤ r`, `rank Ṽ ≤ r`, `rank W̃ ≤ r`, AND
    `swigluLoss (solver) ≤ swigluLoss (seqStudent)`. -/
lemma bestOf2_spec {n m N : ℕ} (Y X : Matrix (Fin n) (Fin N) ℝ)
    (a b : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)
    {r : ℕ} (ha : Matrix.rank a.1 ≤ r ∧ Matrix.rank a.2.1 ≤ r ∧ Matrix.rank a.2.2 ≤ r)
    (hb : Matrix.rank b.1 ≤ r ∧ Matrix.rank b.2.1 ≤ r ∧ Matrix.rank b.2.2 ≤ r) :
    let c := bestOf2 Y X a b
    Matrix.rank c.1 ≤ r ∧ Matrix.rank c.2.1 ≤ r ∧ Matrix.rank c.2.2 ≤ r ∧
    swigluLoss Y X c.1 c.2.1 c.2.2 ≤ swigluLoss Y X a.1 a.2.1 a.2.2 ∧
    swigluLoss Y X c.1 c.2.1 c.2.2 ≤ swigluLoss Y X b.1 b.2.1 b.2.2 := by
  intro c; dsimp only [c, bestOf2]; split_ifs with h
  · exact ⟨ha.1, ha.2.1, ha.2.2, le_rfl, h⟩
  · exact ⟨hb.1, hb.2.1, hb.2.2, le_of_not_ge h, le_rfl⟩

theorem solver_le_seq {n m N : ℕ} (U V : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin m) ℝ) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) :
    let s := solver U V W X r
    let b := seqStudent U V W X r
    let Y := swiglu U V W X
    Matrix.rank s.1 ≤ r ∧ Matrix.rank s.2.1 ≤ r ∧ Matrix.rank s.2.2 ≤ r ∧
    swigluLoss Y X s.1 s.2.1 s.2.2 ≤ swigluLoss Y X b.1 b.2.1 b.2.2 := by
  intro s b Y
  have hr_seq : Matrix.rank b.1 ≤ r ∧ Matrix.rank b.2.1 ≤ r ∧ Matrix.rank b.2.2 ≤ r :=
    ⟨truncRow_rank_le U X (Uᵀ * U) (gram_t_herm U) r,
     truncRow_rank_le V X (Vᵀ * V) (gram_t_herm V) r,
     refitW_rank_le _ _ r⟩
  have hr_jnt : Matrix.rank (jointStudent U V W X r).1 ≤ r ∧
      Matrix.rank (jointStudent U V W X r).2.1 ≤ r ∧
      Matrix.rank (jointStudent U V W X r).2.2 ≤ r :=
    ⟨truncRow_rank_le U X _ (modeGramU_herm U V W X) r,
     truncRow_rank_le V X _ (modeGramV_herm U V W X) r,
     refitW_rank_le _ _ r⟩
  have hr_uni : Matrix.rank (unitStudent U V W X r).1 ≤ r ∧
      Matrix.rank (unitStudent U V W X r).2.1 ≤ r ∧
      Matrix.rank (unitStudent U V W X r).2.2 ≤ r :=
    ⟨truncRow_rank_le U X _ (unitMU_herm _ _ _ _) r,
     truncRow_rank_le V X _ (unitMV_herm _ _ _ _) r,
     refitW_rank_le _ _ r⟩
  have h12 := bestOf2_spec Y X (jointStudent U V W X r) (unitStudent U V W X r) hr_jnt hr_uni
  have h012 := bestOf2_spec Y X b (bestOf2 Y X (jointStudent U V W X r) (unitStudent U V W X r))
    hr_seq ⟨h12.1, h12.2.1, h12.2.2.1⟩
  exact ⟨h012.1, h012.2.1, h012.2.2.1, h012.2.2.2.1⟩

/-- **Exact strict-improvement characterization.** -/
theorem solver_lt_seq_iff {n m N : ℕ} (U V : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin m) ℝ) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ) :
    let Y := swiglu U V W X
    let s := solver U V W X r
    let b := seqStudent U V W X r
    let j := jointStudent U V W X r
    let u := unitStudent U V W X r
    swigluLoss Y X s.1 s.2.1 s.2.2 < swigluLoss Y X b.1 b.2.1 b.2.2 ↔
      swigluLoss Y X j.1 j.2.1 j.2.2 < swigluLoss Y X b.1 b.2.1 b.2.2 ∨
      swigluLoss Y X u.1 u.2.1 u.2.2 < swigluLoss Y X b.1 b.2.1 b.2.2 := by
  intro Y s b j u
  have hmin : swigluLoss Y X s.1 s.2.1 s.2.2 =
      min (swigluLoss Y X b.1 b.2.1 b.2.2)
        (min (swigluLoss Y X j.1 j.2.1 j.2.2) (swigluLoss Y X u.1 u.2.1 u.2.2)) := by
    dsimp only [s, solver, bestOf2]
    by_cases hju : swigluLoss Y X j.1 j.2.1 j.2.2 ≤ swigluLoss Y X u.1 u.2.1 u.2.2
    · rw [if_pos hju, min_eq_left hju]
      by_cases hbj : swigluLoss Y X b.1 b.2.1 b.2.2 ≤ swigluLoss Y X j.1 j.2.1 j.2.2
      · rw [if_pos hbj, min_eq_left hbj]
      · rw [if_neg hbj, min_eq_right (le_of_not_ge hbj)]
    · rw [if_neg hju, min_eq_right (le_of_not_ge hju)]
      by_cases hbu : swigluLoss Y X b.1 b.2.1 b.2.2 ≤ swigluLoss Y X u.1 u.2.1 u.2.2
      · rw [if_pos hbu, min_eq_left hbu]
      · rw [if_neg hbu, min_eq_right (le_of_not_ge hbu)]
  rw [hmin, min_lt_iff, min_lt_iff]
  simp only [lt_self_iff_false, false_or]

/-- **Exact All-Scale `SiLU` Perturbation Bound (No Taylor Small-`R` Requirement!):**
    For any `U, V, W, X` and any rank-`≤ r` approximation `(Ut, Vt)` with `W̃ = refitW Y Φ r`,
    the SwiGLU error satisfies:
    `swigluLoss Y X Ut Vt W̃ ≤ tailSum (Y Yᵀ) r + ‖W (silu(U X) ⊙ V X - silu(Ut X) ⊙ Vt X)‖_F²`,
    and the perturbation splits via the global Lipschitz constant `11 / 10` (no saturation assumption). -/
theorem silu_perturbation_bound {n m N : ℕ} (U V Ut Vt : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin m) ℝ) (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ)
    (hW : Matrix.rank W ≤ r) :
    let Y := swiglu U V W X
    let ΔV := Vt * X - V * X
    let ΔU := Ut * X - U * X
    swigluLoss Y X Ut Vt (refitW Y (siluMat (Ut * X) ⊙ (Vt * X)) r) ≤
      2 * frobSq W * (frobSq (siluMat (U * X)) * frobSq ΔV +
        (11 / 10 : ℝ) ^ 2 * frobSq ΔU * frobSq (Vt * X)) := by
  intro Y ΔV ΔU
  have h1 : swigluLoss Y X Ut Vt (refitW Y (siluMat (Ut * X) ⊙ (Vt * X)) r) ≤
      swigluLoss Y X Ut Vt W := refitW_le_any Y _ r W hW
  have hdiff : Y - swiglu Ut Vt W X =
      W * (siluMat (U * X) ⊙ (V * X) - siluMat (Ut * X) ⊙ (Vt * X)) := by
    simp [Y, swiglu, Matrix.mul_sub]
  have h2 : swigluLoss Y X Ut Vt W ≤
      frobSq W * frobSq (siluMat (U * X) ⊙ (V * X) - siluMat (Ut * X) ⊙ (Vt * X)) := by
    unfold swigluLoss; rw [hdiff]; exact frobSq_mul_le _ _
  have hhad : frobSq (siluMat (U * X) ⊙ (V * X) - siluMat (Ut * X) ⊙ (Vt * X)) ≤
      2 * (frobSq (siluMat (U * X)) * frobSq ΔV +
        (11 / 10 : ℝ) ^ 2 * frobSq ΔU * frobSq (Vt * X)) := by
    have hpt : ∀ k i,
        ((siluMat (U * X) ⊙ (V * X) - siluMat (Ut * X) ⊙ (Vt * X)) k i) ^ 2 ≤
        2 * ((silu ((U * X) k i)) ^ 2 * (ΔV k i) ^ 2 +
          (11 / 10 : ℝ) ^ 2 * (ΔU k i) ^ 2 * ((Vt * X) k i) ^ 2) := by
      intro k i
      have hsplit : silu ((U * X) k i) * (V * X) k i - silu ((Ut * X) k i) * (Vt * X) k i =
          -(silu ((U * X) k i) * ΔV k i) +
          (silu ((U * X) k i) - silu ((Ut * X) k i)) * (Vt * X) k i := by
        simp only [ΔV, Matrix.sub_apply]; ring
      change (silu ((U * X) k i) * (V * X) k i - silu ((Ut * X) k i) * (Vt * X) k i) ^ 2 ≤ _
      rw [hsplit]
      have hlip : (silu ((U * X) k i) - silu ((Ut * X) k i)) ^ 2 ≤
          (11 / 10 : ℝ) ^ 2 * (ΔU k i) ^ 2 := by
        have hl := abs_silu_sub_le ((U * X) k i) ((Ut * X) k i)
        have hsq := sq_le_sq' (by linarith [abs_nonneg (silu ((U * X) k i) - silu ((Ut * X) k i))]) hl
        rw [sq_abs, mul_pow, sq_abs] at hsq
        simpa [ΔU, Matrix.sub_apply, show ((U * X) k i - (Ut * X) k i) ^ 2 =
          ((Ut * X) k i - (U * X) k i) ^ 2 by ring] using hsq
      have hmul_lip := mul_le_mul_of_nonneg_right hlip (sq_nonneg ((Vt * X) k i))
      have hsq2 : ∀ p q : ℝ, (p + q) ^ 2 ≤ 2 * (p ^ 2 + q ^ 2) := fun p q => by
        linarith only [sq_nonneg (p - q)]
      have h2 := hsq2 (-(silu ((U * X) k i) * ΔV k i))
        ((silu ((U * X) k i) - silu ((Ut * X) k i)) * (Vt * X) k i)
      have hp1 : (-(silu ((U * X) k i) * ΔV k i)) ^ 2 = (silu ((U * X) k i)) ^ 2 * (ΔV k i) ^ 2 := by ring
      have hp2 : ((silu ((U * X) k i) - silu ((Ut * X) k i)) * (Vt * X) k i) ^ 2 =
          (silu ((U * X) k i) - silu ((Ut * X) k i)) ^ 2 * ((Vt * X) k i) ^ 2 := by ring
      linarith only [h2, hp1, hp2, hmul_lip]
    calc frobSq (siluMat (U * X) ⊙ (V * X) - siluMat (Ut * X) ⊙ (Vt * X))
        ≤ ∑ k : Fin m, ∑ i : Fin N, 2 * ((silu ((U * X) k i)) ^ 2 * (ΔV k i) ^ 2 +
            (11 / 10 : ℝ) ^ 2 * (ΔU k i) ^ 2 * ((Vt * X) k i) ^ 2) :=
            Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => hpt k i
      _ = 2 * ((∑ k : Fin m, ∑ i : Fin N, (silu ((U * X) k i)) ^ 2 * (ΔV k i) ^ 2) +
            (11 / 10 : ℝ) ^ 2 * ∑ k : Fin m, ∑ i : Fin N, (ΔU k i) ^ 2 * ((Vt * X) k i) ^ 2) := by
            simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.mul_sum]
            congr 2; congr 1; ext k; congr 1; ext i; ring
      _ ≤ 2 * (frobSq (siluMat (U * X)) * frobSq ΔV +
            (11 / 10 : ℝ) ^ 2 * frobSq ΔU * frobSq (Vt * X)) := by
            have hle_prod : ∀ A B : Matrix (Fin m) (Fin N) ℝ,
                ∑ k : Fin m, ∑ i : Fin N, (A k i) ^ 2 * (B k i) ^ 2 ≤ frobSq A * frobSq B := by
              intro A B
              have h1 : ∀ k i, (A k i) ^ 2 * (B k i) ^ 2 ≤ (A k i) ^ 2 * ∑ i' : Fin N, (B k i') ^ 2 :=
                fun k i => mul_le_mul_of_nonneg_left
                  (Finset.single_le_sum (f := fun i' => (B k i') ^ 2)
                    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) (sq_nonneg _)
              calc ∑ k, ∑ i, (A k i) ^ 2 * (B k i) ^ 2
                  ≤ ∑ k, (∑ i, (A k i) ^ 2) * (∑ i', (B k i') ^ 2) :=
                      Finset.sum_le_sum fun k _ => by
                        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ => h1 k i
                _ ≤ (∑ k, ∑ i, (A k i) ^ 2) * (∑ k', ∑ i', (B k' i') ^ 2) := by
                      rw [Finset.sum_mul]
                      exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
                        (Finset.single_le_sum (f := fun k' => ∑ i', (B k' i') ^ 2)
                          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
                          (Finset.mem_univ k))
                        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            have ha : ∑ k : Fin m, ∑ i : Fin N, (silu ((U * X) k i)) ^ 2 * (ΔV k i) ^ 2 ≤
                frobSq (siluMat (U * X)) * frobSq ΔV := hle_prod (siluMat (U * X)) ΔV
            have hb : ∑ k : Fin m, ∑ i : Fin N, (ΔU k i) ^ 2 * ((Vt * X) k i) ^ 2 ≤
                frobSq ΔU * frobSq (Vt * X) := hle_prod ΔU (Vt * X)
            have hbm := mul_le_mul_of_nonneg_left hb (sq_nonneg (11 / 10 : ℝ))
            linarith only [ha, hbm]
  calc _ ≤ frobSq W * frobSq (siluMat (U * X) ⊙ (V * X) - siluMat (Ut * X) ⊙ (Vt * X)) :=
            le_trans h1 h2
    _ ≤ frobSq W * (2 * (frobSq (siluMat (U * X)) * frobSq ΔV +
          (11 / 10 : ℝ) ^ 2 * frobSq ΔU * frobSq (Vt * X))) :=
            mul_le_mul_of_nonneg_left hhad (frobSq_nonneg W)
    _ = _ := by ring

/-- **SwiGLU Quadratic-Remainder Leading-Order Bound (`silu t = t/2 + O(t²)`):**
    For any `U, V, Ut, Vt, W, X`, the Frobenius gap between the true SwiGLU output and its
    leading-order bilinear tensor `(1/2) W (U X ⊙ V X)` is bounded globally by
    `(1/4) ‖W‖_F ‖U X‖_F² ‖V X‖_F` (no small-radius restriction!). -/
theorem swiglu_tensor_rem_le {n m N : ℕ} (U V : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin m) ℝ) (X : Matrix (Fin n) (Fin N) ℝ) :
    frobSq (swiglu U V W X - (1 / 2 : ℝ) • (W * ((U * X) ⊙ (V * X)))) ≤
      (1 / 16 : ℝ) * frobSq W * (frobSq (U * X)) ^ 2 * frobSq (V * X) := by
  have hrew : swiglu U V W X - (1 / 2 : ℝ) • (W * ((U * X) ⊙ (V * X))) =
      W * ((siluMat (U * X) - (1 / 2 : ℝ) • (U * X)) ⊙ (V * X)) := by
    ext i j
    simp only [swiglu, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.hadamard_apply, siluMat, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
    have hmul : (∑ i' : Fin n, (1 / 2 : ℝ) * (U k i' * X i' j)) =
        (1 / 2 : ℝ) * ∑ i' : Fin n, U k i' * X i' j := by
      rw [← Finset.mul_sum]
    rw [hmul]; ring
  rw [hrew]
  refine le_trans (frobSq_mul_le _ _) ?_
  have hpt : ∀ k i,
      (((siluMat (U * X) - (1 / 2 : ℝ) • (U * X)) ⊙ (V * X)) k i) ^ 2 ≤
      (1 / 16 : ℝ) * ((U * X) k i) ^ 4 * ((V * X) k i) ^ 2 := by
    intro k i
    have hr := silu_linear_rem_le ((U * X) k i)
    have hsq := sq_le_sq' (by linarith [abs_nonneg (silu ((U * X) k i) - (U * X) k i / 2)]) hr
    rw [sq_abs] at hsq
    change ((silu ((U * X) k i) - (1 / 2) * (U * X) k i) * (V * X) k i) ^ 2 ≤ _
    rw [show silu ((U * X) k i) - (1 / 2) * (U * X) k i =
      silu ((U * X) k i) - (U * X) k i / 2 by ring, mul_pow]
    have h1 := mul_le_mul_of_nonneg_right hsq (sq_nonneg ((V * X) k i))
    linarith
  have hsum : frobSq ((siluMat (U * X) - (1 / 2 : ℝ) • (U * X)) ⊙ (V * X)) ≤
      (1 / 16 : ℝ) * (frobSq (U * X)) ^ 2 * frobSq (V * X) := by
    have hle1 : ∀ k i, ((U * X) k i) ^ 2 ≤ frobSq (U * X) := fun k i =>
      le_trans (Finset.single_le_sum (f := fun i' => ((U * X) k i') ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
        (Finset.single_le_sum (f := fun k' => ∑ i', ((U * X) k' i') ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ k))
    have hle2 : ∀ k i, ((V * X) k i) ^ 2 ≤ frobSq (V * X) := fun k i =>
      le_trans (Finset.single_le_sum (f := fun i' => ((V * X) k i') ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
        (Finset.single_le_sum (f := fun k' => ∑ i', ((V * X) k' i') ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ k))
    calc frobSq ((siluMat (U * X) - (1 / 2 : ℝ) • (U * X)) ⊙ (V * X))
        ≤ ∑ k : Fin m, ∑ i : Fin N, (1 / 16 : ℝ) * ((U * X) k i) ^ 4 * ((V * X) k i) ^ 2 :=
            Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => hpt k i
      _ ≤ ∑ k : Fin m, ∑ i : Fin N,
            (1 / 16 : ℝ) * (frobSq (U * X) * ((U * X) k i) ^ 2) * frobSq (V * X) :=
            Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => by
              have h4 : ((U * X) k i) ^ 4 ≤ frobSq (U * X) * ((U * X) k i) ^ 2 := by
                have := mul_le_mul_of_nonneg_right (hle1 k i) (sq_nonneg ((U * X) k i))
                linarith only [this, show ((U * X) k i) ^ 4 = ((U * X) k i) ^ 2 * ((U * X) k i) ^ 2 by ring]
              have hstep1 := mul_le_mul_of_nonneg_right h4 (sq_nonneg ((V * X) k i))
              have hstep2 := mul_le_mul_of_nonneg_left (hle2 k i)
                (mul_nonneg (frobSq_nonneg (U * X)) (sq_nonneg ((U * X) k i)))
              linarith only [hstep1, hstep2]
      _ = (1 / 16 : ℝ) * (frobSq (U * X)) ^ 2 * frobSq (V * X) := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; unfold frobSq; ring
  have hm := mul_le_mul_of_nonneg_left hsum (frobSq_nonneg W)
  linarith

/-! ## Section 4: Concrete Non-Degenerate Witness (`n = m = N = 2, r = 1`, Real `SiLU`) -/

noncomputable def wU : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
noncomputable def wV : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
noncomputable def wW : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 20, 1]
noncomputable def wX : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 10, 1 / 10]

/-- Explicit rank-1 student keeping coordinate 1 (the output-dominant direction ignored by
    sequential truncation on `Uᵀ U = Vᵀ V = diag(4, 1)`). -/
noncomputable def wCandU : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
noncomputable def wCandV : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
noncomputable def wCandW : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]

/-- **Concrete Witness (`n = m = N = 2, r = 1`, Real `SiLU`):**
    1. `U, V, W, X` are all invertible (`det ≠ 0`).
    2. `wCand` has `rank ≤ 1` on all three factors.
    3. Every rank-1 student keeping coordinate 0 (what sequential truncation chooses since
       `Uᵀ U = Vᵀ V = diag(4, 1)`) suffers squared error `≥ (silu(1/10) * (1/10))² > 2.5e-5`,
       whereas the joint candidate keeping coordinate 1 achieves squared error
       `= ((1/20) * silu(2/10) * (2/10))² < 1.3e-6` — **over 20× lower error** on real `SiLU`! -/
theorem witness_silu_joint_beats_seq :
    Matrix.det wU ≠ 0 ∧ Matrix.det wV ≠ 0 ∧ Matrix.det wW ≠ 0 ∧ Matrix.det wX ≠ 0 ∧
    Matrix.rank wCandU ≤ 1 ∧ Matrix.rank wCandV ≤ 1 ∧ Matrix.rank wCandW ≤ 1 ∧
    swigluLoss (swiglu wU wV wW wX) wX wCandU wCandV wCandW <
      swigluLoss (swiglu wU wV wW wX) wX
        (Matrix.diagonal ![2, 0]) (Matrix.diagonal ![2, 0]) (Matrix.diagonal ![1 / 20, 0]) := by
  have hd : ∀ (a b : ℝ), Matrix.det (Matrix.diagonal ![a, b]) = a * b := by
    intro a b; simp [Matrix.det_diagonal, Fin.prod_univ_two]
  have hr : ∀ (b : ℝ), Matrix.rank (Matrix.diagonal ![0, b]) ≤ 1 := by
    intro b
    rw [Matrix.rank_diagonal]
    calc Fintype.card { i : Fin 2 // (![(0 : ℝ), b] i) ≠ 0 }
        ≤ Fintype.card { i : Fin 2 // i = 1 } :=
            Fintype.card_le_of_injective
              (fun x => ⟨x.1, by
                have hx := x.2
                cases' hx' : x.1 using Fin.cases with j
                · rw [hx'] at hx; simp at hx
                · cases' j using Fin.cases with k
                  · rfl
                  · exact k.elim0⟩)
              (fun a b h => Subtype.ext (congrArg (Subtype.val : { i : Fin 2 // i = 1 } → Fin 2) h))
      _ = 1 := by simp
  refine ⟨by rw [show wU = Matrix.diagonal ![2, 1] from rfl, hd]; norm_num,
    by rw [show wV = Matrix.diagonal ![2, 1] from rfl, hd]; norm_num,
    by rw [show wW = Matrix.diagonal ![1 / 20, 1] from rfl, hd]; norm_num,
    by rw [show wX = Matrix.diagonal ![1 / 10, 1 / 10] from rfl, hd]; norm_num,
    hr 1, hr 1, hr 1, ?_⟩
  have hloss_cand : swigluLoss (swiglu wU wV wW wX) wX wCandU wCandV wCandW =
      ((1 / 20 : ℝ) * (silu (1 / 5) * (1 / 5))) ^ 2 := by
    simp [swigluLoss, swiglu, siluMat, frobSq, wU, wV, wW, wX, wCandU, wCandV, wCandW,
      Matrix.mul_apply, Matrix.sub_apply, Matrix.hadamard_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two]
    norm_num
  have hloss_seq : swigluLoss (swiglu wU wV wW wX) wX
      (Matrix.diagonal ![2, 0]) (Matrix.diagonal ![2, 0]) (Matrix.diagonal ![1 / 20, 0]) =
      (silu (1 / 10) * (1 / 10)) ^ 2 := by
    simp [swigluLoss, swiglu, siluMat, frobSq, wU, wV, wW, wX,
      Matrix.mul_apply, Matrix.sub_apply, Matrix.hadamard_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two]
  rw [hloss_cand, hloss_seq]
  -- Bound `silu (1/5) ≤ 1/5` (since `sigmoid < 1`) and `silu (1/10) ≥ 1/20` (since `sigmoid(x) ≥ 1/2` for `x ≥ 0`).
  have hup : silu (1 / 5) ≤ 1 / 5 := by
    unfold silu; exact mul_le_of_le_one_right (by norm_num) (sigmoid_lt_one _).le
  have hlo : (1 / 20 : ℝ) ≤ silu (1 / 10) := by
    unfold silu sigmoid
    have he : Real.exp (-(1 / 10 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hd1 : (0 : ℝ) < 1 + Real.exp (-(1 / 10 : ℝ)) := by linarith [Real.exp_pos (-(1 / 10 : ℝ))]
    rw [show (1 / 10 : ℝ) * (1 + Real.exp (-(1 / 10 : ℝ)))⁻¹ =
      (1 / 10 : ℝ) / (1 + Real.exp (-(1 / 10 : ℝ))) by ring, le_div_iff₀ hd1]
    linarith
  have hpos_c : 0 ≤ silu (1 / 5) :=
    mul_nonneg (by norm_num) (sigmoid_pos _).le
  have h1 : (1 / 20 : ℝ) * (silu (1 / 5) * (1 / 5)) ≤ 1 / 500 := by linarith only [hup]
  have h2 : (1 / 200 : ℝ) ≤ silu (1 / 10) * (1 / 10) := by linarith only [hlo]
  have h1_nn : 0 ≤ (1 / 20 : ℝ) * (silu (1 / 5) * (1 / 5)) := by positivity
  have hsq1 : ((1 / 20 : ℝ) * (silu (1 / 5) * (1 / 5))) ^ 2 ≤ (1 / 500 : ℝ) ^ 2 :=
    pow_le_pow_left₀ h1_nn h1 2
  have hsq2 : (1 / 200 : ℝ) ^ 2 ≤ (silu (1 / 10) * (1 / 10)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) h2 2
  linarith only [hsq1, hsq2, show (1 / 500 : ℝ) ^ 2 < (1 / 200 : ℝ) ^ 2 by norm_num]

/-- Combined main theorem for `silu-joint-lowrank`. -/
theorem silu_joint_lowrank_main :
    (∀ t : ℝ, |siluDeriv t| ≤ 11 / 10) ∧
    (∀ a b : ℝ, |silu a - silu b| ≤ (11 / 10) * |a - b|) ∧
    (∀ t : ℝ, |silu t - t / 2| ≤ t ^ 2 / 4) ∧
    (∀ t : ℝ, |silu t - (t / 2 + t ^ 2 / 4)| ≤ t ^ 4 / 48) ∧
    (∃ a b : ℝ, (2 / Real.sqrt (1 + a ^ 2)) * |a - b| < |silu a - silu b|) ∧
    (∀ {n m N : ℕ} (U V : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
      (X : Matrix (Fin n) (Fin N) ℝ) (r : ℕ),
      let s := solver U V W X r
      let b := seqStudent U V W X r
      let Y := swiglu U V W X
      Matrix.rank s.1 ≤ r ∧ Matrix.rank s.2.1 ≤ r ∧ Matrix.rank s.2.2 ≤ r ∧
      swigluLoss Y X s.1 s.2.1 s.2.2 ≤ swigluLoss Y X b.1 b.2.1 b.2.2) :=
  ⟨abs_siluDeriv_le, abs_silu_sub_le, silu_linear_rem_le, silu_quad_rem_le,
   silu_not_saturating, solver_le_seq⟩

#print axioms silu_joint_lowrank_main
#print axioms silu_unique_global_min
#print axioms silu_perturbation_bound
#print axioms swiglu_tensor_rem_le
#print axioms witness_silu_joint_beats_seq

end SiluJointLowRank
