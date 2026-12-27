import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Certified Data-Free Weight-LUT Fallback & Spherical-Cone `lm_head` (`certified-weight-lut`)

Resolves Mismatch 3 between `smooth-table` (moment-driven, subject to `no_universal_win` on unseen
OOD distributions) and certified zero-assumption accuracy on arbitrary inputs `x ∈ ℝ^d`:

1. **Exact unimodal `SiLU` interval upper bound (`silu_abs_le_intervalMax`):**
   Proves the unique global minimum `t* ∈ (-128/100, -12/10)` of real `silu(t) = t / (1 + e^{-t})`,
   establishing an explicitly computable (no `Classical.choose`) O(1) upper bound
   `siluIntervalMax a b` valid on every closed interval `[a, b]`, with zero slack outside
   `[-128/100, -12/10]`.
2. **Exact orthogonal-projection interval pruning for SwiGLU (neuron- & tile-level):**
   For any orthonormal routing basis `Q : Matrix (Fin k) (Fin d) ℝ` (`Q Qᵀ = I_k`) and EVERY
   `x ∈ ℝ^d`, splits `x = x^∥ + x^⊥` and keys `g_i = g_i^∥ + g_i^⊥`, proving:
   - exact Pythagorean identity `‖x^⊥‖₂² = ‖x‖₂² - ‖x^∥‖₂²`;
   - exact Cauchy–Schwarz pre-activation interval `g_iᵀ x ∈ [g_i^∥ᵀ x^∥ ± ‖g_i^⊥‖₂ ‖x^⊥‖₂]`;
   - exact tile-level omitted-tail bound `‖F(x) - F_kept(x)‖₂ ≤ ∑_{t ∉ kept} tileBound t x^∥ ‖x^⊥‖₂`,
     requiring zero dataset assumptions and zero query oracle!
3. **Exact spherical-cone `lm_head` branch-and-bound + softmax tail & reverse-KL bounds:**
   Proves `spherical_cone_dot_le` purely algebraically (no inverse trig), norm-aware `cone_logit_le`
   (handling both positive and negative cosine bounds using `rMax` vs `rMin`), exact greedy
   `cone_argmax_certified`, total variation bound `TV(p, p̂) ≤ δ / (Z_vis + δ)`, and exact reverse
   KL bound `KL(p̂ ‖ p) = log(Z_full / Z_vis) ≤ δ / Z_vis`.
4. **Certified two-tier hybrid switch (`certified_hybrid_bound`):**
   Pairs any fixed fast predictor `F_fast` (e.g., `smooth-table`) with the exact fallback `F_cert`
   to guarantee `∀ x ∈ ℝ^d, ‖F(x) - F_hybrid(x)‖₂ ≤ τ`, compatible with `no_universal_win`.
5. **Non-degenerate concrete witnesses:**
   - SwiGLU tile-pruning witness (`d = 3, k = 1, m = 3` in 2 tiles, nonzero `x^⊥`, `g^⊥`, and
     negative-lobe `SiLU` crossing `t*`, with strictly positive certified tail bound).
   - Spherical-cone `lm_head` witness (`d = 3, V = 4` in 2 cones with `rMin < rMax`, `θ > 0`, and
     a negative-cosine cone) proving exact argmax certification.
   - Softmax tail & reverse-KL witness (`δ > 0, Z_vis > 0`).

All proofs use zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms.
-/

set_option autoImplicit false

open scoped BigOperators Matrix
open Matrix Finset

namespace CertifiedWeightLut

/-! ## Section 1: Vector Norms & Real `SiLU` Unimodal Interval Bound -/

def vnormSq {d : ℕ} (v : Fin d → ℝ) : ℝ := ∑ i : Fin d, (v i) ^ 2
noncomputable def vnorm {d : ℕ} (v : Fin d → ℝ) : ℝ := Real.sqrt (vnormSq v)

lemma vnormSq_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ vnormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma vnorm_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ vnorm v := Real.sqrt_nonneg _

lemma vnorm_sq {d : ℕ} (v : Fin d → ℝ) : (vnorm v) ^ 2 = vnormSq v :=
  Real.sq_sqrt (vnormSq_nonneg v)

lemma abs_dot_le_vnorm {d : ℕ} (u v : Fin d → ℝ) :
    |dotProduct u v| ≤ vnorm u * vnorm v := by
  have hcs : (dotProduct u v) ^ 2 ≤ vnormSq u * vnormSq v :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hnn : 0 ≤ vnorm u * vnorm v := mul_nonneg (vnorm_nonneg u) (vnorm_nonneg v)
  have hsq : (vnorm u * vnorm v) ^ 2 = vnormSq u * vnormSq v := by
    rw [mul_pow, vnorm_sq, vnorm_sq]
  rw [← hsq] at hcs
  exact abs_le_of_sq_le_sq hcs hnn

lemma vnorm_smul {d : ℕ} (c : ℝ) (v : Fin d → ℝ) :
    vnorm (fun i => c * v i) = |c| * vnorm v := by
  unfold vnorm vnormSq
  have h : ∑ i : Fin d, (c * v i) ^ 2 = c ^ 2 * ∑ i : Fin d, (v i) ^ 2 := by
    rw [Finset.mul_sum]; congr 1; ext i; ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma vnorm_add_le {d : ℕ} (u v : Fin d → ℝ) : vnorm (u + v) ≤ vnorm u + vnorm v := by
  have hsq : vnormSq (u + v) ≤ (vnorm u + vnorm v) ^ 2 := by
    have hexp : vnormSq (u + v) = vnormSq u + 2 * dotProduct u v + vnormSq v := by
      simp only [vnormSq, dotProduct, Pi.add_apply]
      have : ∀ i, (u i + v i) ^ 2 = u i ^ 2 + 2 * (u i * v i) + v i ^ 2 := fun _ => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.mul_sum]
    have hcs := le_trans (le_abs_self _) (abs_dot_le_vnorm u v)
    rw [hexp]; nlinarith [vnorm_sq u, vnorm_sq v]
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (vnorm_nonneg u) (vnorm_nonneg v), hsq⟩

lemma vnorm_sub_le {d : ℕ} (u v : Fin d → ℝ) : vnorm (u - v) ≤ vnorm u + vnorm v := by
  have : u - v = u + (fun i => (-1 : ℝ) * v i) := by ext i; simp [sub_eq_add_neg]
  rw [this]
  calc vnorm (u + fun i => (-1 : ℝ) * v i)
      ≤ vnorm u + vnorm (fun i => (-1 : ℝ) * v i) := vnorm_add_le _ _
    _ = vnorm u + vnorm v := by rw [vnorm_smul]; simp

lemma vnorm_sum_le {ι : Type*} {d : ℕ} (s : Finset ι) (f : ι → Fin d → ℝ) :
    vnorm (fun i => ∑ a ∈ s, f a i) ≤ ∑ a ∈ s, vnorm (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [vnorm, vnormSq]
  | @insert a s ha ih =>
    have hfun : (fun i => ∑ b ∈ insert a s, f b i) = f a + (fun i => ∑ b ∈ s, f b i) := by
      ext i; simp [Finset.sum_insert ha]
    rw [hfun, Finset.sum_insert ha]
    exact le_trans (vnorm_add_le _ _) (add_le_add_left ih _)

lemma dot_mulVec_left {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (x : Fin q → ℝ) (y : Fin p → ℝ) :
    dotProduct (A.mulVec x) y = dotProduct x (Aᵀ.mulVec y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; congr 1; ext j; congr 1; ext i; ring

/-- Logistic sigmoid and real `SiLU`. -/
noncomputable def sigmoid (t : ℝ) : ℝ := (1 + Real.exp (-t))⁻¹
noncomputable def silu (t : ℝ) : ℝ := t * sigmoid t
noncomputable def siluDeriv (t : ℝ) : ℝ := sigmoid t * (1 + t * (1 - sigmoid t))

lemma sigmoid_pos (t : ℝ) : 0 < sigmoid t :=
  inv_pos.mpr (by linarith [Real.exp_pos (-t)])

lemma sigmoid_lt_one (t : ℝ) : sigmoid t < 1 := by
  unfold sigmoid; rw [inv_lt_one_iff₀]; right; linarith [Real.exp_pos (-t)]

lemma one_sub_sigmoid (t : ℝ) : 1 - sigmoid t = Real.exp (-t) * sigmoid t := by
  unfold sigmoid
  have h1 : (1 : ℝ) + Real.exp (-t) ≠ 0 := by linarith [Real.exp_pos (-t)]
  field_simp [h1]

lemma hasDerivAt_sigmoid (t : ℝ) : HasDerivAt sigmoid (sigmoid t * (1 - sigmoid t)) t := by
  unfold sigmoid
  have hne : (1 : ℝ) + Real.exp (-t) ≠ 0 := by linarith [Real.exp_pos (-t)]
  have he : HasDerivAt (fun x : ℝ => 1 + Real.exp (-x)) (-Real.exp (-t)) t := by
    simpa using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t) |>.const_add 1
  have hinv := he.inv hne
  refine hinv.congr_deriv ?_
  have h1 := one_sub_sigmoid t; unfold sigmoid at h1
  field_simp [hne]; ring

lemma hasDerivAt_silu (t : ℝ) : HasDerivAt silu (siluDeriv t) t := by
  exact ((hasDerivAt_id t).mul (hasDerivAt_sigmoid t)).congr_deriv
    (by simp only [id_eq, siluDeriv]; ring)

/-- Exact unimodality & bracketed global minimum `t* ∈ (-128/100, -12/10)` of real `SiLU`. -/
theorem silu_unique_global_min :
    ∃ tStar : ℝ,
      -128 / 100 < tStar ∧ tStar < -12 / 10 ∧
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
  have ht_lo : -128 / 100 < tStar := lt_of_le_of_ne ht_mem.1 (by rintro rfl; linarith)
  have ht_hi : tStar < -12 / 10 := lt_of_le_of_ne ht_mem.2 (by rintro rfl; linarith)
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
  refine ⟨tStar, ht_lo, ht_hi, ht_zero, hval, by linarith, hanti, hmono, fun t => ?_⟩
  rcases le_total t tStar with hle | hge
  · exact hanti.antitoneOn hle Set.right_mem_Iic hle
  · exact hmono.monotoneOn Set.left_mem_Ici hge hge

/-- Explicitly computable (oracle-free!) upper bound on `max_{t ∈ [a, b]} |silu t|`.
    Zero slack whenever `[a, b]` lies strictly outside the bracket `[-128/100, -12/10]`. -/
noncomputable def siluIntervalMax (a b : ℝ) : ℝ :=
  if a ≤ -12 / 10 ∧ -128 / 100 ≤ b then
    max |silu a| (max |silu b| (28 / 100))
  else
    max |silu a| |silu b|

lemma siluIntervalMax_nonneg (a b : ℝ) : 0 ≤ siluIntervalMax a b := by
  unfold siluIntervalMax; split_ifs
  · exact le_trans (abs_nonneg _) (le_max_left _ _)
  · exact le_trans (abs_nonneg _) (le_max_left _ _)

/-- Exact interval bound: `∀ t ∈ [a, b], |silu t| ≤ siluIntervalMax a b`. -/
theorem silu_abs_le_intervalMax {a b t : ℝ} (hat : a ≤ t) (htb : t ≤ b) :
    |silu t| ≤ siluIntervalMax a b := by
  obtain ⟨tStar, ht_lo, ht_hi, _, _, hmin_gt, hanti, hmono, hglobal⟩ := silu_unique_global_min
  unfold siluIntervalMax
  by_cases hover : a ≤ -12 / 10 ∧ -128 / 100 ≤ b
  · rw [if_pos hover]
    have hupper : silu t ≤ max (silu a) (silu b) := by
      rcases le_total t tStar with hle | hge
      · exact le_trans (hanti.antitoneOn (le_trans hat hle) hle hat) (le_max_left _ _)
      · exact le_trans (hmono.monotoneOn hge (le_trans hge htb) htb) (le_max_right _ _)
    have hlow : -(max |silu a| (max |silu b| (28 / 100))) ≤ silu t := by
      have hg := hglobal t
      have hm : (28 / 100 : ℝ) ≤ max |silu a| (max |silu b| (28 / 100)) :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
    have hup : silu t ≤ max |silu a| (max |silu b| (28 / 100)) := by
      have h1 : silu a ≤ max |silu a| (max |silu b| (28 / 100)) :=
        le_trans (le_abs_self _) (le_max_left _ _)
      have h2 : silu b ≤ max |silu a| (max |silu b| (28 / 100)) :=
        le_trans (le_abs_self _) (le_trans (le_max_left _ _) (le_max_right _ _))
      linarith [max_le h1 h2]
    exact abs_le.mpr ⟨hlow, hup⟩
  · rw [if_neg hover]
    have hcases : b < -128 / 100 ∨ -12 / 10 < a := by
      by_contra hc; push_neg at hc; exact hover ⟨hc.2, hc.1⟩
    have hbetween : min (silu a) (silu b) ≤ silu t ∧ silu t ≤ max (silu a) (silu b) := by
      rcases hcases with hb | ha
      · have hbt : b ≤ tStar := by linarith
        have htt : t ≤ tStar := by linarith
        have hat' : a ≤ tStar := by linarith
        exact ⟨le_trans (min_le_right _ _) (hanti.antitoneOn htt hbt htb),
               le_trans (hanti.antitoneOn hat' htt hat) (le_max_left _ _)⟩
      · have hat' : tStar ≤ a := by linarith
        have htt : tStar ≤ t := by linarith
        have hbt : tStar ≤ b := by linarith
        exact ⟨le_trans (min_le_left _ _) (hmono.monotoneOn hat' htt hat),
               le_trans (hmono.monotoneOn htt hbt htb) (le_max_right _ _)⟩
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h1 : -(max |silu a| |silu b|) ≤ silu a := by
        linarith [neg_abs_le (silu a), le_max_left |silu a| |silu b|]
      have h2 : -(max |silu a| |silu b|) ≤ silu b := by
        linarith [neg_abs_le (silu b), le_max_right |silu a| |silu b|]
      exact le_trans (le_min h1 h2) hbetween.1
    · have h1 : silu a ≤ max |silu a| |silu b| := le_trans (le_abs_self _) (le_max_left _ _)
      have h2 : silu b ≤ max |silu a| |silu b| := le_trans (le_abs_self _) (le_max_right _ _)
      exact le_trans hbetween.2 (max_le h1 h2)

/-- Monotonicity of `siluIntervalMax` under interval enlargement `[a, b] ⊆ [a', b']`. -/
lemma siluIntervalMax_mono_valid {a b a' b' : ℝ} (hab : a ≤ b) (ha : a' ≤ a) (hb : b ≤ b') :
    siluIntervalMax a b ≤ siluIntervalMax a' b' := by
  have ha_bd : |silu a| ≤ siluIntervalMax a' b' := silu_abs_le_intervalMax ha (le_trans hab hb)
  have hb_bd : |silu b| ≤ siluIntervalMax a' b' := silu_abs_le_intervalMax (le_trans ha hab) hb
  by_cases h1 : a ≤ -12 / 10 ∧ -128 / 100 ≤ b
  · have h2 : a' ≤ -12 / 10 ∧ -128 / 100 ≤ b' := ⟨le_trans ha h1.1, le_trans h1.2 hb⟩
    unfold siluIntervalMax
    rw [if_pos h1, if_pos h2]
    rw [siluIntervalMax, if_pos h2] at ha_bd hb_bd
    exact max_le ha_bd (max_le hb_bd (le_trans (le_max_right _ _) (le_max_right _ _)))
  · unfold siluIntervalMax; rw [if_neg h1]
    exact max_le ha_bd hb_bd

/-! ## Section 2: Exact Orthogonal-Projection Interval Pruning (Neuron- & Tile-Level) -/

/-- Exact Pythagorean orthogonal split for any `Q : Matrix (Fin k) (Fin d) ℝ` with `Q Qᵀ = I_k`. -/
theorem ortho_split_pythagoras {k d : ℕ} (Q : Matrix (Fin k) (Fin d) ℝ)
    (hQ : Q * Qᵀ = 1) (x : Fin d → ℝ) :
    let xPar := Q.mulVec x
    let xPerp := (1 - Qᵀ * Q).mulVec x
    vnormSq xPerp = vnormSq x - vnormSq xPar ∧
    vnorm xPerp = Real.sqrt (vnormSq x - vnormSq xPar) := by
  intro xPar xPerp
  have hP_s : (Qᵀ * Q)ᵀ = Qᵀ * Q := by simp [Matrix.transpose_mul]
  have hP_i : (Qᵀ * Q) * (Qᵀ * Q) = Qᵀ * Q := by
    calc (Qᵀ * Q) * (Qᵀ * Q) = Qᵀ * (Q * Qᵀ) * Q := by simp [Matrix.mul_assoc]
      _ = Qᵀ * Q := by rw [hQ, Matrix.mul_one]
  have hC_s : (1 - Qᵀ * Q)ᵀ = 1 - Qᵀ * Q := by simp [Matrix.transpose_sub, hP_s]
  have hC_i : (1 - Qᵀ * Q) * (1 - Qᵀ * Q) = 1 - Qᵀ * Q := by
    simp [Matrix.sub_mul, Matrix.mul_sub, hP_i]
  have hpar_sq : vnormSq xPar = dotProduct x ((Qᵀ * Q).mulVec x) := by
    calc vnormSq (Q.mulVec x) = dotProduct (Q.mulVec x) (Q.mulVec x) := by
            simp [vnormSq, dotProduct, sq]
      _ = dotProduct x (Qᵀ.mulVec (Q.mulVec x)) := dot_mulVec_left Q x _
      _ = dotProduct x ((Qᵀ * Q).mulVec x) := by rw [Matrix.mulVec_mulVec]
  have hperp_sq : vnormSq xPerp = dotProduct x ((1 - Qᵀ * Q).mulVec x) := by
    calc vnormSq ((1 - Qᵀ * Q).mulVec x)
        = dotProduct ((1 - Qᵀ * Q).mulVec x) ((1 - Qᵀ * Q).mulVec x) := by
            simp [vnormSq, dotProduct, sq]
      _ = dotProduct x ((1 - Qᵀ * Q)ᵀ.mulVec ((1 - Qᵀ * Q).mulVec x)) :=
            dot_mulVec_left (1 - Qᵀ * Q) x _
      _ = dotProduct x (((1 - Qᵀ * Q) * (1 - Qᵀ * Q)).mulVec x) := by
            rw [hC_s, Matrix.mulVec_mulVec]
      _ = dotProduct x ((1 - Qᵀ * Q).mulVec x) := by rw [hC_i]
  have heq : vnormSq xPerp = vnormSq x - vnormSq xPar := by
    rw [hperp_sq, hpar_sq, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    congr 1; simp [vnormSq, dotProduct, sq]
  exact ⟨heq, by rw [← heq]; rfl⟩

/-- Exact dot-product split `gᵀ x = g^∥ᵀ x^∥ + g^⊥ᵀ x^⊥` and Cauchy–Schwarz interval. -/
theorem ortho_dot_interval {k d : ℕ} (Q : Matrix (Fin k) (Fin d) ℝ)
    (hQ : Q * Qᵀ = 1) (g x : Fin d → ℝ) :
    let gPar := Q.mulVec g
    let xPar := Q.mulVec x
    let gPerp := (1 - Qᵀ * Q).mulVec g
    let rPerp := Real.sqrt (vnormSq x - vnormSq xPar)
    dotProduct gPar xPar - vnorm gPerp * rPerp ≤ dotProduct g x ∧
    dotProduct g x ≤ dotProduct gPar xPar + vnorm gPerp * rPerp := by
  intro gPar xPar gPerp rPerp
  have hP_s : (Qᵀ * Q)ᵀ = Qᵀ * Q := by simp [Matrix.transpose_mul]
  have hP_i : (Qᵀ * Q) * (Qᵀ * Q) = Qᵀ * Q := by
    calc (Qᵀ * Q) * (Qᵀ * Q) = Qᵀ * (Q * Qᵀ) * Q := by simp [Matrix.mul_assoc]
      _ = Qᵀ * Q := by rw [hQ, Matrix.mul_one]
  have hC_s : (1 - Qᵀ * Q)ᵀ = 1 - Qᵀ * Q := by simp [Matrix.transpose_sub, hP_s]
  have hC_i : (1 - Qᵀ * Q) * (1 - Qᵀ * Q) = 1 - Qᵀ * Q := by
    simp [Matrix.sub_mul, Matrix.mul_sub, hP_i]
  let xPerp := (1 - Qᵀ * Q).mulVec x
  have hsplit : dotProduct g x = dotProduct gPar xPar + dotProduct gPerp xPerp := by
    have h1 : dotProduct gPar xPar = dotProduct g ((Qᵀ * Q).mulVec x) := by
      calc dotProduct (Q.mulVec g) (Q.mulVec x)
          = dotProduct g (Qᵀ.mulVec (Q.mulVec x)) := dot_mulVec_left Q g _
        _ = dotProduct g ((Qᵀ * Q).mulVec x) := by rw [Matrix.mulVec_mulVec]
    have h2 : dotProduct gPerp xPerp = dotProduct g ((1 - Qᵀ * Q).mulVec x) := by
      calc dotProduct ((1 - Qᵀ * Q).mulVec g) ((1 - Qᵀ * Q).mulVec x)
          = dotProduct g ((1 - Qᵀ * Q)ᵀ.mulVec ((1 - Qᵀ * Q).mulVec x)) :=
              dot_mulVec_left (1 - Qᵀ * Q) g _
        _ = dotProduct g (((1 - Qᵀ * Q) * (1 - Qᵀ * Q)).mulVec x) := by
              rw [hC_s, Matrix.mulVec_mulVec]
        _ = dotProduct g ((1 - Qᵀ * Q).mulVec x) := by rw [hC_i]
    rw [h1, h2, ← dotProduct_add, ← Matrix.add_mulVec,
        show Qᵀ * Q + (1 - Qᵀ * Q) = 1 by abel, Matrix.one_mulVec]
  have hcs := abs_dot_le_vnorm gPerp xPerp
  have hr : vnorm xPerp = rPerp := (ortho_split_pythagoras Q hQ x).2
  rw [hr] at hcs
  have hbd := abs_le.mp hcs
  exact ⟨by linarith, by linarith⟩

/-- Single SwiGLU neuron output vector `silu(gᵀ x) * (uᵀ x) * v`. -/
noncomputable def swigluNeuron {d o : ℕ} (g u : Fin d → ℝ) (v : Fin o → ℝ) (x : Fin d → ℝ) :
    Fin o → ℝ :=
  fun j => silu (dotProduct g x) * dotProduct u x * v j

/-- Exact full SwiGLU layer evaluation over a subset of neuron indices. -/
noncomputable def swigluEvalSet {m d o : ℕ} (g u : Fin m → Fin d → ℝ) (v : Fin m → Fin o → ℝ)
    (s : Finset (Fin m)) (x : Fin d → ℝ) : Fin o → ℝ :=
  fun j => ∑ i ∈ s, swigluNeuron (g i) (u i) (v i) x j

/-- Exact computable upper bound on a single neuron's `ℓ₂` output norm from `(x^∥, ‖x^⊥‖)` only. -/
noncomputable def neuronBound {k d o : ℕ} (Q : Matrix (Fin k) (Fin d) ℝ)
    (g u : Fin d → ℝ) (v : Fin o → ℝ) (xPar : Fin k → ℝ) (rPerp : ℝ) : ℝ :=
  let gc := dotProduct (Q.mulVec g) xPar
  let gr := vnorm ((1 - Qᵀ * Q).mulVec g) * rPerp
  let uc := dotProduct (Q.mulVec u) xPar
  let ur := vnorm ((1 - Qᵀ * Q).mulVec u) * rPerp
  siluIntervalMax (gc - gr) (gc + gr) * max |uc - ur| |uc + ur| * vnorm v

/-- **Exact Per-Neuron Interval Pruning Certificate for SwiGLU (Data-Free, All `x ∈ ℝ^d`):**
    No matter which subset `kept` is retained, the omitted tail error is provably bounded by
    the sum of `neuronBound` over `univ \ kept`, computed strictly without loading `g_i^⊥, u_i^⊥, v_i`. -/
theorem swiglu_neuron_pruning_bound {k m d o : ℕ} (Q : Matrix (Fin k) (Fin d) ℝ)
    (hQ : Q * Qᵀ = 1) (g u : Fin m → Fin d → ℝ) (v : Fin m → Fin o → ℝ)
    (kept : Finset (Fin m)) (x : Fin d → ℝ) :
    let xPar := Q.mulVec x
    let rPerp := Real.sqrt (vnormSq x - vnormSq xPar)
    vnorm (swigluEvalSet g u v Finset.univ x - swigluEvalSet g u v kept x) ≤
      ∑ i ∈ Finset.univ \ kept, neuronBound Q (g i) (u i) (v i) xPar rPerp := by
  intro xPar rPerp
  have hdiff : swigluEvalSet g u v Finset.univ x - swigluEvalSet g u v kept x =
      fun j => ∑ i ∈ Finset.univ \ kept, swigluNeuron (g i) (u i) (v i) x j := by
    ext j
    simp only [Pi.sub_apply, swigluEvalSet]
    have hs := Finset.sum_sdiff (Finset.subset_univ kept)
      (f := fun i => swigluNeuron (g i) (u i) (v i) x j)
    linarith
  rw [hdiff]
  refine le_trans (vnorm_sum_le _ _) (Finset.sum_le_sum fun i _ => ?_)
  have hg := ortho_dot_interval Q hQ (g i) x
  have hu := ortho_dot_interval Q hQ (u i) x
  have hs := silu_abs_le_intervalMax hg.1 hg.2
  have hu_abs : |dotProduct (u i) x| ≤
      max |dotProduct (Q.mulVec (u i)) xPar - vnorm ((1 - Qᵀ * Q).mulVec (u i)) * rPerp|
          |dotProduct (Q.mulVec (u i)) xPar + vnorm ((1 - Qᵀ * Q).mulVec (u i)) * rPerp| := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h1 := neg_abs_le (dotProduct (Q.mulVec (u i)) xPar - vnorm ((1 - Qᵀ * Q).mulVec (u i)) * rPerp)
      linarith [hu.1, le_max_left
        |dotProduct (Q.mulVec (u i)) xPar - vnorm ((1 - Qᵀ * Q).mulVec (u i)) * rPerp|
        |dotProduct (Q.mulVec (u i)) xPar + vnorm ((1 - Qᵀ * Q).mulVec (u i)) * rPerp|]
    · have h2 := le_abs_self (dotProduct (Q.mulVec (u i)) xPar + vnorm ((1 - Qᵀ * Q).mulVec (u i)) * rPerp)
      linarith [hu.2, le_max_right
        |dotProduct (Q.mulVec (u i)) xPar - vnorm ((1 - Qᵀ * Q).mulVec (u i)) * rPerp|
        |dotProduct (Q.mulVec (u i)) xPar + vnorm ((1 - Qᵀ * Q).mulVec (u i)) * rPerp|]
  rw [show swigluNeuron (g i) (u i) (v i) x =
      fun j => (silu (dotProduct (g i) x) * dotProduct (u i) x) * v i j from rfl,
      vnorm_smul, abs_mul]
  unfold neuronBound
  refine mul_le_mul_of_nonneg_right ?_ (vnorm_nonneg _)
  exact mul_le_mul hs hu_abs (abs_nonneg _) (siluIntervalMax_nonneg _ _)

/-- Fixed tile summary descriptor (computed once offline from weights alone, zero data). -/
structure SwigluTile (k : ℕ) where
  gBar : Fin k → ℝ
  uBar : Fin k → ℝ
  radG : ℝ
  radU : ℝ
  perpG : ℝ
  perpU : ℝ
  vNormSum : ℝ

/-- Tile membership validity predicate (purely geometric, independent of any query `x`). -/
def TileValid {k m d o : ℕ} (Q : Matrix (Fin k) (Fin d) ℝ)
    (g u : Fin m → Fin d → ℝ) (v : Fin m → Fin o → ℝ)
    (idx : Finset (Fin m)) (T : SwigluTile k) : Prop :=
  0 ≤ T.radG ∧ 0 ≤ T.radU ∧ 0 ≤ T.perpG ∧ 0 ≤ T.perpU ∧
  (∀ i ∈ idx, vnorm (Q.mulVec (g i) - T.gBar) ≤ T.radG) ∧
  (∀ i ∈ idx, vnorm (Q.mulVec (u i) - T.uBar) ≤ T.radU) ∧
  (∀ i ∈ idx, vnorm ((1 - Qᵀ * Q).mulVec (g i)) ≤ T.perpG) ∧
  (∀ i ∈ idx, vnorm ((1 - Qᵀ * Q).mulVec (u i)) ≤ T.perpU) ∧
  ∑ i ∈ idx, vnorm (v i) ≤ T.vNormSum

/-- O(1) tile-level certified upper bound evaluated strictly from `(x^∥, ‖x^⊥‖)` and tile header. -/
noncomputable def tileBound {k : ℕ} (T : SwigluTile k) (xPar : Fin k → ℝ) (rPerp : ℝ) : ℝ :=
  let nx := vnorm xPar
  let gc := dotProduct T.gBar xPar
  let gr := T.radG * nx + T.perpG * rPerp
  let uc := dotProduct T.uBar xPar
  let ur := T.radU * nx + T.perpU * rPerp
  siluIntervalMax (gc - gr) (gc + gr) * (|uc| + ur) * T.vNormSum

/-- **Exact Tile-Level Pruning Certificate (O(M) tiles instead of O(m) neurons!):**
    For every valid tile `T` covering neuron set `idx`, and every query `x ∈ ℝ^d`,
    `‖∑_{i ∈ idx} neuron_i(x)‖₂ ≤ tileBound T x^∥ ‖x^⊥‖`. -/
theorem swiglu_tile_bound_valid {k m d o : ℕ} (Q : Matrix (Fin k) (Fin d) ℝ)
    (hQ : Q * Qᵀ = 1) (g u : Fin m → Fin d → ℝ) (v : Fin m → Fin o → ℝ)
    (idx : Finset (Fin m)) (T : SwigluTile k) (hT : TileValid Q g u v idx T)
    (x : Fin d → ℝ) :
    let xPar := Q.mulVec x
    let rPerp := Real.sqrt (vnormSq x - vnormSq xPar)
    vnorm (swigluEvalSet g u v idx x) ≤ tileBound T xPar rPerp := by
  intro xPar rPerp
  obtain ⟨hradG, hradU, hperpG, hperpU, hgR, huR, hgP, huP, hvSum⟩ := hT
  have hr_nn : 0 ≤ rPerp := Real.sqrt_nonneg _
  have hnx_nn : 0 ≤ vnorm xPar := vnorm_nonneg _
  have hgr_nn : 0 ≤ T.radG * vnorm xPar + T.perpG * rPerp := by positivity
  have hur_nn : 0 ≤ T.radU * vnorm xPar + T.perpU * rPerp := by positivity
  have hstep : ∀ i ∈ idx, vnorm (swigluNeuron (g i) (u i) (v i) x) ≤
      siluIntervalMax (dotProduct T.gBar xPar - (T.radG * vnorm xPar + T.perpG * rPerp))
        (dotProduct T.gBar xPar + (T.radG * vnorm xPar + T.perpG * rPerp)) *
      (|dotProduct T.uBar xPar| + (T.radU * vnorm xPar + T.perpU * rPerp)) * vnorm (v i) := by
    intro i hi
    have hg := ortho_dot_interval Q hQ (g i) x
    have hu := ortho_dot_interval Q hQ (u i) x
    have hdg : |dotProduct (Q.mulVec (g i)) xPar - dotProduct T.gBar xPar| ≤ T.radG * vnorm xPar := by
      rw [← sub_dotProduct]
      exact le_trans (abs_dot_le_vnorm _ _) (mul_le_mul_of_nonneg_right (hgR i hi) hnx_nn)
    have hdu : |dotProduct (Q.mulVec (u i)) xPar - dotProduct T.uBar xPar| ≤ T.radU * vnorm xPar := by
      rw [← sub_dotProduct]
      exact le_trans (abs_dot_le_vnorm _ _) (mul_le_mul_of_nonneg_right (huR i hi) hnx_nn)
    have hpg : vnorm ((1 - Qᵀ * Q).mulVec (g i)) * rPerp ≤ T.perpG * rPerp :=
      mul_le_mul_of_nonneg_right (hgP i hi) hr_nn
    have hpu : vnorm ((1 - Qᵀ * Q).mulVec (u i)) * rPerp ≤ T.perpU * rPerp :=
      mul_le_mul_of_nonneg_right (huP i hi) hr_nn
    have hgb := abs_le.mp hdg
    have hub := abs_le.mp hdu
    have hs := silu_abs_le_intervalMax
      (a := dotProduct T.gBar xPar - (T.radG * vnorm xPar + T.perpG * rPerp))
      (b := dotProduct T.gBar xPar + (T.radG * vnorm xPar + T.perpG * rPerp))
      (t := dotProduct (g i) x)
      (by linarith [hg.1, hgb.1, hpg]) (by linarith [hg.2, hgb.2, hpg])
    have hu_abs : |dotProduct (u i) x| ≤
        |dotProduct T.uBar xPar| + (T.radU * vnorm xPar + T.perpU * rPerp) := by
      have htri : |dotProduct (u i) x - dotProduct T.uBar xPar| ≤
          T.radU * vnorm xPar + T.perpU * rPerp :=
        abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hadd := abs_add_le (dotProduct (u i) x - dotProduct T.uBar xPar) (dotProduct T.uBar xPar)
      have heq : (dotProduct (u i) x - dotProduct T.uBar xPar) + dotProduct T.uBar xPar =
          dotProduct (u i) x := by ring
      rw [heq] at hadd; linarith
    rw [show swigluNeuron (g i) (u i) (v i) x =
        fun j => (silu (dotProduct (g i) x) * dotProduct (u i) x) * v i j from rfl,
        vnorm_smul, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (vnorm_nonneg _)
    exact mul_le_mul hs hu_abs (abs_nonneg _) (siluIntervalMax_nonneg _ _)
  calc vnorm (swigluEvalSet g u v idx x)
      ≤ ∑ i ∈ idx, vnorm (swigluNeuron (g i) (u i) (v i) x) := vnorm_sum_le _ _
    _ ≤ ∑ i ∈ idx, siluIntervalMax
          (dotProduct T.gBar xPar - (T.radG * vnorm xPar + T.perpG * rPerp))
          (dotProduct T.gBar xPar + (T.radG * vnorm xPar + T.perpG * rPerp)) *
          (|dotProduct T.uBar xPar| + (T.radU * vnorm xPar + T.perpU * rPerp)) * vnorm (v i) :=
          Finset.sum_le_sum hstep
    _ = siluIntervalMax
          (dotProduct T.gBar xPar - (T.radG * vnorm xPar + T.perpG * rPerp))
          (dotProduct T.gBar xPar + (T.radG * vnorm xPar + T.perpG * rPerp)) *
          (|dotProduct T.uBar xPar| + (T.radU * vnorm xPar + T.perpU * rPerp)) *
          (∑ i ∈ idx, vnorm (v i)) := by rw [← Finset.mul_sum]
    _ ≤ tileBound T xPar rPerp := by
          unfold tileBound
          exact mul_le_mul_of_nonneg_left hvSum
            (mul_nonneg (siluIntervalMax_nonneg _ _) (by linarith [abs_nonneg (dotProduct T.uBar xPar)]))

/-- **Exact Partitioned Tile-Pruning Guarantee (Global across all `x ∈ ℝ^d`):** -/
theorem swiglu_partition_tile_pruning {k m d o M : ℕ} (Q : Matrix (Fin k) (Fin d) ℝ)
    (hQ : Q * Qᵀ = 1) (g u : Fin m → Fin d → ℝ) (v : Fin m → Fin o → ℝ)
    (part : Fin M → Finset (Fin m)) (T : Fin M → SwigluTile k)
    (hvalid : ∀ t, TileValid Q g u v (part t) (T t))
    (hdisj : ∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (part t₁) (part t₂))
    (hcov : Finset.univ.biUnion part = Finset.univ)
    (keptTiles : Finset (Fin M)) (x : Fin d → ℝ) :
    let xPar := Q.mulVec x
    let rPerp := Real.sqrt (vnormSq x - vnormSq xPar)
    vnorm (swigluEvalSet g u v Finset.univ x -
      swigluEvalSet g u v (keptTiles.biUnion part) x) ≤
      ∑ t ∈ Finset.univ \ keptTiles, tileBound (T t) xPar rPerp := by
  intro xPar rPerp
  have hdiff : swigluEvalSet g u v Finset.univ x -
      swigluEvalSet g u v (keptTiles.biUnion part) x =
      fun j => ∑ t ∈ Finset.univ \ keptTiles, swigluEvalSet g u v (part t) x j := by
    ext j
    simp only [Pi.sub_apply, swigluEvalSet]
    have h1 : ∑ i : Fin m, swigluNeuron (g i) (u i) (v i) x j =
        ∑ t : Fin M, ∑ i ∈ part t, swigluNeuron (g i) (u i) (v i) x j := by
      rw [← hcov]
      exact Finset.sum_biUnion fun t₁ _ t₂ _ hne => hdisj t₁ t₂ hne
    have h2 : ∑ i ∈ keptTiles.biUnion part, swigluNeuron (g i) (u i) (v i) x j =
        ∑ t ∈ keptTiles, ∑ i ∈ part t, swigluNeuron (g i) (u i) (v i) x j :=
      Finset.sum_biUnion fun t₁ _ t₂ _ hne => hdisj t₁ t₂ hne
    rw [h1, h2, ← Finset.sum_sdiff (Finset.subset_univ keptTiles)]
    ring
  rw [hdiff]
  exact le_trans (vnorm_sum_le _ _)
    (Finset.sum_le_sum fun t _ => swiglu_tile_bound_valid Q hQ g u v (part t) (T t) (hvalid t) x)

/-! ## Section 3: Exact Spherical-Cone `lm_head` Branch-and-Bound & Softmax Reverse-KL -/

/-- Purely algebraic spherical-cone cosine upper bound (zero inverse trig!). -/
noncomputable def coneCosUB (α cθ sθ : ℝ) : ℝ :=
  if cθ ≤ α then 1 else α * cθ + Real.sqrt (1 - α ^ 2) * sθ

/-- **Exact Spherical Triangle Inequality (Algebraic Proof, All Unit Vectors in `ℝ^d`):**
    If `‖e‖ = ‖μ‖ = ‖h‖ = 1`, `cθ² + sθ² = 1`, `0 ≤ sθ`, and `cθ ≤ e · μ`, then
    `e · h ≤ coneCosUB (h · μ) cθ sθ`. -/
theorem spherical_cone_dot_le {d : ℕ} (e μ h : Fin d → ℝ) (cθ sθ : ℝ)
    (he : vnormSq e = 1) (hμ : vnormSq μ = 1) (hh : vnormSq h = 1)
    (hcs : cθ ^ 2 + sθ ^ 2 = 1) (hsθ : 0 ≤ sθ) (hcone : cθ ≤ dotProduct e μ) :
    dotProduct e h ≤ coneCosUB (dotProduct h μ) cθ sθ := by
  let a := dotProduct e μ
  let α := dotProduct h μ
  unfold coneCosUB
  by_cases hca : cθ ≤ α
  · rw [if_pos hca]
    have hbd := abs_dot_le_vnorm e h
    have he1 : vnorm e = 1 := by simp [vnorm, he]
    have hh1 : vnorm h = 1 := by simp [vnorm, hh]
    rw [he1, hh1, mul_one] at hbd
    exact le_trans (le_abs_self _) hbd
  · rw [if_neg hca]
    push_neg at hca
    -- Decompose `e = a μ + e⊥`, `h = α μ + h⊥`.
    let eP : Fin d → ℝ := fun i => e i - a * μ i
    let hP : Fin d → ℝ := fun i => h i - α * μ i
    have heP_sq : vnormSq eP = 1 - a ^ 2 := by
      simp only [vnormSq, eP]
      have : ∀ i, (e i - a * μ i) ^ 2 = (e i) ^ 2 - 2 * a * (e i * μ i) + a ^ 2 * (μ i) ^ 2 :=
        fun _ => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change vnormSq e - 2 * a * dotProduct e μ + a ^ 2 * vnormSq μ = 1 - a ^ 2
      rw [he, hμ]; ring
    have hhP_sq : vnormSq hP = 1 - α ^ 2 := by
      simp only [vnormSq, hP]
      have : ∀ i, (h i - α * μ i) ^ 2 = (h i) ^ 2 - 2 * α * (h i * μ i) + α ^ 2 * (μ i) ^ 2 :=
        fun _ => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change vnormSq h - 2 * α * dotProduct h μ + α ^ 2 * vnormSq μ = 1 - α ^ 2
      rw [hh, hμ]; ring
    have hdot_split : dotProduct e h = a * α + dotProduct eP hP := by
      simp only [dotProduct, eP, hP]
      have : ∀ i, (e i - a * μ i) * (h i - α * μ i) =
          e i * h i - a * (h i * μ i) - α * (e i * μ i) + a * α * (μ i) ^ 2 :=
        fun _ => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change dotProduct e h = a * α + (dotProduct e h - a * dotProduct h μ -
        α * dotProduct e μ + a * α * vnormSq μ)
      rw [hμ]; ring
    let sa := Real.sqrt (1 - a ^ 2)
    let sα := Real.sqrt (1 - α ^ 2)
    have h1a : 0 ≤ 1 - a ^ 2 := by rw [← heP_sq]; exact vnormSq_nonneg eP
    have h1α : 0 ≤ 1 - α ^ 2 := by rw [← hhP_sq]; exact vnormSq_nonneg hP
    have hcs_perp : dotProduct eP hP ≤ sa * sα := by
      have := le_trans (le_abs_self _) (abs_dot_le_vnorm eP hP)
      simpa [vnorm, heP_sq, hhP_sq, sa, sα] using this
    -- Elementary algebraic proof that `a * α + sa * sα ≤ cθ * α + sθ * sα` when `α < cθ ≤ a`.
    have hsa_nn : 0 ≤ sa := Real.sqrt_nonneg _
    have hsα_nn : 0 ≤ sα := Real.sqrt_nonneg _
    have hsa_sq : sa ^ 2 = 1 - a ^ 2 := Real.sq_sqrt h1a
    have hsα_sq : sα ^ 2 = 1 - α ^ 2 := Real.sq_sqrt h1α
    have hsθ_sq : sθ ^ 2 = 1 - cθ ^ 2 := by linarith only [hcs]
    have ha_le1 : a ≤ 1 := by
      have : a ^ 2 ≤ 1 := by linarith only [h1a]
      exact (abs_le.mp (by rw [← sq_le_one_iff_abs_le_one]; exact this)).2
    have hstep : a * α + sa * sα ≤ cθ * α + sθ * sα := by
      have hpos_det : ∀ x sx : ℝ, 0 ≤ sx → x ^ 2 + sx ^ 2 = 1 → α ≤ x →
          0 ≤ x * sα - sx * α := by
        intro x sx hsx hx hαx
        by_cases hα0 : 0 ≤ α
        · have hx0 : 0 ≤ x := le_trans hα0 hαx
          have hsq : (sx * α) ^ 2 ≤ (x * sα) ^ 2 := by
            have hdiff : (x * sα) ^ 2 - (sx * α) ^ 2 = (x - α) * (x + α) := by
              calc (x * sα) ^ 2 - (sx * α) ^ 2
                  = x ^ 2 * sα ^ 2 - sx ^ 2 * α ^ 2 := by ring
                _ = x ^ 2 * (1 - α ^ 2) - (1 - x ^ 2) * α ^ 2 := by
                      rw [hsα_sq, show sx ^ 2 = 1 - x ^ 2 by linarith only [hx]]
                _ = (x - α) * (x + α) := by ring
            linarith only [hdiff, mul_nonneg (sub_nonneg.mpr hαx) (add_nonneg hx0 hα0)]
          have h1 : 0 ≤ x * sα := mul_nonneg hx0 hsα_nn
          have h2 : 0 ≤ sx * α := mul_nonneg hsx hα0
          nlinarith only [hsq, h1, h2]
        · push_neg at hα0
          by_cases hx0 : 0 ≤ x
          · have h1 : 0 ≤ x * sα := mul_nonneg hx0 hsα_nn
            have h2 : sx * α ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hsx hα0.le
            linarith only [h1, h2]
          · push_neg at hx0
            have hsq : (x * sα) ^ 2 ≤ (sx * α) ^ 2 := by
              have hdiff : (sx * α) ^ 2 - (x * sα) ^ 2 = (x - α) * (-(x + α)) := by
                calc (sx * α) ^ 2 - (x * sα) ^ 2
                    = sx ^ 2 * α ^ 2 - x ^ 2 * sα ^ 2 := by ring
                  _ = (1 - x ^ 2) * α ^ 2 - x ^ 2 * (1 - α ^ 2) := by
                        rw [hsα_sq, show sx ^ 2 = 1 - x ^ 2 by linarith only [hx]]
                  _ = (x - α) * (-(x + α)) := by ring
              linarith only [hdiff, mul_nonneg (sub_nonneg.mpr hαx) (show 0 ≤ -(x + α) by linarith only [hα0, hx0])]
            have h1 : x * sα ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx0.le hsα_nn
            have h2 : sx * α ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hsx hα0.le
            nlinarith only [hsq, h1, h2]
      have hd1 : 0 ≤ a * sα - sa * α := hpos_det a sa hsa_nn (by linarith only [hsa_sq]) (le_trans hca.le hcone)
      have hd2 : 0 ≤ cθ * sα - sθ * α := hpos_det cθ sθ hsθ hcs hca.le
      have hα_ge_m1 : -1 ≤ α := by
        have hsq : α ^ 2 ≤ 1 := by linarith only [h1α]
        exact (abs_le.mp (by rw [← sq_le_one_iff_abs_le_one]; exact hsq)).1
      by_cases hden : sθ + sa = 0
      · have hsθ0 : sθ = 0 := by linarith only [hden, hsθ, hsa_nn]
        have hsa0 : sa = 0 := by linarith only [hden, hsθ, hsa_nn]
        have ha1 : a = 1 ∨ a = -1 := sq_eq_one_iff.mp (by nlinarith only [hsa0, hsa_sq])
        have hc1 : cθ = 1 ∨ cθ = -1 := sq_eq_one_iff.mp (by nlinarith only [hsθ0, hsθ_sq])
        rcases ha1 with ha | ha <;> rcases hc1 with hc | hc
        · rw [ha, hc, hsθ0, hsa0]
        · rw [ha, hc, hsθ0, hsa0]; linarith only [hca, hcone, ha, hc, hα_ge_m1]
        · linarith only [hcone, ha, hc]
        · rw [ha, hc, hsθ0, hsa0]
      · have hden_pos : 0 < sθ + sa := lt_of_le_of_ne (by linarith only [hsθ, hsa_nn]) (Ne.symm hden)
        have hfac : (sθ + sa) * ((cθ * α + sθ * sα) - (a * α + sa * sα)) =
            (a - cθ) * ((a * sα - sa * α) + (cθ * sα - sθ * α)) := by
          have : sθ ^ 2 - sa ^ 2 = a ^ 2 - cθ ^ 2 := by linarith only [hsθ_sq, hsa_sq]
          calc (sθ + sa) * ((cθ * α + sθ * sα) - (a * α + sa * sα))
              = (sθ ^ 2 - sa ^ 2) * sα - (sθ + sa) * (a - cθ) * α := by ring
            _ = (a ^ 2 - cθ ^ 2) * sα - (sθ + sa) * (a - cθ) * α := by rw [this]
            _ = (a - cθ) * ((a * sα - sa * α) + (cθ * sα - sθ * α)) := by ring
        have hrhs_nn : 0 ≤ (a - cθ) * ((a * sα - sa * α) + (cθ * sα - sθ * α)) :=
          mul_nonneg (sub_nonneg.mpr hcone) (add_nonneg hd1 hd2)
        have hgap_nn : 0 ≤ (cθ * α + sθ * sα) - (a * α + sa * sα) := by
          by_contra hg; push_neg at hg
          have : (sθ + sa) * ((cθ * α + sθ * sα) - (a * α + sa * sα)) < 0 :=
            mul_neg_of_pos_of_neg hden_pos hg
          linarith only [this, hfac, hrhs_nn]
        linarith only [hgap_nn]
    linarith

/-- Norm-aware spherical-cone logit upper bound (handles negative cosines using `rMin`!). -/
noncomputable def coneLogitUB {d : ℕ} (h μ : Fin d → ℝ) (cθ sθ rMin rMax : ℝ) : ℝ :=
  let nh := vnorm h
  let u := if nh = 0 then 0 else coneCosUB (dotProduct h μ / nh) cθ sθ
  nh * (if 0 ≤ u then rMax * u else rMin * u)

/-- Fixed spherical-cone cluster record for a vocabulary subset `tokens`. -/
structure VocabCone (d : ℕ) where
  μ : Fin d → ℝ
  cθ : ℝ
  sθ : ℝ
  rMin : ℝ
  rMax : ℝ

def ConeValid {d V : ℕ} (E : Fin V → Fin d → ℝ) (tokens : Finset (Fin V))
    (C : VocabCone d) : Prop :=
  vnormSq C.μ = 1 ∧ C.cθ ^ 2 + C.sθ ^ 2 = 1 ∧ 0 ≤ C.sθ ∧ 0 ≤ C.rMin ∧ C.rMin ≤ C.rMax ∧
  ∀ v ∈ tokens,
    let r := vnorm (E v)
    C.rMin ≤ r ∧ r ≤ C.rMax ∧ (r = 0 ∨ C.cθ ≤ dotProduct (fun i => E v i / r) C.μ)

/-- **Exact Norm-Aware Cone Logit Bound:** for every token `v ∈ tokens` and every `h ∈ ℝ^d`,
    `E_v · h ≤ coneLogitUB h C.μ C.cθ C.sθ C.rMin C.rMax`. -/
theorem cone_logit_le {d V : ℕ} (E : Fin V → Fin d → ℝ) (tokens : Finset (Fin V))
    (C : VocabCone d) (hC : ConeValid E tokens C) {v : Fin V} (hv : v ∈ tokens)
    (h : Fin d → ℝ) :
    dotProduct (E v) h ≤ coneLogitUB h C.μ C.cθ C.sθ C.rMin C.rMax := by
  obtain ⟨hμ, hcs, hsθ, hr0, hrm, htok⟩ := hC
  obtain ⟨hlo, hhi, hang⟩ := htok v hv
  unfold coneLogitUB
  by_cases hnh : vnorm h = 0
  · have hh0 : h = 0 := by
      ext i
      have hs : vnormSq h = 0 := by rw [← vnorm_sq, hnh]; ring
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
        hs i (Finset.mem_univ i))
    simp [hnh, hh0, show vnorm (0 : Fin d → ℝ) = 0 by simp [vnorm, vnormSq]]
  · have hnh_pos : 0 < vnorm h := lt_of_le_of_ne (vnorm_nonneg h) (Ne.symm hnh)
    simp only [hnh, ↓reduceIte]
    by_cases hr0_case : vnorm (E v) = 0
    · have hEv0 : E v = 0 := by
        ext i
        have hs : vnormSq (E v) = 0 := by rw [← vnorm_sq, hr0_case]; ring
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
          hs i (Finset.mem_univ i))
      rw [hEv0, zero_dotProduct]
      have hrMin0 : C.rMin = 0 := le_antisymm (by linarith only [hlo, hr0_case]) hr0
      split_ifs with hu
      · exact mul_nonneg hnh_pos.le (mul_nonneg (le_trans hr0 hrm) hu)
      · rw [hrMin0, zero_mul, mul_zero]
    · have hr_pos : 0 < vnorm (E v) := lt_of_le_of_ne (vnorm_nonneg _) (Ne.symm hr0_case)
      have hcone' : C.cθ ≤ dotProduct (fun i => E v i / vnorm (E v)) C.μ :=
        hang.resolve_left hr_pos.ne'
      let eh : Fin d → ℝ := fun i => E v i / vnorm (E v)
      let hh : Fin d → ℝ := fun i => h i / vnorm h
      have heh_sq : vnormSq eh = 1 := by
        simp only [vnormSq, eh, div_pow, ← Finset.sum_div]
        change vnormSq (E v) / (vnorm (E v)) ^ 2 = 1
        rw [vnorm_sq]; exact div_self (by intro hz; exact hr_pos.ne' (by simp [vnorm, hz]))
      have hhh_sq : vnormSq hh = 1 := by
        simp only [vnormSq, hh, div_pow, ← Finset.sum_div]
        change vnormSq h / (vnorm h) ^ 2 = 1
        rw [vnorm_sq]; exact div_self (by intro hz; exact hnh_pos.ne' (by simp [vnorm, hz]))
      have hα_eq : dotProduct hh C.μ = dotProduct h C.μ / vnorm h := by
        simp only [dotProduct, hh, div_mul_eq_mul_div, Finset.sum_div]
      have hdot_le := spherical_cone_dot_le eh C.μ hh C.cθ C.sθ heh_sq hμ hhh_sq hcs hsθ hcone'
      rw [hα_eq] at hdot_le
      have hscale : dotProduct (E v) h = vnorm h * (vnorm (E v) * dotProduct eh hh) := by
        simp only [dotProduct, eh, hh, Finset.mul_sum]
        congr 1; ext i; field_simp [hr_pos.ne', hnh_pos.ne']; ring
      rw [hscale]
      refine mul_le_mul_of_nonneg_left ?_ hnh_pos.le
      split_ifs with hu
      · exact le_trans (mul_le_mul_of_nonneg_left hdot_le hr_pos.le)
          (mul_le_mul_of_nonneg_right hhi hu)
      · push_neg at hu
        exact le_trans (mul_le_mul_of_nonneg_left hdot_le hr_pos.le)
          (mul_le_mul_of_nonpos_right hlo hu.le)

/-- **Exact Argmax Certification Theorem for `lm_head`:**
    Once the best visited token `vStar` beats `coneLogitUB` of every unexpanded cluster,
    `vStar` is mathematically proven to be the exact global greedy argmax over the entire vocab! -/
theorem cone_argmax_certified {d V M : ℕ} (E : Fin V → Fin d → ℝ)
    (clusters : Fin M → Finset (Fin V)) (C : Fin M → VocabCone d)
    (hvalid : ∀ c, ConeValid E (clusters c) (C c))
    (hcov : Finset.univ.biUnion clusters = Finset.univ)
    (expanded : Finset (Fin M)) (h : Fin d → ℝ) (vStar : Fin V)
    (hvis : ∀ c ∈ expanded, ∀ v ∈ clusters c, dotProduct (E v) h ≤ dotProduct (E vStar) h)
    (hprune : ∀ c ∈ Finset.univ \ expanded,
      coneLogitUB h (C c).μ (C c).cθ (C c).sθ (C c).rMin (C c).rMax ≤ dotProduct (E vStar) h) :
    ∀ v : Fin V, dotProduct (E v) h ≤ dotProduct (E vStar) h := by
  intro v
  have hv_mem : v ∈ Finset.univ.biUnion clusters := by rw [hcov]; exact Finset.mem_univ v
  obtain ⟨c, _, hvc⟩ := Finset.mem_biUnion.mp hv_mem
  by_cases hc : c ∈ expanded
  · exact hvis c hc v hvc
  · exact le_trans (cone_logit_le E (clusters c) (C c) (hvalid c) hvc h)
      (hprune c (Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩))

/-- **Exact Softmax Tail Mass, Total Variation, and Reverse-KL Certification:**
    If unexpanded clusters `univ \ expanded` have total upper-bounded mass `≤ δ`, then the
    truncated softmax `p̂` (supported strictly on `vis`) satisfies:
    1. `Z_full - Z_vis ≤ δ`;
    2. `TV(p, p̂) = (1/2) ∑_v |p_v - p̂_v| ≤ δ / (Z_vis + δ)`;
    3. `KL(p̂ ‖ p) = log(Z_full / Z_vis) ≤ δ / Z_vis`. -/
theorem cone_softmax_tail_tv_kl {d V M : ℕ} (E : Fin V → Fin d → ℝ)
    (clusters : Fin M → Finset (Fin V)) (C : Fin M → VocabCone d)
    (hvalid : ∀ c, ConeValid E (clusters c) (C c))
    (hdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (clusters c₁) (clusters c₂))
    (hcov : Finset.univ.biUnion clusters = Finset.univ)
    (expanded : Finset (Fin M)) (h : Fin d → ℝ) (shift : ℝ)
    (hvis_ne : (expanded.biUnion clusters).Nonempty) :
    let vis := expanded.biUnion clusters
    let w : Fin V → ℝ := fun v => Real.exp (dotProduct (E v) h - shift)
    let Zvis : ℝ := ∑ v ∈ vis, w v
    let Zfull : ℝ := ∑ v : Fin V, w v
    let δ : ℝ := ∑ c ∈ Finset.univ \ expanded,
      (clusters c).card * Real.exp (coneLogitUB h (C c).μ (C c).cθ (C c).sθ (C c).rMin (C c).rMax - shift)
    let pHat : Fin V → ℝ := fun v => if v ∈ vis then w v / Zvis else 0
    let pFull : Fin V → ℝ := fun v => w v / Zfull
    0 < Zvis ∧ Zvis ≤ Zfull ∧
    Zfull - Zvis ≤ δ ∧
    (1 / 2 : ℝ) * ∑ v : Fin V, |pFull v - pHat v| ≤ δ / (Zvis + δ) ∧
    ∑ v ∈ vis, pHat v * Real.log (pHat v / pFull v) = Real.log (Zfull / Zvis) ∧
    ∑ v ∈ vis, pHat v * Real.log (pHat v / pFull v) ≤ δ / Zvis := by
  intro vis w Zvis Zfull δ pHat pFull
  have hw_pos : ∀ v, 0 < w v := fun _ => Real.exp_pos _
  have hZvis_pos : 0 < Zvis := Finset.sum_pos (fun v _ => hw_pos v) hvis_ne
  have hZfull_pos : 0 < Zfull :=
    Finset.sum_pos (fun v _ => hw_pos v) (hvis_ne.mono (Finset.subset_univ vis))
  have htail_eq : Zfull - Zvis = ∑ v ∈ Finset.univ \ vis, w v := by
    have := Finset.sum_sdiff (Finset.subset_univ vis) (f := w)
    linarith
  have htail_nn : 0 ≤ Zfull - Zvis := by
    rw [htail_eq]; exact Finset.sum_nonneg fun v _ => (hw_pos v).le
  have hZle : Zvis ≤ Zfull := by linarith
  have htail_le : Zfull - Zvis ≤ δ := by
    have hdiff_set : Finset.univ \ vis = (Finset.univ \ expanded).biUnion clusters := by
      ext v; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, vis]
      constructor
      · intro hnv
        have hv_mem : v ∈ Finset.univ.biUnion clusters := by rw [hcov]; exact Finset.mem_univ v
        obtain ⟨c, _, hvc⟩ := Finset.mem_biUnion.mp hv_mem
        exact ⟨c, fun hc => hnv ⟨c, hc, hvc⟩, hvc⟩
      · rintro ⟨c, hnc, hvc⟩ ⟨c', hc', hvc'⟩
        by_cases heq : c = c'
        · exact hnc (heq ▸ hc')
        · exact Finset.disjoint_left.mp (hdisj c c' heq) hvc hvc'
    rw [htail_eq, hdiff_set, Finset.sum_biUnion fun c₁ _ c₂ _ hne => hdisj c₁ c₂ hne]
    refine Finset.sum_le_sum fun c _ => ?_
    calc ∑ v ∈ clusters c, w v
        ≤ ∑ _v ∈ clusters c,
            Real.exp (coneLogitUB h (C c).μ (C c).cθ (C c).sθ (C c).rMin (C c).rMax - shift) :=
            Finset.sum_le_sum fun v hv => Real.exp_le_exp.mpr
              (by linarith [cone_logit_le E (clusters c) (C c) (hvalid c) hv h])
      _ = (clusters c).card *
            Real.exp (coneLogitUB h (C c).μ (C c).cθ (C c).sθ (C c).rMin (C c).rMax - shift) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have htv_eq : (1 / 2 : ℝ) * ∑ v : Fin V, |pFull v - pHat v| = (Zfull - Zvis) / Zfull := by
    have hsplit : ∑ v : Fin V, |pFull v - pHat v| =
        ∑ v ∈ Finset.univ \ vis, |pFull v - pHat v| + ∑ v ∈ vis, |pFull v - pHat v| :=
      (Finset.sum_sdiff (Finset.subset_univ vis)).symm
    rw [hsplit]
    have h_in : ∑ v ∈ vis, |pFull v - pHat v| = (Zfull - Zvis) / Zfull := by
      have hterm : ∀ v ∈ vis, |pFull v - pHat v| = w v * ((Zfull - Zvis) / (Zvis * Zfull)) := by
        intro v hv
        simp only [pFull, pHat, hv, ↓reduceIte]
        have heq : w v / Zfull - w v / Zvis = -(w v * ((Zfull - Zvis) / (Zvis * Zfull))) := by
          field_simp [hZvis_pos.ne', hZfull_pos.ne']; ring
        rw [heq, abs_neg, abs_of_nonneg (mul_nonneg (hw_pos v).le
          (div_nonneg htail_nn (mul_pos hZvis_pos hZfull_pos).le))]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      change Zvis * ((Zfull - Zvis) / (Zvis * Zfull)) = _
      field_simp [hZvis_pos.ne', hZfull_pos.ne']; ring
    have h_out : ∑ v ∈ Finset.univ \ vis, |pFull v - pHat v| = (Zfull - Zvis) / Zfull := by
      have hterm : ∀ v ∈ Finset.univ \ vis, |pFull v - pHat v| = w v / Zfull := by
        intro v hv
        have hnv : v ∉ vis := (Finset.mem_sdiff.mp hv).2
        simp only [pFull, pHat, hnv, ↓reduceIte, sub_zero,
          abs_of_pos (div_pos (hw_pos v) hZfull_pos)]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← htail_eq]
    rw [h_in, h_out]; ring
  have htv_le : (Zfull - Zvis) / Zfull ≤ δ / (Zvis + δ) := by
    have hδ_nn : 0 ≤ δ := le_trans htail_nn htail_le
    rw [div_le_div_iff₀ hZfull_pos (by linarith only [hZvis_pos, hδ_nn])]
    have : (Zfull - Zvis) * (Zvis + δ) = δ * Zfull - (δ - (Zfull - Zvis)) * Zvis := by ring
    linarith only [this, mul_nonneg (sub_nonneg.mpr htail_le) hZvis_pos.le]
  have hkl_eq : ∑ v ∈ vis, pHat v * Real.log (pHat v / pFull v) = Real.log (Zfull / Zvis) := by
    have hterm : ∀ v ∈ vis, pHat v * Real.log (pHat v / pFull v) =
        (w v / Zvis) * Real.log (Zfull / Zvis) := by
      intro v hv
      simp only [pHat, pFull, hv, ↓reduceIte]
      congr 2; field_simp [(hw_pos v).ne', hZvis_pos.ne', hZfull_pos.ne']; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.sum_div]
    change (Zvis / Zvis) * Real.log (Zfull / Zvis) = _
    rw [div_self hZvis_pos.ne', one_mul]
  have hkl_le : Real.log (Zfull / Zvis) ≤ δ / Zvis := by
    have hl := Real.log_le_sub_one_of_pos (div_pos hZfull_pos hZvis_pos)
    have hr : Zfull / Zvis - 1 = (Zfull - Zvis) / Zvis := by field_simp [hZvis_pos.ne']
    rw [hr] at hl
    exact le_trans hl (div_le_div_of_nonneg_right htail_le hZvis_pos.le)
  exact ⟨hZvis_pos, hZle, htail_le, by rw [htv_eq]; exact htv_le, hkl_eq, by rw [hkl_eq]; exact hkl_le⟩

/-! ## Section 4: Certified Two-Tier Hybrid Switch (Zero Query Oracle) -/

/-- **Certified Two-Tier Hybrid Operator Theorem:**
    Pair ANY fixed fast predictor `F_fast` (e.g., `smooth-table`) with a certified interval-pruned
    fallback `F_cert`. Whenever an explicit computable certificate `certOk x` guarantees
    `‖F x - F_fast x‖₂ ≤ τ`, return `F_fast x`; otherwise return `F_cert x`.
    This achieves `∀ x ∈ ℝ^d, ‖F x - F_hybrid x‖₂ ≤ τ` globally — zero dataset assumptions,
    zero query oracle, and fully compatible with `smooth-table`'s `no_universal_win`! -/
noncomputable def certifiedHybrid {d o : ℕ}
    (F_fast F_cert : (Fin d → ℝ) → (Fin o → ℝ))
    (certOk : (Fin d → ℝ) → Prop) [DecidablePred certOk]
    (x : Fin d → ℝ) : Fin o → ℝ :=
  if certOk x then F_fast x else F_cert x

theorem certified_hybrid_bound {d o : ℕ}
    (F F_fast F_cert : (Fin d → ℝ) → (Fin o → ℝ))
    (certOk : (Fin d → ℝ) → Prop) [DecidablePred certOk] (τ : ℝ)
    (hfast : ∀ x, certOk x → vnorm (F x - F_fast x) ≤ τ)
    (hcert : ∀ x, vnorm (F x - F_cert x) ≤ τ) :
    ∀ x : Fin d → ℝ, vnorm (F x - certifiedHybrid F_fast F_cert certOk x) ≤ τ := by
  intro x; unfold certifiedHybrid; split_ifs with h
  · exact hfast x h
  · exact hcert x

/-! ## Section 5: Concrete Non-Degenerate Witnesses -/

/-- **Witness 1 (SwiGLU Tile Pruning, `d = 3, k = 1, m = 3` in 2 tiles):**
    - `Q = [[1, 0, 0]]`, query `x = [1, 1, 0]` (`x^⊥ = [0, 1, 0] ≠ 0`, `rPerp = 1`!).
    - Tile 0 holds neuron 0 (`g = [-1.25, 0, 0]`, sitting RIGHT inside `SiLU`'s negative lobe!)
      and neuron 1 (`g = [2, 1, 0]`, `g^⊥ ≠ 0`).
    - Tile 1 holds neuron 2 (`g = [-10, 0.1, 0]`, `u = [1, 0.1, 0]`, `v = [1, 0]`).
    - Skipping Tile 1 produces a strictly positive, non-trivial certified error bound `< 1/50`,
      and the actual error is strictly bounded by that certificate! -/
noncomputable def w1_Q : Matrix (Fin 1) (Fin 3) ℝ := fun _ j => if j = 0 then 1 else 0
noncomputable def w1_g : Fin 3 → Fin 3 → ℝ := ![ ![-5 / 4, 0, 0], ![2, 1, 0], ![-10, 1 / 10, 0] ]
noncomputable def w1_u : Fin 3 → Fin 3 → ℝ := ![ ![1, 0, 0], ![1, 0, 0], ![1, 1 / 10, 0] ]
noncomputable def w1_v : Fin 3 → Fin 2 → ℝ := ![ ![1, 0], ![0, 1], ![1, 0] ]
def w1_part : Fin 2 → Finset (Fin 3) := ![ {0, 1}, {2} ]
noncomputable def w1_T1 : SwigluTile 1 := ⟨![-10], ![1], 0, 0, 1 / 10, 1 / 10, 1⟩
def w1_x : Fin 3 → ℝ := ![1, 1, 0]

theorem witness_swiglu_tile_pruning :
    w1_Q * w1_Qᵀ = 1 ∧
    TileValid w1_Q w1_g w1_u w1_v (w1_part 1) w1_T1 ∧
    0 < tileBound w1_T1 (w1_Q.mulVec w1_x) (Real.sqrt (vnormSq w1_x - vnormSq (w1_Q.mulVec w1_x))) ∧
    tileBound w1_T1 (w1_Q.mulVec w1_x) (Real.sqrt (vnormSq w1_x - vnormSq (w1_Q.mulVec w1_x))) < 1 / 50 ∧
    vnorm (swigluEvalSet w1_g w1_u w1_v (w1_part 1) w1_x) ≤
      tileBound w1_T1 (w1_Q.mulVec w1_x) (Real.sqrt (vnormSq w1_x - vnormSq (w1_Q.mulVec w1_x))) := by
  have hQ : w1_Q * w1_Qᵀ = 1 := by
    ext a b; fin_cases a; fin_cases b; simp [w1_Q, Matrix.mul_apply, Fin.sum_univ_three]
  have hperp : (1 - w1_Qᵀ * w1_Q).mulVec (w1_g 2) = ![0, 1 / 10, 0] := by
    ext i; fin_cases i <;>
      simp [w1_Q, w1_g, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.sub_apply,
        Matrix.transpose_apply, Fin.sum_univ_three]
  have hperp_u : (1 - w1_Qᵀ * w1_Q).mulVec (w1_u 2) = ![0, 1 / 10, 0] := by
    ext i; fin_cases i <;>
      simp [w1_Q, w1_u, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.sub_apply,
        Matrix.transpose_apply, Fin.sum_univ_three]
  have hvalid : TileValid w1_Q w1_g w1_u w1_v (w1_part 1) w1_T1 := by
    refine ⟨by norm_num [w1_T1], by norm_num [w1_T1], by norm_num [w1_T1], by norm_num [w1_T1],
      ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; simp [w1_part] at hi; subst hi
      simp [vnorm, vnormSq, w1_Q, w1_g, w1_T1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · intro i hi; simp [w1_part] at hi; subst hi
      simp [vnorm, vnormSq, w1_Q, w1_u, w1_T1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · intro i hi; simp [w1_part] at hi; subst hi
      rw [hperp]; simp [vnorm, vnormSq, w1_T1, Fin.sum_univ_three]
    · intro i hi; simp [w1_part] at hi; subst hi
      rw [hperp_u]; simp [vnorm, vnormSq, w1_T1, Fin.sum_univ_three]
    · simp [w1_part, vnorm, vnormSq, w1_v, w1_T1, Fin.sum_univ_two]
  have hbound := swiglu_tile_bound_valid w1_Q hQ w1_g w1_u w1_v (w1_part 1) w1_T1 hvalid w1_x
  have hxPar : w1_Q.mulVec w1_x = ![1] := by
    ext i; fin_cases i; simp [w1_Q, w1_x, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hrPerp : Real.sqrt (vnormSq w1_x - vnormSq (w1_Q.mulVec w1_x)) = 1 := by
    rw [hxPar]; simp [vnormSq, w1_x, Fin.sum_univ_three]
  have htb_eq : tileBound w1_T1 (w1_Q.mulVec w1_x)
      (Real.sqrt (vnormSq w1_x - vnormSq (w1_Q.mulVec w1_x))) =
      max |silu (-101 / 10)| |silu (-99 / 10)| * (11 / 10) := by
    rw [hrPerp, hxPar]
    simp [tileBound, w1_T1, dotProduct, siluIntervalMax]
    norm_num
  have hsilu_neg_bd : ∀ t : ℝ, -101 / 10 ≤ t → t ≤ -99 / 10 → |silu t| < 1 / 100 := by
    intro t hlo hhi
    have ht_neg : t < 0 := by linarith
    have he_gt : (1020 : ℝ) < Real.exp (-t) := by
      have h9 : (99 / 10 : ℝ) ≤ -t := by linarith
      have he1 : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hpow : (2.71 : ℝ) ^ 9 < (Real.exp 1) ^ 9 :=
        pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at hpow; norm_num at hpow
      have hmono : Real.exp 9 ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
      linarith [show (1020 : ℝ) < (2.71 : ℝ) ^ 9 by norm_num]
    have hden : 0 < 1 + Real.exp (-t) := by linarith [Real.exp_pos (-t)]
    have habs : |silu t| = (-t) / (1 + Real.exp (-t)) := by
      unfold silu sigmoid
      rw [abs_mul, abs_of_neg ht_neg, abs_of_pos (inv_pos.mpr hden)]; ring
    rw [habs, div_lt_iff₀ hden]; linarith
  have hpos_tb : 0 < tileBound w1_T1 (w1_Q.mulVec w1_x)
      (Real.sqrt (vnormSq w1_x - vnormSq (w1_Q.mulVec w1_x))) := by
    rw [htb_eq]
    have h1 : 0 < |silu (-101 / 10)| := abs_pos.mpr (by
      unfold silu; exact mul_ne_zero (by norm_num) (sigmoid_pos _).ne')
    exact mul_pos (lt_of_lt_of_le h1 (le_max_left _ _)) (by norm_num)
  have hlt_tb : tileBound w1_T1 (w1_Q.mulVec w1_x)
      (Real.sqrt (vnormSq w1_x - vnormSq (w1_Q.mulVec w1_x))) < 1 / 50 := by
    rw [htb_eq]
    have ha := hsilu_neg_bd (-101 / 10) le_rfl (by norm_num)
    have hb := hsilu_neg_bd (-99 / 10) (by norm_num) le_rfl
    have hm : max |silu (-101 / 10)| |silu (-99 / 10)| < 1 / 100 := max_lt ha hb
    linarith
  exact ⟨hQ, hvalid, hpos_tb, hlt_tb, hbound⟩

/-- **Witness 2 (Spherical-Cone `lm_head` Exact Argmax, `d = 3, V = 4`, 2 cones, `rMin < rMax`,
    `θ > 0`, and a negative-cosine cone!):** -/
noncomputable def w2_E : Fin 4 → Fin 3 → ℝ :=
  ![ ![10, 0, 0], ![3, 0, 4], ![-1, 0, 0], ![-3 / 5, 4 / 5, 0] ]
def w2_cl : Fin 2 → Finset (Fin 4) := ![ {0, 1}, {2, 3} ]
noncomputable def w2_C0 : VocabCone 3 := ⟨![1, 0, 0], 3 / 5, 4 / 5, 5, 10⟩
noncomputable def w2_C1 : VocabCone 3 := ⟨![-1, 0, 0], 3 / 5, 4 / 5, 1, 2⟩
def w2_h : Fin 3 → ℝ := ![1, 0, 0]

theorem witness_cone_argmax_exact :
    let C := ![w2_C0, w2_C1]
    (∀ c, ConeValid w2_E (w2_cl c) (C c)) ∧
    w2_C1.rMin < w2_C1.rMax ∧
    coneLogitUB w2_h w2_C1.μ w2_C1.cθ w2_C1.sθ w2_C1.rMin w2_C1.rMax = -3 / 5 ∧
    ∀ v : Fin 4, dotProduct (w2_E v) w2_h ≤ dotProduct (w2_E 0) w2_h := by
  intro C
  have hvalid : ∀ c, ConeValid w2_E (w2_cl c) (C c) := by
    intro c; fin_cases c
    · refine ⟨by simp [C, w2_C0, vnormSq, Fin.sum_univ_three],
        by norm_num [C, w2_C0], by norm_num [C, w2_C0],
        by norm_num [C, w2_C0], by norm_num [C, w2_C0], ?_⟩
      intro v hv; simp [w2_cl] at hv
      rcases hv with rfl | rfl
      · have hn : vnorm (w2_E 0) = 10 := by
          simp [vnorm, vnormSq, w2_E, Fin.sum_univ_three]
        rw [hn]; refine ⟨by norm_num [C, w2_C0], by norm_num [C, w2_C0], Or.inr ?_⟩
        simp [C, w2_C0, w2_E, dotProduct, Fin.sum_univ_three]; norm_num
      · have hn : vnorm (w2_E 1) = 5 := by
          simp [vnorm, vnormSq, w2_E, Fin.sum_univ_three]
          rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [hn]; refine ⟨by norm_num [C, w2_C0], by norm_num [C, w2_C0], Or.inr ?_⟩
        simp [C, w2_C0, w2_E, dotProduct, Fin.sum_univ_three]
    · refine ⟨by simp [C, w2_C1, vnormSq, Fin.sum_univ_three],
        by norm_num [C, w2_C1], by norm_num [C, w2_C1],
        by norm_num [C, w2_C1], by norm_num [C, w2_C1], ?_⟩
      intro v hv; simp [w2_cl] at hv
      rcases hv with rfl | rfl
      · have hn : vnorm (w2_E 2) = 1 := by
          simp [vnorm, vnormSq, w2_E, Fin.sum_univ_three]
        rw [hn]; refine ⟨by norm_num [C, w2_C1], by norm_num [C, w2_C1], Or.inr ?_⟩
        simp [C, w2_C1, w2_E, dotProduct, Fin.sum_univ_three]; norm_num
      · have hn : vnorm (w2_E 3) = 1 := by
          simp [vnorm, vnormSq, w2_E, Fin.sum_univ_three]
          norm_num
        rw [hn]; refine ⟨by norm_num [C, w2_C1], by norm_num [C, w2_C1], Or.inr ?_⟩
        simp [C, w2_C1, w2_E, dotProduct, Fin.sum_univ_three]; norm_num
  have hub1 : coneLogitUB w2_h w2_C1.μ w2_C1.cθ w2_C1.sθ w2_C1.rMin w2_C1.rMax = -3 / 5 := by
    have hnh : vnorm w2_h = 1 := by simp [vnorm, vnormSq, w2_h, Fin.sum_univ_three]
    have hdp : dotProduct w2_h w2_C1.μ = -1 := by
      simp [w2_h, w2_C1, dotProduct, Fin.sum_univ_three]
    unfold coneLogitUB
    rw [hnh, hdp]
    simp only [coneCosUB, w2_C1, one_ne_zero, ↓reduceIte, div_one]
    norm_num
  have hcov : Finset.univ.biUnion w2_cl = Finset.univ := by
    ext v; fin_cases v
    · exact iff_of_true (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, by simp [w2_cl]⟩) (Finset.mem_univ _)
    · exact iff_of_true (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, by simp [w2_cl]⟩) (Finset.mem_univ _)
    · exact iff_of_true (Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, by simp [w2_cl]⟩) (Finset.mem_univ _)
    · exact iff_of_true (Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, by simp [w2_cl]⟩) (Finset.mem_univ _)
  have harg := cone_argmax_certified w2_E w2_cl C hvalid hcov {0} w2_h 0
    (fun c hc v hv => by
      simp at hc; subst hc; simp [w2_cl] at hv
      rcases hv with rfl | rfl
      · simp [w2_E, w2_h, dotProduct, Fin.sum_univ_three]
      · simp [w2_E, w2_h, dotProduct, Fin.sum_univ_three]; norm_num)
    (fun c hc => by
      have hc1 : c = 1 := by
        cases' c using Fin.cases with j
        · simp at hc
        · cases' j using Fin.cases with k
          · rfl
          · exact k.elim0
      subst hc1; simp only [C, Matrix.cons_val_one, Matrix.head_cons]
      rw [hub1]; simp [w2_E, w2_h, dotProduct, Fin.sum_univ_three]; norm_num)
  exact ⟨hvalid, by norm_num [w2_C1], hub1, harg⟩

/-- Combined main theorem for `certified-weight-lut`. -/
theorem certified_weight_lut_main :
    (∀ {a b t : ℝ}, a ≤ t → t ≤ b → |silu t| ≤ siluIntervalMax a b) ∧
    (∀ {k m d o M : ℕ} (Q : Matrix (Fin k) (Fin d) ℝ) (_hQ : Q * Qᵀ = 1)
      (g u : Fin m → Fin d → ℝ) (v : Fin m → Fin o → ℝ)
      (part : Fin M → Finset (Fin m)) (T : Fin M → SwigluTile k)
      (_hvalid : ∀ t, TileValid Q g u v (part t) (T t))
      (_hdisj : ∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (part t₁) (part t₂))
      (_hcov : Finset.univ.biUnion part = Finset.univ)
      (keptTiles : Finset (Fin M)) (x : Fin d → ℝ),
      vnorm (swigluEvalSet g u v Finset.univ x -
        swigluEvalSet g u v (keptTiles.biUnion part) x) ≤
        ∑ t ∈ Finset.univ \ keptTiles,
          tileBound (T t) (Q.mulVec x) (Real.sqrt (vnormSq x - vnormSq (Q.mulVec x)))) ∧
    (∀ {d V M : ℕ} (E : Fin V → Fin d → ℝ)
      (clusters : Fin M → Finset (Fin V)) (C : Fin M → VocabCone d)
      (_hvalid : ∀ c, ConeValid E (clusters c) (C c))
      (_hcov : Finset.univ.biUnion clusters = Finset.univ)
      (expanded : Finset (Fin M)) (h : Fin d → ℝ) (vStar : Fin V)
      (_hvis : ∀ c ∈ expanded, ∀ v ∈ clusters c, dotProduct (E v) h ≤ dotProduct (E vStar) h)
      (_hprune : ∀ c ∈ Finset.univ \ expanded,
        coneLogitUB h (C c).μ (C c).cθ (C c).sθ (C c).rMin (C c).rMax ≤ dotProduct (E vStar) h),
      ∀ v : Fin V, dotProduct (E v) h ≤ dotProduct (E vStar) h) ∧
    (∀ {d o : ℕ} (F F_fast F_cert : (Fin d → ℝ) → (Fin o → ℝ))
      (certOk : (Fin d → ℝ) → Prop) [DecidablePred certOk] (τ : ℝ)
      (_hfast : ∀ x, certOk x → vnorm (F x - F_fast x) ≤ τ)
      (_hcert : ∀ x, vnorm (F x - F_cert x) ≤ τ) (x : Fin d → ℝ),
      vnorm (F x - certifiedHybrid F_fast F_cert certOk x) ≤ τ) :=
  ⟨fun h1 h2 => silu_abs_le_intervalMax h1 h2,
   fun Q hQ g u v part T hv hd hc kept x => swiglu_partition_tile_pruning Q hQ g u v part T hv hd hc kept x,
   fun E cl C hv hc ex h vs hvis hpr => cone_argmax_certified E cl C hv hc ex h vs hvis hpr,
   fun F Ff Fc ok _ τ hf hc x => certified_hybrid_bound F Ff Fc ok τ hf hc x⟩

#print axioms certified_weight_lut_main
#print axioms cone_softmax_tail_tv_kl
#print axioms spherical_cone_dot_le
#print axioms witness_swiglu_tile_pruning
#print axioms witness_cone_argmax_exact

end CertifiedWeightLut
