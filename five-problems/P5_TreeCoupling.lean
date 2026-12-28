import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Problem 5: distribution-preserving parallel verification with set-union cost
-/

set_option autoImplicit false
open Finset Filter Topology

namespace TreeCoupling

/-! ## A. The coupling -/
section Coupling
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- A probability distribution on a finite alphabet. -/
structure IsProb (p : S → ℝ) : Prop where
  nonneg : ∀ y, 0 ≤ p y
  sum_one : ∑ y, p y = 1

/-- Acceptance probability `∑ min(P, Q)`. -/
noncomputable def accept (P Q : S → ℝ) : ℝ := ∑ y, min (P y) (Q y)

/-- Total variation distance. -/
noncomputable def tv (P Q : S → ℝ) : ℝ := 1 / 2 * ∑ y, |P y - Q y|

omit [DecidableEq S] in
/-- **A.1** `α(P,Q) = 1 - TV(P,Q)`. -/
theorem accept_eq_one_sub_tv {P Q : S → ℝ} (hP : IsProb P) (hQ : IsProb Q) :
    accept P Q = 1 - tv P Q := by
  have h : ∀ y, min (P y) (Q y) = 1 / 2 * P y + 1 / 2 * Q y - 1 / 2 * |P y - Q y| := fun y => by
    rcases le_total (P y) (Q y) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  simp only [accept, tv, h, sum_sub_distrib, sum_add_distrib, ← mul_sum, hP.sum_one, hQ.sum_one]
  ring

/-- Probability of keeping the draft `y`: `min(1, P y / Q y)`, and `0` if `Q y = 0`. -/
noncomputable def keep (P Q : S → ℝ) (y : S) : ℝ := if Q y = 0 then 0 else min 1 (P y / Q y)

/-- The residual law used after a rejection. -/
noncomputable def residual (P Q : S → ℝ) (y : S) : ℝ := max 0 (P y - Q y) / tv P Q

/-- Law of the output: draw `x ~ Q`, keep it with probability `keep x`, otherwise draw from the residual. -/
noncomputable def outLaw (P Q : S → ℝ) (y : S) : ℝ :=
  ∑ x, Q x * (keep P Q x * (if x = y then 1 else 0) + (1 - keep P Q x) * residual P Q y)

omit [Fintype S] [DecidableEq S] in
lemma mul_keep {P Q : S → ℝ} (hP : ∀ y, 0 ≤ P y) (hQ : ∀ y, 0 ≤ Q y) (y : S) :
    Q y * keep P Q y = min (P y) (Q y) := by
  unfold keep
  split_ifs with h
  · rw [h, mul_zero, min_eq_right (hP y)]
  · have hq : 0 < Q y := lt_of_le_of_ne (hQ y) (Ne.symm h)
    rw [mul_min_of_nonneg _ _ hq.le, mul_one, mul_div_cancel₀ _ h, min_comm]

omit [DecidableEq S] in
/-- A rejection happens with probability exactly `TV(P,Q)`. -/
theorem reject_prob {P Q : S → ℝ} (hP : IsProb P) (hQ : IsProb Q) :
    ∑ x, Q x * (1 - keep P Q x) = tv P Q := by
  have h1 := accept_eq_one_sub_tv hP hQ
  have : ∑ x, Q x * (1 - keep P Q x) = ∑ x, Q x - accept P Q := by
    rw [accept, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by rw [← mul_keep hP.nonneg hQ.nonneg x]; ring
  rw [this, hQ.sum_one, h1]; ring

omit [DecidableEq S] in
lemma tv_eq_zero {P Q : S → ℝ} (h : tv P Q = 0) (y : S) : P y = Q y := by
  have h1 : ∑ y, |P y - Q y| = 0 := by unfold tv at h; linarith
  have := (sum_eq_zero_iff_of_nonneg fun y _ => abs_nonneg (P y - Q y)).1 h1 y (mem_univ y)
  linarith [abs_eq_zero.1 this]

omit [DecidableEq S] in
/-- When a rejection is possible, the residual is a probability distribution. -/
theorem residual_isProb {P Q : S → ℝ} (hP : IsProb P) (hQ : IsProb Q) (h : 0 < tv P Q) :
    IsProb (residual P Q) := by
  refine ⟨fun y => div_nonneg (le_max_left _ _) h.le, ?_⟩
  have e : ∀ y, max 0 (P y - Q y) = P y - min (P y) (Q y) := fun y => by
    rcases le_total (P y) (Q y) with h | h
    · rw [max_eq_left (by linarith), min_eq_left h]; ring
    · rw [max_eq_right (by linarith), min_eq_right h]
  have h1 := accept_eq_one_sub_tv hP hQ
  unfold accept at h1
  simp only [residual, ← sum_div, e, sum_sub_distrib, hP.sum_one, h1]
  rw [div_eq_one_iff_eq h.ne']; ring

/-- **A.2 Exact lossless redistribution**: the output law is `P`, exactly, at every symbol. -/
theorem outLaw_eq {P Q : S → ℝ} (hP : IsProb P) (hQ : IsProb Q) (y : S) : outLaw P Q y = P y := by
  have h : outLaw P Q y = min (P y) (Q y) + tv P Q * residual P Q y := by
    rw [← reject_prob hP hQ, sum_mul, outLaw, ← mul_keep hP.nonneg hQ.nonneg y]
    have : ∀ x, Q x * (keep P Q x * (if x = y then 1 else 0) + (1 - keep P Q x) * residual P Q y) =
        (if x = y then Q x * keep P Q x else 0) + Q x * (1 - keep P Q x) * residual P Q y := by
      intro x; split_ifs <;> ring
    simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  rw [h, residual]
  by_cases h0 : tv P Q = 0
  · rw [h0, tv_eq_zero h0 y]; simp
  · rw [mul_div_cancel₀ _ h0]
    rcases le_total (P y) (Q y) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring

/-- Probability that the kernel `K` (which sees the whole history) emits the word after history `h`. -/
noncomputable def pathLaw (K : List S → S → ℝ) : List S → List S → ℝ
  | _, [] => 1
  | h, y :: w => K h y * pathLaw K (h ++ [y]) w

/-- **A.2, multi-step.** Coupling every step, with history-dependent target and proposal, gives every word
exactly its target probability. -/
theorem pathLaw_eq {P Q : List S → S → ℝ} (hP : ∀ h, IsProb (P h)) (hQ : ∀ h, IsProb (Q h))
    (h w : List S) : pathLaw (fun h => outLaw (P h) (Q h)) h w = pathLaw P h w := by
  induction w generalizing h with
  | nil => rfl
  | cons y w ih => simp only [pathLaw, ih, outLaw_eq (hP h) (hQ h)]

end Coupling

/-! ### A.3 Expected yield of a chain -/

/-- Number of accepted drafts before the first rejection. -/
def lead : {N : ℕ} → (Fin N → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, w => if w 0 then 1 + lead (fun i => w i.succ) else 0

/-- One acceptance test: `true` with probability `α`. -/
noncomputable def coin (α : ℝ) (b : Bool) : ℝ := if b then α else 1 - α

/-- Expected symbols per call over `N` independent tests: accepted drafts plus the guaranteed extra one. -/
noncomputable def chainYield (α : ℝ) (N : ℕ) : ℝ :=
  ∑ w : Fin N → Bool, (∏ i, coin α (w i)) * (1 + lead w)

lemma coin_mass (α : ℝ) (N : ℕ) : ∑ w : Fin N → Bool, ∏ i, coin α (w i) = 1 := by
  rw [← Fintype.sum_pow]; simp [coin]

lemma chainYield_succ (α : ℝ) (N : ℕ) : chainYield α (N + 1) = 1 + α * chainYield α N := by
  have e : chainYield α (N + 1) = ∑ b : Bool, ∑ w : Fin N → Bool,
      (coin α b * ∏ i, coin α (w i)) * (1 + (if b then 1 + (lead w : ℝ) else 0)) := by
    rw [← Fintype.sum_prod_type', chainYield, ← (Fin.consEquiv fun _ => Bool).sum_comp]
    refine sum_congr rfl fun x _ => ?_
    rcases x with ⟨b, w⟩
    cases b <;> simp [Fin.consEquiv, Fin.prod_univ_succ, lead]
  have m := coin_mass α N
  rw [e, Fintype.sum_bool]
  have h1 : ∑ w : Fin N → Bool, (coin α true * ∏ i, coin α (w i)) * (1 + (if true then 1 + (lead w : ℝ) else 0))
      = α * (∑ w : Fin N → Bool, ∏ i, coin α (w i)) + α * chainYield α N := by
    rw [chainYield, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun w _ => by simp [coin]; ring
  have h2 : ∑ w : Fin N → Bool, (coin α false * ∏ i, coin α (w i)) * (1 + (if false then 1 + (lead w : ℝ) else 0))
      = (1 - α) * ∑ w : Fin N → Bool, ∏ i, coin α (w i) := by
    rw [mul_sum]
    exact sum_congr rfl fun w _ => by simp [coin]
  rw [h1, h2, m]; ring

/-- **A.3** `E[L] = (1 - α^(N+1)) / (1 - α)`. -/
theorem chainYield_eq {α : ℝ} (hα : α ≠ 1) (N : ℕ) :
    chainYield α N = (1 - α ^ (N + 1)) / (1 - α) := by
  have h : 1 - α ≠ 0 := sub_ne_zero.2 (Ne.symm hα)
  induction N with
  | zero => simp [chainYield, lead, h]
  | succ N ih => rw [chainYield_succ, ih]; field_simp; ring

/-! ## B.1 Set-union cost -/
section Union
variable {V R : Type*} [DecidableEq V] [DecidableEq R]

/-- `U(T) = |⋃_{v ∈ T} E(v)|`. -/
def U (E : V → Finset R) (T : Finset V) : ℕ := (T.biUnion E).card

omit [DecidableEq V] in
theorem U_mono (E : V → Finset R) {A B : Finset V} (h : A ⊆ B) : U E A ≤ U E B :=
  card_le_card (biUnion_subset_biUnion_of_subset_left E h)

theorem U_submodular (E : V → Finset R) (A B : Finset V) :
    U E (A ∪ B) + U E (A ∩ B) ≤ U E A + U E B := by
  unfold U
  rw [union_biUnion, ← card_union_add_card_inter (A.biUnion E) (B.biUnion E)]
  refine Nat.add_le_add_left (card_le_card fun x hx => ?_) _
  obtain ⟨v, hv, hx⟩ := mem_biUnion.1 hx
  exact mem_inter.2 ⟨mem_biUnion.2 ⟨v, (mem_inter.1 hv).1, hx⟩, mem_biUnion.2 ⟨v, (mem_inter.1 hv).2, hx⟩⟩

/-- Diminishing returns: a node adds no more to a larger tree than to a smaller one. -/
theorem U_diminishing (E : V → Finset R) {A B : Finset V} (h : A ⊆ B) (v : V) :
    U E (insert v B) + U E A ≤ U E (insert v A) + U E B := by
  have h1 := U_submodular E (insert v A) B
  have h2 : insert v A ∪ B = insert v B := by rw [insert_union, union_eq_right.2 h]
  have h3 : U E A ≤ U E (insert v A ∩ B) := U_mono E (subset_inter (subset_insert v A) h)
  rw [h2] at h1; omega

omit [DecidableEq V] in
theorem U_bounds {M k : ℕ} (E : V → Finset (Fin M)) (hE : ∀ v, (E v).card = k) {T : Finset V}
    (hT : T.Nonempty) : k ≤ U E T ∧ U E T ≤ min M (T.card * k) := by
  obtain ⟨v, hv⟩ := hT
  refine ⟨?_, le_min ?_ ?_⟩
  · rw [← hE v]; exact card_le_card (subset_biUnion_of_mem E hv)
  · have h := card_le_univ (T.biUnion E)
    rwa [Fintype.card_fin] at h
  · exact card_biUnion_le_card_mul _ _ _ fun v _ => (hE v).le

theorem U_strict {k : ℕ} (E : V → Finset R) (hE : ∀ v, (E v).card = k) {T : Finset V} {v w : V}
    (hv : v ∈ T) (hw : w ∈ T) (hvw : v ≠ w) {x : R} (hxv : x ∈ E v) (hxw : x ∈ E w) :
    U E T < T.card * k := by
  have e : T.biUnion E = E v ∪ (T.erase v).biUnion E := by
    conv_lhs => rw [← insert_erase hv]
    exact biUnion_insert
  have h1 := card_union_add_card_inter (E v) ((T.erase v).biUnion E)
  have h2 : 0 < (E v ∩ (T.erase v).biUnion E).card :=
    card_pos.2 ⟨x, mem_inter.2 ⟨hxv, mem_biUnion.2 ⟨w, mem_erase.2 ⟨hvw.symm, hw⟩, hxw⟩⟩⟩
  have h3 : ((T.erase v).biUnion E).card ≤ (T.erase v).card * k :=
    card_biUnion_le_card_mul _ _ _ fun v _ => (hE v).le
  have h4 : T.card = (T.erase v).card + 1 := (card_erase_add_one hv).symm
  rw [U, e, h4, Nat.add_mul, Nat.one_mul]
  rw [hE v] at h1; omega

end Union

/-! ## B.2 Throughput: exact step condition, unimodality, finite optimum -/

/-- Yield per unit cost of a length-`N` chain. -/
noncomputable def Phi (α C₀ c₁ : ℝ) (N : ℕ) : ℝ := (1 - α ^ (N + 1)) / (1 - α) / (C₀ + c₁ * N)

section Throughput
variable {α C₀ c₁ : ℝ}

lemma cost_pos (hC : 0 < C₀) (hc : 0 < c₁) (N : ℕ) : 0 < C₀ + c₁ * N := by positivity

/-- **B.2** exact condition for one more draft to help. -/
theorem Phi_step_iff (hα1 : α < 1) (hC : 0 < C₀) (hc : 0 < c₁) (N : ℕ) :
    Phi α C₀ c₁ N < Phi α C₀ c₁ (N + 1) ↔
      c₁ * ((1 - α ^ (N + 1)) / (1 - α)) < α ^ (N + 1) * (C₀ + c₁ * N) := by
  have h1 := cost_pos hC hc N
  have h2 := cost_pos hC hc (N + 1)
  have h : 1 - α ≠ 0 := by linarith
  have e : (1 - α ^ (N + 1 + 1)) / (1 - α) = (1 - α ^ (N + 1)) / (1 - α) + α ^ (N + 1) := by
    field_simp; ring
  unfold Phi
  rw [div_lt_div_iff₀ h1 h2, e]
  push_cast
  constructor <;> intro h <;> nlinarith

/-- **Unimodality**: once a further draft does not help, every later one strictly hurts. -/
theorem Phi_unimodal (hα0 : 0 < α) (hα1 : α < 1) (hC : 0 < C₀) (hc : 0 < c₁) {N : ℕ}
    (h : Phi α C₀ c₁ (N + 1) ≤ Phi α C₀ c₁ N) : Phi α C₀ c₁ (N + 2) < Phi α C₀ c₁ (N + 1) := by
  have h0 := mt (Phi_step_iff hα1 hC hc N).2 (not_lt.2 h)
  have hne : 1 - α ≠ 0 := by linarith
  have e : ∀ n : ℕ, (1 - α ^ (n + 1 + 1)) / (1 - α) = (1 - α ^ (n + 1)) / (1 - α) + α ^ (n + 1) :=
    fun n => by field_simp; ring
  have h1 := cost_pos hC hc (N + 1)
  have h2 := cost_pos hC hc (N + 2)
  have hp : 0 < α ^ (N + 1) := pow_pos hα0 _
  have hcN := cost_pos hC hc N
  unfold Phi
  rw [div_lt_div_iff₀ h2 h1, e (N + 1), e N]
  have h3 : α ^ (N + 1 + 1) = α * α ^ (N + 1) := by ring
  rw [h3]; push_cast
  have h4 : 0 < (1 - α) * (α ^ (N + 1) * (C₀ + c₁ * N + c₁)) := by
    have : 0 < 1 - α := by linarith
    positivity
  nlinarith

lemma Phi_after (hα0 : 0 < α) (hα1 : α < 1) (hC : 0 < C₀) (hc : 0 < c₁) {N : ℕ}
    (h : Phi α C₀ c₁ (N + 1) ≤ Phi α C₀ c₁ N) (n : ℕ) :
    Phi α C₀ c₁ (N + n + 1) ≤ Phi α C₀ c₁ (N + n) ∧ Phi α C₀ c₁ (N + n) ≤ Phi α C₀ c₁ N := by
  induction n with
  | zero => exact ⟨h, le_rfl⟩
  | succ n ih => exact ⟨(Phi_unimodal hα0 hα1 hC hc ih.1).le, ih.1.trans ih.2⟩

theorem Phi_tendsto (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c₁) :
    Tendsto (Phi α C₀ c₁) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => (1 - α ^ (N + 1)) / (1 - α)) atTop (𝓝 ((1 - 0) / (1 - α))) :=
    ((tendsto_const_nhds.sub ((tendsto_pow_atTop_nhds_zero_of_lt_one hα0.le hα1).comp
      (tendsto_add_atTop_nat 1)))).div_const _
  have h2 : Tendsto (fun N : ℕ => C₀ + c₁ * N) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  exact h1.div_atTop h2

/-- **Finite optimum**: some `N* ≥ 1` is best among all `N ≥ 1`. -/
theorem Phi_exists_max (hα0 : 0 < α) (hα1 : α < 1) (hC : 0 < C₀) (hc : 0 < c₁) :
    ∃ Ns, 1 ≤ Ns ∧ ∀ N, 1 ≤ N → Phi α C₀ c₁ N ≤ Phi α C₀ c₁ Ns := by
  have hpos : 0 < Phi α C₀ c₁ 1 := by
    have h1 : α ^ (1 + 1) < 1 := pow_lt_one₀ hα0.le hα1 (by norm_num)
    exact div_pos (div_pos (by linarith) (by linarith)) (cost_pos hC hc 1)
  obtain ⟨B, hB⟩ := eventually_atTop.1 ((Phi_tendsto (C₀ := C₀) hα0 hα1 hc).eventually_lt_const hpos)
  obtain ⟨Ns, hNs, hmax⟩ := exists_max_image (Icc 1 (B + 1)) (Phi α C₀ c₁) ⟨1, by simp⟩
  refine ⟨Ns, (mem_Icc.1 hNs).1, fun N hN => ?_⟩
  by_cases h : N ≤ B + 1
  · exact hmax N (mem_Icc.2 ⟨hN, h⟩)
  · exact ((hB N (by omega)).le).trans (hmax 1 (by simp))

end Throughput

/-! ## B.3 Star against chain with two nodes -/
section Star
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Depth-2 chain: the target draws `y₁ ~ P`, then `y₂ ~ P' y₁`; drafts `a`, then `b`. -/
noncomputable def chain2 (P : S → ℝ) (P' : S → S → ℝ) (a b : S) : ℝ :=
  ∑ y₁, ∑ y₂, P y₁ * P' y₁ y₂ * (1 + if y₁ = a then 1 + (if y₂ = b then 1 else 0) else 0)

/-- Width-2 star: the target draws `y ~ P`; both `a` and `b` are proposed. -/
noncomputable def star2 (P : S → ℝ) (a b : S) : ℝ := ∑ y, P y * (1 + if y = a ∨ y = b then 1 else 0)

theorem chain2_eq {P : S → ℝ} {P' : S → S → ℝ} (hP : IsProb P) (hP' : ∀ y, IsProb (P' y)) (a b : S) :
    chain2 P P' a b = 1 + P a + P a * P' a b := by
  have h : ∀ y₁, ∑ y₂, P y₁ * P' y₁ y₂ * (1 + if y₁ = a then 1 + (if y₂ = b then (1:ℝ) else 0) else 0) =
      P y₁ + (if y₁ = a then P y₁ else 0) + (if y₁ = a then P y₁ * P' y₁ b else 0) := by
    intro y₁
    by_cases h : y₁ = a
    · simp only [h, ite_true]
      have : ∀ y₂, P a * P' a y₂ * (1 + (1 + if y₂ = b then (1:ℝ) else 0)) =
          2 * P a * P' a y₂ + (if y₂ = b then P a * P' a y₂ else 0) := by
        intro y₂; split_ifs <;> ring
      simp only [this, sum_add_distrib, ← mul_sum, (hP' a).sum_one, sum_ite_eq', mem_univ, ite_true]
      ring
    · simp only [h, ite_false, add_zero, mul_one, ← mul_sum, (hP' y₁).sum_one]
  simp only [chain2, h, sum_add_distrib, hP.sum_one, sum_ite_eq', mem_univ, ite_true]

theorem star2_eq {P : S → ℝ} (hP : IsProb P) {a b : S} (hab : a ≠ b) :
    star2 P a b = 1 + P a + P b := by
  have h : ∀ y, P y * (1 + if y = a ∨ y = b then (1:ℝ) else 0) =
      P y + (if y = a then P y else 0) + (if y = b then P y else 0) := by
    intro y
    by_cases h1 : y = a
    · have : y ≠ b := fun h => hab (h1.symm.trans h)
      simp [h1, hab]; ring
    · by_cases h2 : y = b
      · simp [h2, Ne.symm hab]; ring
      · simp [h1, h2]
  simp only [star2, h, sum_add_distrib, hP.sum_one, sum_ite_eq', mem_univ, ite_true]

/-- **B.3** in the brief's notation. -/
theorem star_beats_chain_iff (α₁ α₂ β₁ β₂ : ℝ) :
    1 + α₁ + α₁ * α₂ < 1 + β₁ + β₂ ↔ α₁ + α₁ * α₂ < β₁ + β₂ := by
  constructor <;> intro h <;> linarith

/-- When both trees propose the same first candidate: the star wins iff the runner-up is likelier than the
whole depth-2 path. -/
theorem star2_beats_chain2_iff {P : S → ℝ} {P' : S → S → ℝ} (hP : IsProb P) (hP' : ∀ y, IsProb (P' y))
    {a b c : S} (hab : a ≠ b) : chain2 P P' a c < star2 P a b ↔ P a * P' a c < P b := by
  rw [chain2_eq hP hP', star2_eq hP hab]; constructor <;> intro h <;> linarith

end Star

/-! ## C. Witnesses -/

noncomputable def P₀ : Fin 3 → ℝ := ![1/2, 1/3, 1/6]
noncomputable def Q₀ : Fin 3 → ℝ := ![1/4, 1/4, 1/2]

lemma P₀_prob : IsProb P₀ :=
  ⟨fun y => by fin_cases y <;> norm_num [P₀], by norm_num [P₀, Fin.sum_univ_three]⟩
lemma Q₀_prob : IsProb Q₀ :=
  ⟨fun y => by fin_cases y <;> norm_num [Q₀], by norm_num [Q₀, Fin.sum_univ_three]⟩

/-- **Witness 1.** -/
theorem witness_lossless : P₀ ≠ Q₀ ∧ accept P₀ Q₀ = 2 / 3 ∧ tv P₀ Q₀ = 1 / 3 ∧
    accept P₀ Q₀ = 1 - tv P₀ Q₀ ∧ ∀ y, outLaw P₀ Q₀ y = P₀ y := by
  have h : accept P₀ Q₀ = 2 / 3 := by
    norm_num [accept, P₀, Q₀, Fin.sum_univ_three]
  have h' := accept_eq_one_sub_tv P₀_prob Q₀_prob
  refine ⟨fun h => ?_, h, by linarith, h', outLaw_eq P₀_prob Q₀_prob⟩
  have := congrFun h 0; norm_num [P₀, Q₀] at this

/-- `D_KL(P ‖ Q)`. -/
noncomputable def kl {S : Type*} [Fintype S] (P Q : S → ℝ) : ℝ := ∑ y, P y * Real.log (P y / Q y)

noncomputable def Pk : Fin 3 → ℝ := ![1/2, 1/4, 1/4]
noncomputable def Qa : Fin 3 → ℝ := ![1/2, 1/2 - 1/1024, 1/1024]
noncomputable def Qb : Fin 3 → ℝ := ![1/8, 7/16, 7/16]

/-- **Witness 2.** `Qa` has the worse KL divergence and the better acceptance rate. -/
theorem witness_kl_inversion : IsProb Pk ∧ IsProb Qa ∧ IsProb Qb ∧
    kl Pk Qb < kl Pk Qa ∧ accept Pk Qb < accept Pk Qa := by
  refine ⟨⟨fun y => by fin_cases y <;> norm_num [Pk], by norm_num [Pk, Fin.sum_univ_three]⟩,
    ⟨fun y => by fin_cases y <;> norm_num [Qa], by norm_num [Qa, Fin.sum_univ_three]⟩,
    ⟨fun y => by fin_cases y <;> norm_num [Qb], by norm_num [Qb, Fin.sum_univ_three]⟩, ?_, ?_⟩
  · have e1 : kl Pk Qa = 1/4 * Real.log (256/511) + 1/4 * Real.log 256 := by
      norm_num [kl, Pk, Qa, Fin.sum_univ_three]
    have e2 : kl Pk Qb = 1/2 * Real.log 4 + 1/4 * Real.log (4/7) + 1/4 * Real.log (4/7) := by
      norm_num [kl, Pk, Qb, Fin.sum_univ_three]
    have l1 : Real.log (256/511) + Real.log 256 = Real.log (65536/511) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have l2 : Real.log 4 + Real.log (4/7) = Real.log (16/7) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have l3 : 2 * Real.log (16/7) < Real.log (65536/511) := by
      rw [show (2:ℝ) * Real.log (16/7) = Real.log ((16/7)^2) by rw [Real.log_pow]; norm_num]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    rw [e1, e2]; linarith
  · norm_num [accept, Pk, Qa, Qb, Fin.sum_univ_three, min_def]

/-- Experts read by three nodes: the root draft, its child, and the root's runner-up. -/
def Ew : Fin 3 → Finset (Fin 6) := ![{0, 1}, {1, 2}, {0, 2}]
noncomputable def Pw : Fin 3 → ℝ := ![1/2, 3/10, 1/5]
noncomputable def Pw' : Fin 3 → Fin 3 → ℝ := fun _ => ![2/5, 2/5, 1/5]

/-- Throughput with verification cost `10 + 1·|union|` and proposal cost `1/2` per node. -/
noncomputable def treeRate (Y : ℝ) (T : Finset (Fin 3)) : ℝ := Y / (T.card * (1/2) + (10 + 1 * (U Ew T : ℝ)))

/-- **Witness 3.** (i) shared experts make the union strictly smaller; (ii) the star beats the chain at equal
size; (iii) `N* = 2` is the exact optimum over all `N ≥ 1` for `α = 1/2, C₀ = 10, c₁ = 1`. -/
theorem witness_tree :
    (∀ v, (Ew v).card = 2) ∧ U Ew {0, 1} < 2 * 2 ∧ U Ew {0, 2} < 2 * 2 ∧
    treeRate (chain2 Pw Pw' 0 0) {0, 1} < treeRate (star2 Pw 0 1) {0, 2} ∧
    Phi (1/2) 10 1 3 < Phi (1/2) 10 1 2 ∧ Phi (1/2) 10 1 1 < Phi (1/2) 10 1 2 ∧
    ∀ N, 1 ≤ N → Phi (1/2) 10 1 N ≤ Phi (1/2) 10 1 2 := by
  have hP : IsProb Pw :=
    ⟨fun y => by fin_cases y <;> norm_num [Pw], by norm_num [Pw, Fin.sum_univ_three]⟩
  have hP' : ∀ y, IsProb (Pw' y) := fun _ =>
    ⟨fun y => by fin_cases y <;> norm_num [Pw'], by norm_num [Pw', Fin.sum_univ_three]⟩
  have u1 : U Ew {0, 1} = 3 := by decide
  have u2 : U Ew {0, 2} = 3 := by decide
  have c1 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have c2 : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  have h32 : Phi (1/2) 10 1 3 < Phi (1/2) 10 1 2 := by norm_num [Phi]
  have h12 : Phi (1/2) 10 1 1 < Phi (1/2) 10 1 2 := by norm_num [Phi]
  refine ⟨by decide, by rw [u1]; norm_num, by rw [u2]; norm_num, ?_, h32, h12, fun N hN => ?_⟩
  · rw [chain2_eq hP hP', star2_eq hP (by decide), treeRate, treeRate, u1, u2, c1, c2]
    norm_num [Pw, Pw']
  · rcases Nat.lt_or_ge N 2 with h | h
    · obtain rfl : N = 1 := by omega
      exact h12.le
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
      exact (Phi_after (by norm_num) (by norm_num) (by norm_num) (by norm_num) h32.le n).2

/-- Everything in Problem 5. -/
theorem problem5_main :
    -- A.1, A.2 (single and multi-step), A.3
    (∀ (n : ℕ) (P Q : Fin n → ℝ), IsProb P → IsProb Q →
      accept P Q = 1 - tv P Q ∧ (∑ x, Q x * (1 - keep P Q x) = tv P Q) ∧ ∀ y, outLaw P Q y = P y) ∧
    (∀ (n : ℕ) (P Q : List (Fin n) → Fin n → ℝ), (∀ h, IsProb (P h)) → (∀ h, IsProb (Q h)) →
      ∀ h w, pathLaw (fun h => outLaw (P h) (Q h)) h w = pathLaw P h w) ∧
    (∀ α : ℝ, 0 < α → α < 1 → ∀ N, chainYield α N = (1 - α ^ (N + 1)) / (1 - α)) ∧
    -- B.1
    (∀ (V : Type) (_ : DecidableEq V) (M k : ℕ) (E : V → Finset (Fin M)), (∀ v, (E v).card = k) →
      (∀ A B : Finset V, A ⊆ B → U E A ≤ U E B) ∧
      (∀ A B : Finset V, U E (A ∪ B) + U E (A ∩ B) ≤ U E A + U E B) ∧
      (∀ T : Finset V, T.Nonempty → k ≤ U E T ∧ U E T ≤ min M (T.card * k)) ∧
      (∀ T : Finset V, ∀ v ∈ T, ∀ w ∈ T, v ≠ w → (E v ∩ E w).Nonempty → U E T < T.card * k)) ∧
    -- B.2
    (∀ α C₀ c₁ : ℝ, 0 < α → α < 1 → 0 < C₀ → 0 < c₁ →
      (∀ N, Phi α C₀ c₁ N < Phi α C₀ c₁ (N + 1) ↔
        c₁ * ((1 - α ^ (N + 1)) / (1 - α)) < α ^ (N + 1) * (C₀ + c₁ * N)) ∧
      (∀ N, Phi α C₀ c₁ (N + 1) ≤ Phi α C₀ c₁ N → Phi α C₀ c₁ (N + 2) < Phi α C₀ c₁ (N + 1)) ∧
      Tendsto (Phi α C₀ c₁) atTop (𝓝 0) ∧
      ∃ Ns, 1 ≤ Ns ∧ ∀ N, 1 ≤ N → Phi α C₀ c₁ N ≤ Phi α C₀ c₁ Ns) ∧
    -- B.3
    (∀ (n : ℕ) (P : Fin n → ℝ) (P' : Fin n → Fin n → ℝ), IsProb P → (∀ y, IsProb (P' y)) →
      ∀ a b c, a ≠ b → (chain2 P P' a c < star2 P a b ↔ P a * P' a c < P b)) ∧
    -- C
    type_of% witness_lossless ∧ type_of% witness_kl_inversion ∧ type_of% witness_tree := by
  refine ⟨fun n P Q hP hQ => ⟨accept_eq_one_sub_tv hP hQ, reject_prob hP hQ, outLaw_eq hP hQ⟩,
    fun n P Q hP hQ => pathLaw_eq hP hQ, fun α _ h1 N => chainYield_eq h1.ne N,
    fun V _ M k E hE => ⟨fun A B h => U_mono E h, U_submodular E, fun T hT => U_bounds E hE hT, ?_⟩,
    fun α C₀ c₁ h0 h1 hC hc => ⟨Phi_step_iff h1 hC hc, fun N => Phi_unimodal h0 h1 hC hc,
      Phi_tendsto h0 h1 hc, Phi_exists_max h0 h1 hC hc⟩,
    fun n P P' hP hP' a b c hab => star2_beats_chain2_iff hP hP' hab,
    witness_lossless, witness_kl_inversion, witness_tree⟩
  · rintro T v hv w hw hvw ⟨x, hx⟩
    exact U_strict E hE hv hw hvw (mem_inter.1 hx).1 (mem_inter.1 hx).2

end TreeCoupling

#print axioms TreeCoupling.problem5_main
