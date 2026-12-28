import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Problem 4: the optimal escalation gate and its finite-sample certificate
-/

set_option autoImplicit false
open Finset

namespace SelectiveGate

/-! ## A. The linear program over score buckets -/
section LP
variable {M : ℕ}

/-- Escalation rate of a randomised gate indexed by the observable bucket. -/
def esc (q g : Fin M → ℝ) : ℝ := ∑ k, q k * g k

/-- Risk: the target disagrees and the query was not escalated. -/
def risk (q η g : Fin M → ℝ) : ℝ := ∑ k, q k * η k * (1 - g k)

/-- Baseline error `R₀`. -/
def R₀ (q η : Fin M → ℝ) : ℝ := ∑ k, q k * η k

/-- Gates that meet the risk target. -/
def Feasible (q η : Fin M → ℝ) (δ : ℝ) (g : Fin M → ℝ) : Prop :=
  (∀ k, 0 ≤ g k ∧ g k ≤ 1) ∧ risk q η g ≤ δ

/-- Risk carried by buckets strictly after `k`. -/
def tailGt (q η : Fin M → ℝ) (k : Fin M) : ℝ := ∑ j, if k < j then q j * η j else 0

/-- Risk carried by bucket `k` and later ones. -/
def tailGe (q η : Fin M → ℝ) (k : Fin M) : ℝ := ∑ j, if k ≤ j then q j * η j else 0

/-- Closed-form randomisation at the critical bucket. -/
noncomputable def θs (q η : Fin M → ℝ) (δ : ℝ) (k : Fin M) : ℝ := 1 - (δ - tailGt q η k) / (q k * η k)

/-- The threshold gate. -/
noncomputable def gate (q η : Fin M → ℝ) (δ : ℝ) (ks : Fin M) (k : Fin M) : ℝ :=
  if k < ks then 1 else if k = ks then θs q η δ ks else 0

/-- `ks` is the critical bucket for the target `δ`. -/
def Critical (q η : Fin M → ℝ) (δ : ℝ) (ks : Fin M) : Prop := tailGt q η ks ≤ δ ∧ δ < tailGe q η ks

variable {q η : Fin M → ℝ} {δ : ℝ}

lemma tailGe_eq (k : Fin M) : tailGe q η k = q k * η k + tailGt q η k := by
  have : ∀ j, (if k ≤ j then q j * η j else 0) =
      (if j = k then q j * η j else 0) + (if k < j then q j * η j else 0) := by
    intro j
    rcases lt_trichotomy k j with h | h | h
    · simp [h, h.le, h.ne']
    · simp [h]
    · simp [not_le.2 h, h.ne, not_lt.2 h.le]
  simp only [tailGe, tailGt, this, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

/-- The critical bucket exists and is unique for every `0 ≤ δ < R₀`. -/
theorem critical_existsUnique (hq : ∀ k, 0 < q k) (hη : ∀ k, 0 ≤ η k) (h0 : 0 ≤ δ)
    (h1 : δ < R₀ q η) : ∃! ks, Critical q η δ ks := by
  have hterm : ∀ j, 0 ≤ q j * η j := fun j => mul_nonneg (hq j).le (hη j)
  have key : ∀ a b : Fin M, a < b → tailGe q η b ≤ tailGt q η a := fun a b hab =>
    sum_le_sum fun j _ => by
      by_cases hb : b ≤ j
      · simp [hb, lt_of_lt_of_le hab hb]
      · simp only [hb, ite_false]; split_ifs <;> simp [hterm j]
  have hM : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; simp [R₀] at h1; linarith
    · exact h
  set A := univ.filter fun k => δ < tailGe q η k with hA
  have hne : A.Nonempty := ⟨⟨0, hM⟩, by
    have : tailGe q η ⟨0, hM⟩ = R₀ q η := sum_congr rfl fun j _ => by
      rw [ite_eq_left (Fin.le_def.2 (Nat.zero_le _))]
    simp [hA, this, h1]⟩
  refine ⟨A.max' hne, ⟨?_, (mem_filter.1 (A.max'_mem hne)).2⟩, ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    have hB : (univ.filter fun j => A.max' hne < j).Nonempty := by
      by_contra hB
      rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hB
      have : tailGt q η (A.max' hne) = 0 := sum_eq_zero fun j hj => by simp [hB hj]
      linarith
    set b := (univ.filter fun j => A.max' hne < j).min' hB
    have hb : A.max' hne < b := (mem_filter.1 (min'_mem _ hB)).2
    have hbe : tailGe q η b = tailGt q η (A.max' hne) := sum_congr rfl fun j _ => by
      have : b ≤ j ↔ A.max' hne < j :=
        ⟨fun h => lt_of_lt_of_le hb h, fun h => min'_le _ _ (mem_filter.2 ⟨mem_univ _, h⟩)⟩
      simp [this]
    exact absurd (A.le_max' b (by rw [hA, mem_filter]; exact ⟨mem_univ _, by rw [hbe]; exact hlt⟩)) (not_le.2 hb)
  · rintro k ⟨hk1, hk2⟩
    have hmax := (mem_filter.1 (A.max'_mem hne)).2
    refine le_antisymm (A.le_max' k (by simp [hA, hk2])) ?_
    by_contra h
    linarith [key k _ (not_le.1 h)]

section Opt
variable {ks : Fin M}

lemma crit_pos (hc : Critical q η δ ks) : 0 < q ks * η ks := by
  have := tailGe_eq (q := q) (η := η) ks; linarith [hc.1, hc.2]

lemma θs_mem (hc : Critical q η δ ks) : 0 < θs q η δ ks ∧ θs q η δ ks ≤ 1 := by
  have hp := crit_pos hc
  have e := tailGe_eq (q := q) (η := η) ks
  unfold θs
  have h1 : (δ - tailGt q η ks) / (q ks * η ks) < 1 := by rw [div_lt_one hp]; linarith [hc.2]
  have h2 : 0 ≤ (δ - tailGt q η ks) / (q ks * η ks) := div_nonneg (by linarith [hc.1]) hp.le
  constructor <;> linarith

/-- The threshold gate spends the risk budget exactly. -/
theorem risk_gate (hc : Critical q η δ ks) : risk q η (gate q η δ ks) = δ := by
  have hp := crit_pos hc
  have : ∀ j, q j * η j * (1 - gate q η δ ks j) =
      (if j = ks then q ks * η ks * (1 - θs q η δ ks) else 0) + (if ks < j then q j * η j else 0) := by
    intro j
    rcases lt_trichotomy j ks with h | h | h
    · simp [gate, h, h.ne, not_lt.2 h.le]
    · subst h; simp [gate]
    · simp [gate, not_lt.2 h.le, h.ne', h]
  have e : ∑ j, (if ks < j then q j * η j else 0) = tailGt q η ks := rfl
  simp only [risk, this, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, e]
  rw [θs, sub_sub_cancel, mul_div_cancel₀ _ hp.ne']; ring

theorem gate_feasible (hc : Critical q η δ ks) : Feasible q η δ (gate q η δ ks) := by
  refine ⟨fun k => ?_, (risk_gate hc).le⟩
  have := θs_mem hc
  unfold gate; split_ifs <;> constructor <;> linarith

/-- The duality identity behind optimality. -/
lemma dual (g : Fin M → ℝ) (hc : Critical q η δ ks) :
    η ks * (esc q g - esc q (gate q η δ ks)) =
      ∑ k, q k * ((g k - gate q η δ ks k) * (η ks - η k)) + (δ - risk q η g) := by
  have h : δ - risk q η g = risk q η (gate q η δ ks) - risk q η g := by rw [risk_gate hc]
  rw [h]
  simp only [esc, risk, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

lemma dual_term (hη : Antitone η) {g : Fin M → ℝ} (hg : ∀ k, 0 ≤ g k ∧ g k ≤ 1) (k : Fin M) :
    0 ≤ (g k - gate q η δ ks k) * (η ks - η k) := by
  rcases lt_trichotomy k ks with h | h | h
  · have : gate q η δ ks k = 1 := by simp [gate, h]
    rw [this]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith [(hg k).2]) (by linarith [hη h.le])
  · simp [h]
  · have : gate q η δ ks k = 0 := by simp [gate, not_lt.2 h.le, h.ne']
    rw [this]; exact mul_nonneg (by linarith [(hg k).1]) (by linarith [hη h.le])

lemma eta_crit_pos (hq : ∀ k, 0 < q k) (hc : Critical q η δ ks) : 0 < η ks :=
  pos_of_mul_pos_of_pos_left' (crit_pos hc) (hq ks)
where pos_of_mul_pos_of_pos_left' {a b : ℝ} (h : 0 < a * b) (ha : 0 < a) : 0 < b :=
  (mul_pos_iff_of_pos_left ha).1 h

/-- **A.1 Optimality**: no gate that meets the risk target escalates less. -/
theorem gate_optimal (hq : ∀ k, 0 < q k) (hη : Antitone η) (hc : Critical q η δ ks) {g : Fin M → ℝ}
    (hg : Feasible q η δ g) : esc q (gate q η δ ks) ≤ esc q g := by
  have h1 := dual g hc
  have h2 : 0 ≤ ∑ k, q k * ((g k - gate q η δ ks k) * (η ks - η k)) :=
    sum_nonneg fun k _ => mul_nonneg (hq k).le (dual_term hη hg.1 k)
  have h3 := eta_crit_pos hq hc
  have h4 : 0 ≤ η ks * (esc q g - esc q (gate q η δ ks)) := by rw [h1]; linarith [hg.2]
  linarith [(mul_nonneg_iff_of_pos_left h3).1 h4]

/-- **A.1 Uniqueness up to ties**: an optimal gate escalates every bucket with a higher error rate than the
critical one, none with a lower rate, and spends the whole risk budget. -/
theorem gate_unique (hq : ∀ k, 0 < q k) (hη : Antitone η) (hc : Critical q η δ ks) {g : Fin M → ℝ}
    (hg : Feasible q η δ g) (he : esc q g = esc q (gate q η δ ks)) :
    (∀ k, η ks < η k → g k = 1) ∧ (∀ k, η k < η ks → g k = 0) ∧ risk q η g = δ := by
  have h1 := dual g hc
  have hn : ∀ k ∈ univ, 0 ≤ q k * ((g k - gate q η δ ks k) * (η ks - η k)) :=
    fun k _ => mul_nonneg (hq k).le (dual_term hη hg.1 k)
  have h2 := sum_nonneg hn
  rw [he, sub_self, mul_zero] at h1
  have h3 := (sum_eq_zero_iff_of_nonneg hn).1 (by linarith [hg.2])
  have h4 : ∀ k, η k ≠ η ks → g k = gate q η δ ks k := fun k hk => by
    have := h3 k (mem_univ k)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (hq k).ne'
    · rcases mul_eq_zero.1 h with h | h
      · linarith
      · exact absurd (by linarith) hk
  refine ⟨fun k hk => ?_, fun k hk => ?_, by linarith [hg.2]⟩
  · rw [h4 k hk.ne']
    have : k < ks := by by_contra h; linarith [hη (not_lt.1 h)]
    simp [gate, this]
  · rw [h4 k hk.ne]
    have : ks < k := by by_contra h; linarith [hη (not_lt.1 h)]
    simp [gate, not_lt.2 this.le, this.ne']

end Opt

/-- `π` is the smallest escalation rate that meets the target. -/
def IsMinRate (q η : Fin M → ℝ) (δ π : ℝ) : Prop := IsLeast {x | ∃ g, Feasible q η δ g ∧ esc q g = x} π

theorem minRate_of_critical (hq : ∀ k, 0 < q k) (hη : Antitone η) {ks : Fin M}
    (hc : Critical q η δ ks) : IsMinRate q η δ (esc q (gate q η δ ks)) :=
  ⟨⟨_, gate_feasible hc, rfl⟩, by rintro x ⟨g, hg, rfl⟩; exact gate_optimal hq hη hc hg⟩

/-- At `δ ≥ R₀` no critical bucket exists and nothing needs escalating. -/
theorem minRate_of_ge (hq : ∀ k, 0 < q k) (h : R₀ q η ≤ δ) : IsMinRate q η δ 0 :=
  ⟨⟨0, ⟨fun _ => by simp, by simpa [risk, R₀] using h⟩, by simp [esc]⟩, by
    rintro x ⟨g, hg, rfl⟩; exact sum_nonneg fun k _ => mul_nonneg (hq k).le (hg.1 k).1⟩

/-- Coin-flip gating at rate `p` meets the target iff `p ≥ 1 - δ/R₀`. -/
theorem random_gate_iff (hR : 0 < R₀ q η) (p : ℝ) : risk q η (fun _ => p) ≤ δ ↔ 1 - δ / R₀ q η ≤ p := by
  have : risk q η (fun _ => p) = R₀ q η * (1 - p) := by simp [risk, R₀, sum_mul]
  rw [this, sub_le_comm, le_div_iff₀ hR, mul_comm]

lemma random_feasible (hR : 0 < R₀ q η) (h0 : 0 ≤ δ) (h1 : δ ≤ R₀ q η) :
    Feasible q η δ (fun _ => 1 - δ / R₀ q η) := by
  have h2 : 0 ≤ δ / R₀ q η := div_nonneg h0 hR.le
  have h3 : δ / R₀ q η ≤ 1 := (div_le_one hR).2 h1
  exact ⟨fun _ => ⟨by linarith, by linarith⟩, (random_gate_iff hR _).2 le_rfl⟩

lemma esc_const (hs : ∑ k, q k = 1) (p : ℝ) : esc q (fun _ => p) = p := by
  simp [esc, ← sum_mul, hs]

/-- **A.2** the optimum never exceeds random gating ... -/
theorem minRate_le_random (hs : ∑ k, q k = 1) (hR : 0 < R₀ q η) (h0 : 0 ≤ δ) (h1 : δ ≤ R₀ q η) {π : ℝ}
    (hπ : IsMinRate q η δ π) : π ≤ 1 - δ / R₀ q η :=
  hπ.2 ⟨_, random_feasible hR h0 h1, esc_const hs _⟩

/-- ... and is strictly smaller as soon as the error rate is not the same in every bucket. -/
theorem minRate_lt_random (hq : ∀ k, 0 < q k) (hs : ∑ k, q k = 1) (hη : Antitone η) (hη0 : ∀ k, 0 ≤ η k)
    (h0 : 0 < δ) (h1 : δ < R₀ q η) (hne : ∃ i j, η i ≠ η j) {π : ℝ} (hπ : IsMinRate q η δ π) :
    π < 1 - δ / R₀ q η := by
  have hR : 0 < R₀ q η := h0.trans h1
  refine lt_of_le_of_ne (minRate_le_random hs hR h0.le h1.le hπ) fun he => ?_
  obtain ⟨ks, hc, -⟩ := critical_existsUnique hq hη0 h0.le h1
  have hπ' : π = esc q (gate q η δ ks) := hπ.unique (minRate_of_critical hq hη hc)
  have hu := gate_unique hq hη hc (random_feasible hR h0.le h1.le) (by rw [esc_const hs, ← he, hπ'])
  have a1 : 0 < δ / R₀ q η := div_pos h0 hR
  have a2 : δ / R₀ q η < 1 := (div_lt_one hR).2 h1
  have hall : ∀ k, η k = η ks := fun k => by
    rcases lt_trichotomy (η k) (η ks) with h | h | h
    · have := hu.2.1 k h; linarith
    · exact h
    · have := hu.1 k h; linarith
  obtain ⟨i, j, hij⟩ := hne
  exact hij ((hall i).trans (hall j).symm)

/-- Speedup over always using the target. -/
noncomputable def speedup (C₀ C₁ π : ℝ) : ℝ := C₁ / (C₀ + C₁ * π)

/-- **A.3** exact condition for a target speedup. -/
theorem speedup_ge_iff {C₀ C₁ π κ : ℝ} (h0 : 0 < C₀) (h1 : 0 < C₁) (hπ : 0 ≤ π) (hκ : 0 < κ) :
    κ ≤ speedup C₀ C₁ π ↔ π ≤ 1 / κ - C₀ / C₁ := by
  have hd : 0 < C₀ + C₁ * π := by positivity
  have e : π + C₀ / C₁ = (C₀ + C₁ * π) / C₁ := by rw [add_div, mul_div_cancel_left₀ _ h1.ne']; ring
  rw [speedup, le_div_iff₀ hd, le_sub_iff_add_le, e, div_le_div_iff₀ h1 hκ]
  constructor <;> intro h <;> linarith

end LP

/-! ### The gate acts on the observable score only -/
section Space
variable {Ω Y : Type*} [Fintype Ω] [DecidableEq Y] {M : ℕ}

/-- Marginal probability of bucket `k`. -/
def bucketMass (w : Ω → ℝ) (s : Ω → Fin M) (k : Fin M) : ℝ := ∑ ω, if s ω = k then w ω else 0

/-- Conditional error rate of bucket `k`. -/
noncomputable def bucketErr (w : Ω → ℝ) (s : Ω → Fin M) (y₀ y₁ : Ω → Y) (k : Fin M) : ℝ :=
  (∑ ω, if s ω = k ∧ y₀ ω ≠ y₁ ω then w ω else 0) / bucketMass w s k

omit [DecidableEq Y] in
/-- True escalation probability of the gate `ω ↦ g (s ω)`. -/
theorem esc_space (w : Ω → ℝ) (s : Ω → Fin M) (g : Fin M → ℝ) :
    ∑ ω, w ω * g (s ω) = esc (bucketMass w s) g := by
  simp only [esc, bucketMass, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun ω _ => by simp [ite_mul]

/-- True probability that the hybrid answer differs from the target. -/
theorem risk_space (w : Ω → ℝ) (s : Ω → Fin M) (y₀ y₁ : Ω → Y) (g : Fin M → ℝ)
    (hq : ∀ k, 0 < bucketMass w s k) :
    ∑ ω, (if y₀ ω ≠ y₁ ω then w ω * (1 - g (s ω)) else 0) =
      risk (bucketMass w s) (bucketErr w s y₀ y₁) g := by
  have h : ∀ k, bucketMass w s k * bucketErr w s y₀ y₁ k =
      ∑ ω, if s ω = k ∧ y₀ ω ≠ y₁ ω then w ω else 0 := fun k => mul_div_cancel₀ _ (hq k).ne'
  simp only [risk, h, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  by_cases he : y₀ ω = y₁ ω <;> simp [he, ite_mul]

/-- The hybrid decision for a deterministic gate on the score. -/
def hybrid (y₀ y₁ : Ω → Y) (s : Ω → ℝ) (c : ℝ → Bool) (ω : Ω) : Y := if c (s ω) then y₁ ω else y₀ ω

omit [Fintype Ω] [DecidableEq Y] in
theorem hybrid_ne_iff (y₀ y₁ : Ω → Y) (s : Ω → ℝ) (c : ℝ → Bool) (ω : Ω) :
    hybrid y₀ y₁ s c ω ≠ y₁ ω ↔ y₀ ω ≠ y₁ ω ∧ c (s ω) = false := by
  unfold hybrid; cases c (s ω) <;> simp

omit [Fintype Ω] in
/-- **Non-oracle feasibility**: at query time the gate is a function of the score alone, so two queries with
the same score get the same decision whatever their targets are. -/
theorem gate_nonoracle (s : Ω → Fin M) (q η : Fin M → ℝ) (δ : ℝ) (ks : Fin M) :
    (∃ f : Fin M → ℝ, (fun ω => gate q η δ ks (s ω)) = f ∘ s) ∧
      ∀ ω ω', s ω = s ω' → gate q η δ ks (s ω) = gate q η δ ks (s ω') :=
  ⟨⟨fun k => gate q η δ ks k, rfl⟩, fun _ _ h => by rw [h]⟩

end Space

/-! ## B. Finite-sample certificate (Hoeffding, proved from scratch) -/

/-- Hoeffding's lemma for a Bernoulli(`p`) loss. -/
lemma bernoulli_mgf {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    (1 - p) * Real.exp (s * p) + p * Real.exp (s * (p - 1)) ≤ Real.exp (s ^ 2 / 8) := by
  set D : ℝ → ℝ := fun x => 1 - p + p * Real.exp (-x) with hD
  have hDpos : ∀ x, 0 < D x := fun x => by
    rcases h0.eq_or_lt with h | h
    · simp [hD, ← h]
    · have := mul_pos h (Real.exp_pos (-x)); simp only [hD]; linarith
  have hE : ∀ x, HasDerivAt (fun x => p * Real.exp (-x)) (-(p * Real.exp (-x))) x := fun x => by
    exact (((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_mul p).congr_deriv (by ring)
  have hDd : ∀ x, HasDerivAt D (-(p * Real.exp (-x))) x := fun x => (hE x).const_add (1 - p)
  set r : ℝ → ℝ := fun x => p * Real.exp (-x) / D x with hr
  have hrd : ∀ x, HasDerivAt r (-(r x * (1 - r x))) x := fun x => by
    have hne := (hDpos x).ne'
    exact ((hE x).div (hDd x) hne).congr_deriv (by simp only [hr]; field_simp; ring)
  set G : ℝ → ℝ := fun x => x / 4 - p + r x with hG
  have hGd : ∀ x, HasDerivAt G (1 / 4 - r x * (1 - r x)) x := fun x => by
    exact (((hasDerivAt_id x).div_const 4).sub_const p).add (hrd x) |>.congr_deriv (by ring)
  have hGm : Monotone G := monotone_of_deriv_nonneg (fun x => (hGd x).differentiableAt) fun x => by
    rw [(hGd x).deriv]; nlinarith [sq_nonneg (r x - 1 / 2)]
  have hG0 : G 0 = 0 := by simp [hG, hr, hD]
  set F : ℝ → ℝ := fun x => x ^ 2 / 8 - x * p - Real.log (D x) with hF
  have hFd : ∀ x, HasDerivAt F (G x) x := fun x => by
    exact ((((hasDerivAt_pow 2 x).div_const 8).sub ((hasDerivAt_id x).mul_const p)).sub
      ((hDd x).log (hDpos x).ne')).congr_deriv (by simp only [hG, hr]; push_cast; ring)
  have hFm : MonotoneOn F (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hFd x).continuousAt.continuousWithinAt)
      (fun x _ => (hFd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [(hFd x).deriv, ← hG0]
    exact hGm (by simpa using (interior_subset hx))
  have hF0 : F 0 = 0 := by simp [hF, hD]
  have hFs : 0 ≤ F s := hF0 ▸ hFm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hs) hs
  have h2 : Real.log (D s) + s * p ≤ s ^ 2 / 8 := by simp only [hF] at hFs; linarith
  have h3 := Real.exp_le_exp.2 h2
  rw [Real.exp_add, Real.exp_log (hDpos s)] at h3
  refine le_trans (le_of_eq ?_) h3
  have : Real.exp (s * (p - 1)) = Real.exp (-s) * Real.exp (s * p) := by rw [← Real.exp_add]; ring_nf
  rw [this]; simp only [hD]; ring

section Hoeffding
variable {Ω : Type*} [Fintype Ω]

/-- Probability of an i.i.d. sample. -/
def sampleWeight (w : Ω → ℝ) {m : ℕ} (x : Fin m → Ω) : ℝ := ∏ i, w (x i)

open Classical in
/-- Probability, over `m` independent draws, that the sample satisfies `A`. -/
noncomputable def sampleProb (w : Ω → ℝ) (m : ℕ) (A : (Fin m → Ω) → Prop) : ℝ :=
  ∑ x, if A x then sampleWeight w x else 0

/-- Mean of a loss under the population. -/
def mean (w b : Ω → ℝ) : ℝ := ∑ ω, w ω * b ω

/-- Mean of a loss on the sample. -/
noncomputable def empirical (b : Ω → ℝ) {m : ℕ} (x : Fin m → Ω) : ℝ := (∑ i, b (x i)) / m

/-- **Hoeffding's inequality** for a 0/1 loss on a finite probability space. -/
theorem hoeffding {w b : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hs : ∑ ω, w ω = 1) (hb : ∀ ω, b ω = 0 ∨ b ω = 1)
    {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    sampleProb w m (fun x => empirical b x + t ≤ mean w b) ≤ Real.exp (-(2 * m * t ^ 2)) := by
  classical
  set p := mean w b with hp
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hp0 : 0 ≤ p := sum_nonneg fun ω _ => mul_nonneg (hw ω) (by rcases hb ω with h | h <;> simp [h])
  have hp1 : p ≤ 1 := by
    rw [← hs]; exact sum_le_sum fun ω _ => by rcases hb ω with h | h <;> simp [h, hw ω]
  set s := 4 * t with hs4
  have hmgf : ∑ ω, w ω * Real.exp (s * (p - b ω)) ≤ Real.exp (s ^ 2 / 8) := by
    have e : ∀ ω, w ω * Real.exp (s * (p - b ω)) =
        (w ω - w ω * b ω) * Real.exp (s * p) + w ω * b ω * Real.exp (s * (p - 1)) := fun ω => by
      rcases hb ω with h | h <;> simp [h]
    simp only [e, sum_add_distrib, ← sum_mul, sum_sub_distrib, hs]
    exact bernoulli_mgf hp0 hp1 (by positivity)
  have hmgf0 : 0 ≤ ∑ ω, w ω * Real.exp (s * (p - b ω)) :=
    sum_nonneg fun ω _ => mul_nonneg (hw ω) (Real.exp_pos _).le
  have hW : ∀ x : Fin m → Ω, 0 ≤ sampleWeight w x := fun x => prod_nonneg fun i _ => hw _
  have hpt : ∀ x : Fin m → Ω, (if empirical b x + t ≤ p then sampleWeight w x else 0) ≤
      Real.exp (-(s * m * t)) * ∏ i, (w (x i) * Real.exp (s * (p - b (x i)))) := fun x => by
    have e : Real.exp (-(s * m * t)) * ∏ i, (w (x i) * Real.exp (s * (p - b (x i)))) =
        sampleWeight w x * Real.exp (s * m * (p - empirical b x - t)) := by
      rw [prod_mul_distrib, ← Real.exp_sum, mul_left_comm, ← Real.exp_add, sampleWeight]
      congr 2
      rw [← mul_sum, sum_sub_distrib, empirical]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp; ring
    rw [e]
    split_ifs with h
    · refine le_mul_of_one_le_right (hW x) (Real.one_le_exp ?_)
      exact mul_nonneg (by positivity) (by linarith)
    · exact mul_nonneg (hW x) (Real.exp_pos _).le
  calc sampleProb w m (fun x => empirical b x + t ≤ p)
      ≤ ∑ x : Fin m → Ω, Real.exp (-(s * m * t)) * ∏ i, (w (x i) * Real.exp (s * (p - b (x i)))) :=
        sum_le_sum fun x _ => hpt x
    _ = Real.exp (-(s * m * t)) * (∑ ω, w ω * Real.exp (s * (p - b ω))) ^ m := by
        rw [← mul_sum, Fintype.sum_pow]
    _ ≤ Real.exp (-(s * m * t)) * Real.exp (s ^ 2 / 8) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmgf0 hmgf m) (Real.exp_pos _).le
    _ = Real.exp (-(2 * m * t ^ 2)) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; rw [hs4]; ring

/-- Loss of the gate `c_τ(s) = 1[s < τ]`: the answers differ and the query was not escalated. -/
noncomputable def gateLoss {Y : Type*} [DecidableEq Y] (y₀ y₁ : Ω → Y) (s : Ω → ℝ) (τ : ℝ) (ω : Ω) : ℝ :=
  if y₀ ω ≠ y₁ ω ∧ ¬ s ω < τ then 1 else 0

/-- **Part B.** For a fixed threshold, the true risk exceeds the empirical risk by `t` or more with probability
at most `exp(-2 m t²)`. -/
theorem gate_certificate {Y : Type*} [DecidableEq Y] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hs : ∑ ω, w ω = 1)
    (y₀ y₁ : Ω → Y) (s : Ω → ℝ) (τ : ℝ) {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    sampleProb w m (fun x => empirical (gateLoss y₀ y₁ s τ) x + t ≤ mean w (gateLoss y₀ y₁ s τ)) ≤
      Real.exp (-(2 * m * t ^ 2)) :=
  hoeffding hw hs (fun ω => by unfold gateLoss; split_ifs <;> simp) hm ht

/-- Confidence form: the margin `√(log(1/β)/(2m))` fails with probability at most `β`. -/
theorem gate_confidence {Y : Type*} [DecidableEq Y] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hs : ∑ ω, w ω = 1)
    (y₀ y₁ : Ω → Y) (s : Ω → ℝ) (τ : ℝ) {m : ℕ} (hm : 0 < m) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    sampleProb w m (fun x => empirical (gateLoss y₀ y₁ s τ) x + √(Real.log (1 / β) / (2 * m)) ≤
      mean w (gateLoss y₀ y₁ s τ)) ≤ β := by
  refine (gate_certificate hw hs y₀ y₁ s τ hm (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hl : 0 ≤ Real.log (1 / β) := Real.log_nonneg ((one_le_div hβ0).2 hβ1)
  rw [Real.sq_sqrt (by positivity)]
  have : -(2 * (m : ℝ) * (Real.log (1 / β) / (2 * m))) = Real.log β := by
    rw [one_div, Real.log_inv]; field_simp
  rw [this, Real.exp_log hβ0]

/-- Choosing the threshold on the same sample from a finite grid costs a factor of the grid size. -/
theorem gate_certificate_grid {Y : Type*} [DecidableEq Y] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (hs : ∑ ω, w ω = 1) (y₀ y₁ : Ω → Y) (s : Ω → ℝ) (Θ : Finset ℝ) {m : ℕ} (hm : 0 < m) {t : ℝ}
    (ht : 0 ≤ t) :
    sampleProb w m (fun x => ∃ τ ∈ Θ, empirical (gateLoss y₀ y₁ s τ) x + t ≤ mean w (gateLoss y₀ y₁ s τ)) ≤
      Θ.card * Real.exp (-(2 * m * t ^ 2)) := by
  classical
  have hW : ∀ x : Fin m → Ω, 0 ≤ sampleWeight w x := fun x => prod_nonneg fun i _ => hw _
  calc _ ≤ ∑ x : Fin m → Ω, ∑ τ ∈ Θ,
        (if empirical (gateLoss y₀ y₁ s τ) x + t ≤ mean w (gateLoss y₀ y₁ s τ) then sampleWeight w x else 0) := by
        refine sum_le_sum fun x _ => ?_
        split_ifs with h
        · obtain ⟨τ, hτ, h⟩ := h
          refine le_trans (by rw [ite_eq_left h]) (single_le_sum (f := fun τ => if empirical (gateLoss y₀ y₁ s τ) x + t ≤
            mean w (gateLoss y₀ y₁ s τ) then sampleWeight w x else 0) (fun τ _ => ?_) hτ)
          split_ifs; exacts [hW x, le_rfl]
        · exact sum_nonneg fun τ _ => by split_ifs; exacts [hW x, le_rfl]
    _ = ∑ τ ∈ Θ, sampleProb w m (fun x => empirical (gateLoss y₀ y₁ s τ) x + t ≤ mean w (gateLoss y₀ y₁ s τ)) := by
        rw [sum_comm]; rfl
    _ ≤ ∑ τ ∈ Θ, Real.exp (-(2 * m * t ^ 2)) := sum_le_sum fun τ _ => gate_certificate hw hs y₀ y₁ s τ hm ht
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end Hoeffding

/-! ## C. Witnesses -/

noncomputable def qw : Fin 3 → ℝ := ![1/10, 1/5, 7/10]
noncomputable def ηw : Fin 3 → ℝ := ![9/10, 1/5, 0]

lemma qw_pos : ∀ k, 0 < qw k := fun k => by fin_cases k <;> norm_num [qw]
lemma qw_sum : ∑ k, qw k = 1 := by norm_num [qw, Fin.sum_univ_three]
lemma ηw_nonneg : ∀ k, 0 ≤ ηw k := fun k => by fin_cases k <;> norm_num [ηw]
lemma ηw_anti : Antitone ηw := fun i j h => by
  fin_cases i <;> fin_cases j <;> first | (exfalso; revert h; decide) | norm_num [ηw]
lemma R₀w : R₀ qw ηw = 13 / 100 := by norm_num [R₀, qw, ηw, Fin.sum_univ_three]

lemma tailGt_w : tailGt qw ηw 1 = 0 := by
  have h1 : ¬ ((1 : Fin 3) < 0) := by decide
  have h2 : (1 : Fin 3) < 2 := by decide
  simp [tailGt, Fin.sum_univ_three, h1, h2, qw, ηw]

lemma crit_w {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1 / 25) : Critical qw ηw δ 1 := by
  refine ⟨by rw [tailGt_w]; exact h0, ?_⟩
  rw [tailGe_eq, tailGt_w]; norm_num [qw, ηw]; linarith

lemma esc_w (δ : ℝ) : esc qw (gate qw ηw δ 1) = 3 / 10 - 5 * δ := by
  have h1 : (0 : Fin 3) < 1 := by decide
  have h2 : ¬ ((2 : Fin 3) < 1) := by decide
  have h3 : (2 : Fin 3) ≠ 1 := by decide
  simp only [esc, Fin.sum_univ_three, gate, h1, h2, h3, ite_true, ite_false, lt_irrefl, θs, tailGt_w]
  norm_num [qw, ηw]; ring

/-- **Witness 1, corrected.** For the brief's numbers at `δ = 0.01` the optimum is `π* = 1/4`, well below random
gating (`12/13`), but the speedup is `100/29 ≈ 3.45`, not above 5. At `δ = 0.03` it is `100/19 ≈ 5.26`. -/
theorem witness_pareto :
    IsMinRate qw ηw (1/100) (1/4) ∧ (1/4 : ℝ) < 1 - (1/100) / R₀ qw ηw ∧
    speedup 1 25 (1/4) = 100 / 29 ∧ ¬ (5 < speedup 1 25 (1/4)) ∧
    IsMinRate qw ηw (3/100) (3/20) ∧ (3/20 : ℝ) < 1 - (3/100) / R₀ qw ηw ∧ 5 < speedup 1 25 (3/20) := by
  have a := minRate_of_critical qw_pos ηw_anti (crit_w (δ := 1/100) (by norm_num) (by norm_num))
  have b := minRate_of_critical qw_pos ηw_anti (crit_w (δ := 3/100) (by norm_num) (by norm_num))
  rw [esc_w] at a b
  refine ⟨by convert a using 1; norm_num, by rw [R₀w]; norm_num, by norm_num [speedup],
    by norm_num [speedup], by convert b using 1; norm_num, by rw [R₀w]; norm_num, by norm_num [speedup]⟩

noncomputable def qz : Fin 2 → ℝ := ![1/10, 9/10]
noncomputable def ηz : Fin 2 → ℝ := ![1, 0]

/-- **Witness 2.** Errors perfectly localised: zero risk at `π* = 0.10`; coin flips need `π = 1`. -/
theorem witness_separation :
    R₀ qz ηz = 1/10 ∧ IsMinRate qz ηz 0 (1/10) ∧ risk qz ηz ![1, 0] = 0 ∧ esc qz ![1, 0] = 1/10 ∧
    ∀ p : ℝ, risk qz ηz (fun _ => p) ≤ 0 ↔ 1 ≤ p := by
  have hq : ∀ k, 0 < qz k := fun k => by fin_cases k <;> norm_num [qz]
  have hη : Antitone ηz := fun i j h => by
    fin_cases i <;> fin_cases j <;> first | (exfalso; revert h; decide) | norm_num [ηz]
  have hR : R₀ qz ηz = 1/10 := by norm_num [R₀, qz, ηz, Fin.sum_univ_two]
  have ht : tailGt qz ηz 0 = 0 := by simp [tailGt, Fin.sum_univ_two, qz, ηz]
  have hc : Critical qz ηz 0 0 := ⟨ht.le, by rw [tailGe_eq, ht]; norm_num [qz, ηz]⟩
  have h := minRate_of_critical hq hη hc
  have he : esc qz (gate qz ηz 0 0) = 1/10 := by
    have h1 : ¬ ((1 : Fin 2) < 0) := by decide
    have h2 : (1 : Fin 2) ≠ 0 := by decide
    simp only [esc, Fin.sum_univ_two, gate, h1, h2, ite_false, ite_true, lt_irrefl, θs, ht]
    norm_num [qz, ηz]
  rw [he] at h
  refine ⟨hR, h, by norm_num [risk, qz, ηz, Fin.sum_univ_two], by norm_num [esc, qz, Fin.sum_univ_two],
    fun p => ?_⟩
  rw [random_gate_iff (by rw [hR]; norm_num)]; simp

/-- **Witness 3.** Two queries share a score but have different targets; the gate treats them alike. -/
theorem witness_nonoracle (δ : ℝ) :
    let s : Fin 2 → Fin 3 := fun _ => 1
    let y₁ : Fin 2 → Fin 2 := id
    s 0 = s 1 ∧ y₁ 0 ≠ y₁ 1 ∧ gate qw ηw δ 1 (s 0) = gate qw ηw δ 1 (s 1) := ⟨rfl, by decide, rfl⟩

/-- Everything in Problem 4. -/
theorem problem4_main :
    -- A.1
    (∀ (M : ℕ) (q η : Fin M → ℝ) (δ : ℝ), (∀ k, 0 < q k) → (∀ k, 0 ≤ η k) → Antitone η → 0 ≤ δ →
      δ < R₀ q η → ∃! ks, Critical q η δ ks ∧ Feasible q η δ (gate q η δ ks) ∧
        risk q η (gate q η δ ks) = δ ∧
        (∀ g, Feasible q η δ g → esc q (gate q η δ ks) ≤ esc q g) ∧
        ∀ g, Feasible q η δ g → esc q g = esc q (gate q η δ ks) →
          (∀ k, η ks < η k → g k = 1) ∧ (∀ k, η k < η ks → g k = 0) ∧ risk q η g = δ) ∧
    -- A.1 at the edge: from `δ = R₀` on nothing needs escalating
    (∀ (M : ℕ) (q η : Fin M → ℝ) (δ : ℝ), (∀ k, 0 < q k) → R₀ q η ≤ δ → IsMinRate q η δ 0) ∧
    -- A.2
    (∀ (M : ℕ) (q η : Fin M → ℝ) (δ π : ℝ), (∀ k, 0 < q k) → ∑ k, q k = 1 → (∀ k, 0 ≤ η k) →
      Antitone η → IsMinRate q η δ π →
      (0 ≤ δ → δ ≤ R₀ q η → 0 < R₀ q η → π ≤ 1 - δ / R₀ q η) ∧
      (0 < δ → δ < R₀ q η → (∃ i j, η i ≠ η j) → π < 1 - δ / R₀ q η)) ∧
    -- A.3
    (∀ C₀ C₁ π κ : ℝ, 0 < C₀ → 0 < C₁ → 0 ≤ π → 0 < κ →
      (κ ≤ speedup C₀ C₁ π ↔ π ≤ 1 / κ - C₀ / C₁)) ∧
    -- B
    (∀ (n : ℕ) (w : Fin n → ℝ) (y₀ y₁ : Fin n → ℕ) (s : Fin n → ℝ) (τ : ℝ) (m : ℕ) (t : ℝ),
      (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 → 0 < m → 0 ≤ t →
      sampleProb w m (fun x => empirical (gateLoss y₀ y₁ s τ) x + t ≤ mean w (gateLoss y₀ y₁ s τ)) ≤
        Real.exp (-(2 * m * t ^ 2))) ∧
    -- C
    type_of% witness_pareto ∧ type_of% witness_separation ∧ type_of% witness_nonoracle := by
  refine ⟨fun M q η δ hq hη0 hη h0 h1 => ?_, fun M q η δ hq h => minRate_of_ge hq h, fun M q η δ π hq hs hη0 hη hπ =>
      ⟨fun h0 h1 hR => minRate_le_random hs hR h0 h1 hπ, fun h0 h1 hne =>
        minRate_lt_random hq hs hη hη0 h0 h1 hne hπ⟩,
    fun C₀ C₁ π κ h0 h1 hπ hκ => speedup_ge_iff h0 h1 hπ hκ,
    fun n w y₀ y₁ s τ m t hw hs hm ht => gate_certificate hw hs y₀ y₁ s τ hm ht, witness_pareto,
    witness_separation, witness_nonoracle⟩
  · obtain ⟨ks, hc, hu⟩ := critical_existsUnique hq hη0 h0 h1
    exact ⟨ks, ⟨hc, gate_feasible hc, risk_gate hc, fun g hg => gate_optimal hq hη hc hg,
      fun g hg he => gate_unique hq hη hc hg he⟩, fun k hk => hu k hk.1⟩

end SelectiveGate

#print axioms SelectiveGate.problem4_main
