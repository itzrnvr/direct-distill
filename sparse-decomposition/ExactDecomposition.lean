import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Exact decision-preserving decomposition: fixed core + `k`-sparse table

`H(x) = G(x) + ∑ j, a_j(G x) c_j`, where the selector `a` has the core value `G x` as its only input.

* Part A.1 `card_le_slots`, `card_slots_sharp`, `card_le_additive`, `exists_unrepresentable`, `card_le_shared`,
  `card_shared_sharp`, `card_le_shared_brief`.
* Part A.2 `one_sparse_exact`, `one_sparse_exact_inf`, `partA2_euclidean`; exact threshold: `one_sparse_exact_improved`,
  `threshold_optimal`; `exists_table_uniform_in_P`.
* Part B.1 `factored_exact`, `sum_lt_prod_iff`, `cube_cover_lower`, `cube_cover_attained`.
* Part B.2 `budget_closed`, `stage_error`, `stage_error_core`, `stages_exact`, `stage_bound_optimal`, `stages_iff`,
  `stages_adjoint`.
* Part B.3 `sparse_patch`, `sparse_patch_covered`.
* Part C   `witness1`, `witness2`, `witness2_varying`, `witness3`, `witness3_varying`, `main_theorem`.
* Corrections to the brief: `at_most_literal_false`, `sharedCount_lt`, `product_cover_can_be_smaller`, `nonoracle_iff`,
  `selector_can_hide_decision`, `decision_const_of_connected`, `one_entry_of_connected`, `sparse_patch_needs_cells`.
-/


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

open Finset
open scoped InnerProductSpace

namespace SparseDecomp

/-! ## 0. Decisions, addressing and the hybrid -/
section Core

variable {V : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `i` is the unique maximiser of `z`. -/
def StrictArgmax (z : V → ℝ) (i : V) : Prop := ∀ k, k ≠ i → z k < z i

/-- The set of all maximisers of `z`. -/
def argmaxSet (z : V → ℝ) : Set V := {i | ∀ k, z k ≤ z i}

lemma StrictArgmax.argmaxSet_eq {z : V → ℝ} {i : V} (h : StrictArgmax z i) :
    argmaxSet z = {i} := by
  ext k
  simp only [argmaxSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hk => by_contra fun hne => absurd (hk i) (not_le.2 (h k hne)), ?_⟩
  rintro rfl l
  by_cases hl : l = k
  · rw [hl]
  · exact (h l hl).le

lemma StrictArgmax.unique {z : V → ℝ} {i k : V} (hi : StrictArgmax z i) (hk : StrictArgmax z k) :
    i = k := by
  by_contra hne
  exact lt_asymm (hi k (Ne.symm hne)) (hk i hne)

/-- The readout `z_i = ⟨h, e_i⟩`. -/
def logits (e : V → E) (h : E) : V → ℝ := fun i => ⟪h, e i⟫_ℝ

lemma strictArgmax_logits {e : V → E} {h : E} {i : V} :
    StrictArgmax (logits e h) i ↔ ∀ k, k ≠ i → 0 < ⟪h, e i - e k⟫_ℝ := by
  simp only [StrictArgmax, logits, inner_sub_right, sub_pos]

/-- A perturbation smaller than margin / ‖e_i - e_k‖ cannot flip the pair `(i, k)`. -/
lemma margin_perturb {h h' w : E} (H : ‖h - h'‖ * ‖w‖ < ⟪h, w⟫_ℝ) : 0 < ⟪h', w⟫_ℝ := by
  have h1 : ⟪h - h', w⟫_ℝ ≤ ‖h - h'‖ * ‖w‖ := real_inner_le_norm _ _
  rw [inner_sub_left] at h1
  linarith

/-- `D_E`: the largest distance between two readout rows. -/
noncomputable def readoutDiam (e : V → E) : ℝ := ⨆ q : V × V, ‖e q.1 - e q.2‖

lemma norm_le_readoutDiam [Finite V] (e : V → E) (i k : V) : ‖e i - e k‖ ≤ readoutDiam e :=
  le_ciSup (f := fun q : V × V => ‖e q.1 - e q.2‖) (Set.finite_range _).bddAbove (i, k)

lemma readoutDiam_nonneg (e : V → E) : 0 ≤ readoutDiam e :=
  Real.iSup_nonneg fun _ => norm_nonneg _

/-- Rows of a readout matrix as vectors. -/
def row {v d : ℕ} (A : Matrix (Fin v) (Fin d) ℝ) (i : Fin v) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (A i)

/-- `logits` with matrix rows is the matrix-vector product. -/
lemma logits_row {v d : ℕ} (A : Matrix (Fin v) (Fin d) ℝ) (h : EuclideanSpace ℝ (Fin d)) :
    logits (row A) h = A.mulVec h.ofLp := by
  ext i
  simp [logits, row, PiLp.inner_apply, Matrix.mulVec, dotProduct]

variable {A : Type*} [PseudoMetricSpace A] {M : ℕ}

/-- `j` returns a nearest stored address. Its only input is the address `u`. -/
def IsNearest (q : Fin M → A) (j : A → Fin M) : Prop := ∀ u k, dist u (q (j u)) ≤ dist u (q k)

lemma nearest_nonempty [NeZero M] (q : Fin M → A) (u : A) [DecidablePred fun j =>
    ∀ k, dist u (q j) ≤ dist u (q k)] :
    (univ.filter fun j => ∀ k, dist u (q j) ≤ dist u (q k)).Nonempty := by
  obtain ⟨j, hj⟩ := Finite.exists_min fun j => dist u (q j)
  exact ⟨j, by simpa using hj⟩

open Classical in
/-- The nearest stored address, smallest index on ties. -/
noncomputable def nearest [NeZero M] (q : Fin M → A) (u : A) : Fin M :=
  (univ.filter fun j => ∀ k, dist u (q j) ≤ dist u (q k)).min' (nearest_nonempty q u)

lemma nearest_spec [NeZero M] (q : Fin M → A) : IsNearest q (nearest q) := by
  classical
  intro u
  have := Finset.min'_mem _ (nearest_nonempty q u)
  exact (Finset.mem_filter.1 this).2

/-- The selector `a(u)`: 1 at `j u`, 0 elsewhere. -/
def oneHot (j : A → Fin M) (u : A) : Fin M → ℝ := fun i => if i = j u then 1 else 0

lemma oneHot_support (j : A → Fin M) (u : A) :
    (univ.filter fun i => oneHot j u i ≠ 0).card = 1 := by
  simp [oneHot, Finset.filter_eq']

variable {X : Type*}

/-- `H(x) = G(x) + ∑ j, a_j(G(x)) c_j`. The correction reads `x` only through `G x`. -/
noncomputable def hybrid (G : X → E) (j : E → Fin M) (c : Fin M → E) (x : X) : E :=
  G x + ∑ i, oneHot j (G x) i • c i

lemma hybrid_eq (G : X → E) (j : E → Fin M) (c : Fin M → E) (x : X) :
    hybrid G j c x = G x + c (j (G x)) := by
  simp [hybrid, oneHot]

end Core

/-! ## A.1 Counting -/
section Counting

variable {𝒳 𝒴 𝒢 𝒞 : Type*} [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒢] [Fintype 𝒞]
  [DecidableEq 𝒳] [DecidableEq 𝒴] [DecidableEq 𝒢] [DecidableEq 𝒞]

/-- Injective encodings into (core, `k` values per input) force the counting bound. -/
theorem card_le_of_encoding {k : ℕ} (W : Finset (𝒳 → 𝒴)) (enc : W → 𝒢 × (𝒳 → Fin k → 𝒞))
    (h : Function.Injective enc) :
    W.card ≤ Fintype.card 𝒢 * Fintype.card 𝒞 ^ (k * Fintype.card 𝒳) := by
  have := Fintype.card_le_of_injective enc h
  simpa [Fintype.card_prod, Fintype.card_fun, pow_mul] using this

/-- **Counting bound**, `k` value slots per input, arbitrary fixed decoder. -/
theorem card_le_slots {k : ℕ} (dec : 𝒢 → 𝒳 → (Fin k → 𝒞) → 𝒴) (W : Finset (𝒳 → 𝒴))
    (h : ∀ F ∈ W, ∃ (g : 𝒢) (t : 𝒳 → Fin k → 𝒞), ∀ x, F x = dec g x (t x)) :
    W.card ≤ Fintype.card 𝒢 * Fintype.card 𝒞 ^ (k * Fintype.card 𝒳) := by
  choose g t ht using fun F : W => h F.1 F.2
  refine card_le_of_encoding W (fun F => (g F, t F)) fun F F' hFF => ?_
  simp only [Prod.mk.injEq] at hFF
  ext x
  rw [ht F x, ht F' x, hFF.1, hFF.2]

/-- The slot bound is attained, for every `𝒢`, `𝒞`, `k` and nonempty `𝒳`. -/
theorem card_slots_sharp [Nonempty 𝒳] (k : ℕ) :
    ∃ (dec : 𝒢 → 𝒳 → (Fin k → 𝒞) → 𝒢 × (Fin k → 𝒞)) (W : Finset (𝒳 → 𝒢 × (Fin k → 𝒞))),
      (∀ F ∈ W, ∃ (g : 𝒢) (t : 𝒳 → Fin k → 𝒞), ∀ x, F x = dec g x (t x)) ∧
      W.card = Fintype.card 𝒢 * Fintype.card 𝒞 ^ (k * Fintype.card 𝒳) := by
  refine ⟨fun g _ t => (g, t), univ.image fun q : 𝒢 × (𝒳 → Fin k → 𝒞) => fun x => (q.1, q.2 x),
    fun F hF => ?_, ?_⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hF
    exact ⟨q.1, q.2, fun _ => rfl⟩
  · rw [Finset.card_image_of_injective]
    · simp [Fintype.card_prod, pow_mul]
    · intro q q' hq
      have h1 := fun x => congrFun hq x
      simp only [Prod.mk.injEq] at h1
      exact Prod.ext (h1 (Classical.arbitrary 𝒳)).1 (funext fun x => (h1 x).2)

/-- At most `k` values: an unused slot needs its own symbol, so the base is `|𝒞| + 1`. -/
theorem card_le_at_most {k : ℕ} (dec : 𝒢 → 𝒳 → (Fin k → Option 𝒞) → 𝒴) (W : Finset (𝒳 → 𝒴))
    (h : ∀ F ∈ W, ∃ (g : 𝒢) (t : 𝒳 → Fin k → Option 𝒞), ∀ x, F x = dec g x (t x)) :
    W.card ≤ Fintype.card 𝒢 * (Fintype.card 𝒞 + 1) ^ (k * Fintype.card 𝒳) := by
  simpa using card_le_slots dec W h

/-- The bound with base `|𝒞|` is false for "at most `k`" when `0 ∉ 𝒞`: one core, one value, one input,
`k = 1`, and still two maps. -/
theorem at_most_literal_false :
    ∃ (C : Finset ℤ) (W : Finset (Unit → ℤ)),
      (∀ F ∈ W, ∃ S : Finset (Fin 1), S.card ≤ 1 ∧ ∃ c : Fin 1 → ℤ, (∀ i, c i ∈ C) ∧
        ∀ x, F x = 0 + ∑ i ∈ S, c i) ∧
      1 * C.card ^ (1 * Fintype.card Unit) < W.card := by
  refine ⟨{1}, {fun _ => 0, fun _ => 1}, ?_, ?_⟩
  · intro F hF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hF
    rcases hF with rfl | rfl
    · exact ⟨∅, by simp, fun _ => 1, by simp, by simp⟩
    · exact ⟨univ, by simp, fun _ => 1, by simp, by simp⟩
  · have : (fun _ : Unit => (0 : ℤ)) ≠ fun _ => 1 := fun h => by simpa using congrFun h ()
    rw [Finset.card_pair this]; simp

/-- With `0` in the alphabet, a sum of at most `k` entries is a sum of exactly `k`. -/
lemma pad_sum {Y I : Type*} [AddCommMonoid Y] [DecidableEq I] {C : Finset Y} (h0 : (0 : Y) ∈ C)
    (c : I → Y) (hc : ∀ i, c i ∈ C) (k : ℕ) (S : Finset I) (hS : S.card ≤ k) :
    ∃ t : Fin k → C, ∑ i, (t i : Y) = ∑ i ∈ S, c i := by
  induction k generalizing S with
  | zero => exact ⟨Fin.elim0, by simp [Finset.card_eq_zero.1 (Nat.le_zero.1 hS)]⟩
  | succ k ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨fun _ => ⟨0, h0⟩, by simp⟩
    · obtain ⟨t, ht⟩ := ih (S.erase a) (by rw [Finset.card_erase_of_mem ha]; omega)
      refine ⟨Fin.cons ⟨c a, hc a⟩ t, ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ht]
      exact Finset.add_sum_erase S c ha

/-- **Additive form.** `F = G_g + ∑_{i ∈ S x} c_i` with at most `k` active entries, entries from an alphabet `C ∋ 0`,
any table size `M` and any selector, even one that sees `F`. -/
theorem card_le_additive {Y : Type*} [AddCommMonoid Y] [DecidableEq Y] {k : ℕ} (G : 𝒢 → 𝒳 → Y)
    {C : Finset Y} (h0 : (0 : Y) ∈ C) (W : Finset (𝒳 → Y))
    (h : ∀ F ∈ W, ∃ (g : 𝒢) (M : ℕ) (S : 𝒳 → Finset (Fin M)) (c : Fin M → Y),
      (∀ x, (S x).card ≤ k) ∧ (∀ i, c i ∈ C) ∧ ∀ x, F x = G g x + ∑ i ∈ S x, c i) :
    W.card ≤ Fintype.card 𝒢 * C.card ^ (k * Fintype.card 𝒳) := by
  have key : ∀ F ∈ W, ∃ (g : 𝒢) (t : 𝒳 → Fin k → C), ∀ x, F x = G g x + ∑ i, (t x i : Y) := by
    intro F hF
    obtain ⟨g, M, S, c, hS, hc, hF⟩ := h F hF
    choose t ht using fun x => pad_sum h0 c hc k (S x) (hS x)
    exact ⟨g, t, fun x => by rw [hF, ht]⟩
  choose g t ht using fun F : W => key F.1 F.2
  have hinj : Function.Injective fun F : W => (g F, t F) := by
    intro F F' hFF
    simp only [Prod.mk.injEq] at hFF
    ext x
    rw [ht F x, ht F' x, hFF.1, hFF.2]
  have := Fintype.card_le_of_injective _ hinj
  simpa [Fintype.card_prod, Fintype.card_fun, pow_mul] using this

/-- **Barrier.** If the count is below `|𝒴|^|𝒳|`, some map is not representable with any table size, any
selector and any core of the family. -/
theorem exists_unrepresentable [AddCommMonoid 𝒴] {k : ℕ} (G : 𝒢 → 𝒳 → 𝒴) {C : Finset 𝒴}
    (h0 : (0 : 𝒴) ∈ C)
    (hlt : Fintype.card 𝒢 * C.card ^ (k * Fintype.card 𝒳) <
      Fintype.card 𝒴 ^ Fintype.card 𝒳) :
    ∃ F : 𝒳 → 𝒴, ∀ (g : 𝒢) (M : ℕ) (S : 𝒳 → Finset (Fin M)) (c : Fin M → 𝒴),
      (∀ x, (S x).card ≤ k) → (∀ i, c i ∈ C) → ∃ x, F x ≠ G g x + ∑ i ∈ S x, c i := by
  by_contra hcon
  push Not at hcon
  have := card_le_additive (k := k) G h0 (univ : Finset (𝒳 → 𝒴)) fun F _ => by
    obtain ⟨g, M, S, c, h1, h2, h3⟩ := hcon F
    exact ⟨g, M, S, c, h1, h2, h3⟩
  rw [Finset.card_univ, Fintype.card_fun] at this
  omega

/-- Index sets with at most `k` of `M` entries. -/
abbrev SubK (M k : ℕ) := {S : Finset (Fin M) // S.card ≤ k}

lemma card_subK (M k : ℕ) : Fintype.card (SubK M k) = ∑ i ∈ range (k + 1), M.choose i := by
  rw [Fintype.card_subtype, Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := range (k + 1))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have : (univ.filter fun S : Finset (Fin M) => S.card ≤ k).filter (fun S => S.card = i) =
        powersetCard i univ := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      have := Finset.mem_range.1 hi
      omega
    rw [this, Finset.card_powersetCard]; simp
  · intro S hS
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hS
    simpa [Nat.lt_succ_iff] using hS

/-- All entries touched by a selection. -/
abbrev touched {M k : ℕ} (S : 𝒳 → SubK M k) : Finset (Fin M) := univ.biUnion fun x => (S x).1

/-- The exact number of (selection, touched table) codes. -/
def sharedCount (𝒳 𝒞 : Type*) [Fintype 𝒳] [DecidableEq 𝒳] [Fintype 𝒞] (M k : ℕ) : ℕ :=
  ∑ S : 𝒳 → SubK M k, Fintype.card 𝒞 ^ (touched S).card

/-- What the decoder sees: the active index set and the entries on it. -/
abbrev Active (𝒞 : Type*) (M k : ℕ) := Σ S : SubK M k, (S.1 → 𝒞)

/-- Read the active entries at `x`. -/
def readActive {M k : ℕ} (S : 𝒳 → SubK M k) (c : touched S → 𝒞) (x : 𝒳) : Active 𝒞 M k :=
  ⟨S x, fun i => c ⟨i.1, Finset.mem_biUnion.2 ⟨x, Finset.mem_univ x, i.2⟩⟩⟩

lemma card_codes (M k : ℕ) : Fintype.card (𝒢 × (Σ S : 𝒳 → SubK M k, (touched S → 𝒞))) =
    Fintype.card 𝒢 * sharedCount 𝒳 𝒞 M k := by
  rw [Fintype.card_prod, Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_coe]
  rfl

/-- **Shared table of size `M`, sharp count.** -/
theorem card_le_shared {M k : ℕ} (dec : 𝒢 → 𝒳 → Active 𝒞 M k → 𝒴) (W : Finset (𝒳 → 𝒴))
    (h : ∀ F ∈ W, ∃ (g : 𝒢) (S : 𝒳 → SubK M k) (c : Fin M → 𝒞),
      ∀ x, F x = dec g x ⟨S x, fun i => c i.1⟩) :
    W.card ≤ Fintype.card 𝒢 * sharedCount 𝒳 𝒞 M k := by
  choose g S c hF using fun F : W => h F.1 F.2
  let enc : W → 𝒢 × (Σ S : 𝒳 → SubK M k, (touched S → 𝒞)) :=
    fun F => (g F, ⟨S F, fun i => c F i.1⟩)
  have hinj : Function.Injective enc := by
    intro F F' hFF
    have h1 : g F = g F' := congrArg Prod.fst hFF
    have h2 := congrArg Prod.snd hFF
    have h3 : ∀ x, readActive (S F) (fun i => c F i.1) x =
        readActive (S F') (fun i => c F' i.1) x := fun x =>
      congrArg (fun s : Σ S : 𝒳 → SubK M k, (touched S → 𝒞) => readActive s.1 s.2 x) h2
    ext x
    rw [hF F x, hF F' x, h1]
    exact congrArg _ (h3 x)
  have := Fintype.card_le_of_injective _ hinj
  rwa [Fintype.card_coe, card_codes] at this

/-- The sharp count is attained. -/
theorem card_shared_sharp [Nonempty 𝒳] [Nonempty 𝒞] (M k : ℕ) :
    ∃ (dec : 𝒢 → 𝒳 → Active 𝒞 M k → 𝒢 × Active 𝒞 M k) (W : Finset (𝒳 → 𝒢 × Active 𝒞 M k)),
      (∀ F ∈ W, ∃ (g : 𝒢) (S : 𝒳 → SubK M k) (c : Fin M → 𝒞),
        ∀ x, F x = dec g x ⟨S x, fun i => c i.1⟩) ∧
      W.card = Fintype.card 𝒢 * sharedCount 𝒳 𝒞 M k := by
  classical
  let f : 𝒢 × (Σ S : 𝒳 → SubK M k, (touched S → 𝒞)) → (𝒳 → 𝒢 × Active 𝒞 M k) :=
    fun q x => (q.1, readActive q.2.1 q.2.2 x)
  refine ⟨fun g _ a => (g, a), univ.image f, fun F hF => ?_, ?_⟩
  · obtain ⟨⟨g, S, c⟩, -, rfl⟩ := Finset.mem_image.1 hF
    refine ⟨g, S, fun i => if hi : i ∈ touched S then c ⟨i, hi⟩ else Classical.arbitrary 𝒞,
      fun x => ?_⟩
    simp only [f, readActive, Prod.mk.injEq, true_and]
    congr 1
    funext i
    rw [dite_eq_left (Finset.mem_biUnion.2 ⟨x, Finset.mem_univ x, i.2⟩)]
  · rw [Finset.card_image_of_injective]
    · rw [Finset.card_univ, card_codes]
    · rintro ⟨g, S, c⟩ ⟨g', S', c'⟩ hq
      have h0 := fun x => congrFun hq x
      simp only [f, readActive, Prod.mk.injEq, Sigma.mk.injEq] at h0
      obtain rfl : g = g' := (h0 (Classical.arbitrary 𝒳)).1
      obtain rfl : S = S' := funext fun x => (h0 x).2.1
      have : c = c' := by
        funext ⟨i, hi⟩
        obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.1 hi
        exact congrFun (eq_of_heq (h0 x).2.2) ⟨i, hx⟩
      rw [this]

/-- The closed form of the brief is an upper bound on the sharp count. -/
theorem sharedCount_le [Nonempty 𝒞] (M k : ℕ) :
    sharedCount 𝒳 𝒞 M k ≤
      Fintype.card 𝒞 ^ M * (∑ i ∈ range (k + 1), M.choose i) ^ Fintype.card 𝒳 := by
  calc sharedCount 𝒳 𝒞 M k ≤ ∑ _S : 𝒳 → SubK M k, Fintype.card 𝒞 ^ M := by
        refine Finset.sum_le_sum fun S _ => Nat.pow_le_pow_right Fintype.card_pos ?_
        simpa using Finset.card_le_univ (touched S)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, card_subK, smul_eq_mul, mul_comm]

/-- It is never attained once the table has an entry and the alphabet two values. -/
theorem sharedCount_lt {M : ℕ} (k : ℕ) (hM : 0 < M) (hC : 2 ≤ Fintype.card 𝒞) :
    sharedCount 𝒳 𝒞 M k <
      Fintype.card 𝒞 ^ M * (∑ i ∈ range (k + 1), M.choose i) ^ Fintype.card 𝒳 := by
  calc sharedCount 𝒳 𝒞 M k < ∑ _S : 𝒳 → SubK M k, Fintype.card 𝒞 ^ M := by
        refine Finset.sum_lt_sum (fun S _ => Nat.pow_le_pow_right (by omega) ?_)
          ⟨fun _ => ⟨∅, by simp⟩, Finset.mem_univ _, Nat.pow_lt_pow_right (by omega) ?_⟩
        · simpa using Finset.card_le_univ (touched S)
        · have h0 : touched (fun _ : 𝒳 => (⟨∅, by simp⟩ : SubK M k)) = ∅ := by
            ext i; simp [touched]
          rw [h0]; simpa using hM
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, card_subK, smul_eq_mul, mul_comm]

/-- The bound of the brief for a shared table. -/
theorem card_le_shared_brief [Nonempty 𝒞] {M k : ℕ} (dec : 𝒢 → 𝒳 → Active 𝒞 M k → 𝒴)
    (W : Finset (𝒳 → 𝒴))
    (h : ∀ F ∈ W, ∃ (g : 𝒢) (S : 𝒳 → SubK M k) (c : Fin M → 𝒞),
      ∀ x, F x = dec g x ⟨S x, fun i => c i.1⟩) :
    W.card ≤ Fintype.card 𝒢 * Fintype.card 𝒞 ^ M *
      (∑ i ∈ range (k + 1), M.choose i) ^ Fintype.card 𝒳 := by
  rw [mul_assoc]
  exact (card_le_shared dec W h).trans (Nat.mul_le_mul_left _ (sharedCount_le M k))

/-! ### Witness 1 -/

/-- Two cores on `Fin 3` with values in `ZMod 7`: the zero map and the inclusion. -/
def w1Core (g : Fin 2) (x : Fin 3) : ZMod 7 := if g = 0 then 0 else (x.1 : ZMod 7)

/-- Table values allowed in Witness 1. -/
def w1Alphabet : Finset (ZMod 7) := {0, 1}

lemma witness1_count :
    Fintype.card (Fin 2) * Fintype.card w1Alphabet ^ (2 * Fintype.card (Fin 3)) <
      Fintype.card (ZMod 7) ^ Fintype.card (Fin 3) := by
  have : Fintype.card w1Alphabet = 2 := by rw [Fintype.card_coe]; decide
  rw [this, ZMod.card]; simp

/-- **Witness 1.** `2·2^(2·3) = 128 < 343 = 7^3`, so some `F : Fin 3 → ZMod 7` has no exact form
`G(x) + ∑_{j ∈ S(G x)} c_j` with at most 2 active entries, for any table size `M`. -/
theorem witness1 :
    ∃ F : Fin 3 → ZMod 7, ∀ (g : Fin 2) (M : ℕ) (S : ZMod 7 → Finset (Fin M)) (c : Fin M → ZMod 7),
      (∀ u, (S u).card ≤ 2) → (∀ i, c i ∈ w1Alphabet) →
      ∃ x, F x ≠ w1Core g x + ∑ i ∈ S (w1Core g x), c i := by
  have h := witness1_count
  rw [Fintype.card_coe] at h
  obtain ⟨F, hF⟩ := exists_unrepresentable (k := 2) w1Core (C := w1Alphabet) (by decide) h
  exact ⟨F, fun g M S c h1 h2 => hF g M (fun x => S (w1Core g x)) c (fun x => h1 _) h2⟩

/-! ### Covering numbers of products -/

/-- **The flat covering number of a product can be smaller than the product of the covering numbers.** On the 7-cycle
with balls of radius 1, one factor needs 3 balls, yet 7 < 3·3 sup-balls cover the product. -/
theorem product_cover_can_be_smaller :
    (∀ S : Finset (ZMod 7), (∀ x, ∃ s ∈ S, x - s ∈ ({-1, 0, 1} : Finset (ZMod 7))) → 3 ≤ S.card) ∧
    ∃ T : Finset (ZMod 7 × ZMod 7), T.card = 7 ∧ ∀ x : ZMod 7 × ZMod 7, ∃ s ∈ T,
      x.1 - s.1 ∈ ({-1, 0, 1} : Finset (ZMod 7)) ∧ x.2 - s.2 ∈ ({-1, 0, 1} : Finset (ZMod 7)) := by
  constructor
  · intro S hS
    have h : (univ : Finset (ZMod 7)) ⊆ S.biUnion fun s => {s - 1, s, s + 1} := by
      intro x _
      obtain ⟨s, hs, hx⟩ := hS x
      refine Finset.mem_biUnion.2 ⟨s, hs, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with h | h | h
      · left; linear_combination h
      · right; left; linear_combination h
      · right; right; linear_combination h
    have h1 := (Finset.card_le_card h).trans Finset.card_biUnion_le
    have h2 : ∑ s ∈ S, ({s - 1, s, s + 1} : Finset (ZMod 7)).card ≤ ∑ _s ∈ S, 3 :=
      Finset.sum_le_sum fun s _ => Finset.card_le_three
    rw [Finset.card_univ, ZMod.card] at h1
    rw [Finset.sum_const, smul_eq_mul] at h2
    omega
  · exact ⟨univ.image fun t : ZMod 7 => (t, 3 * t), by decide, by decide⟩

end Counting

/-! ## A.2 One-sparse correction through a separated core -/
section Separation

variable {V : Type*} [Finite V] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : Type*} [PseudoMetricSpace X] {A : Type*} [PseudoMetricSpace A] {M : ℕ}

/-- Table error of nearest-address lookup: `(L/γ) ε`. The address map `g` only needs the lower bound. -/
lemma table_error {K : Set X} {g : X → A} {r : X → E} {γ L ε : ℝ} {p : Fin M → X} {j : A → Fin M}
    (hγ : 0 < γ) (hL : 0 ≤ L)
    (hg : ∀ x ∈ K, ∀ y ∈ K, γ * dist x y ≤ dist (g x) (g y))
    (hr : ∀ x ∈ K, ∀ y ∈ K, ‖r x - r y‖ ≤ L * dist x y)
    (hp : ∀ i, p i ∈ K) (hj : IsNearest (fun i => g (p i)) j)
    {x : X} (hx : x ∈ K) (hcov : ∃ i, dist (g x) (g (p i)) ≤ ε) :
    ‖r x - r (p (j (g x)))‖ ≤ L / γ * ε := by
  obtain ⟨i, hi⟩ := hcov
  have h1 : γ * dist x (p (j (g x))) ≤ ε := (hg x hx _ (hp _)).trans ((hj (g x) i).trans hi)
  have h2 : dist x (p (j (g x))) ≤ ε / γ := by rw [le_div_iff₀ hγ]; linarith
  calc _ ≤ L * dist x (p (j (g x))) := hr x hx _ (hp _)
    _ ≤ L * (ε / γ) := mul_le_mul_of_nonneg_left h2 hL
    _ = _ := by ring

/-- **A.2, per-coordinate form.** At any `x` whose margins beat `(L/γ) ε ‖e_{i*} - e_i‖`, the one-sparse hybrid
has the same unique maximiser as `F`. No bound at other points is used. -/
theorem one_sparse_pointwise {K : Set X} {F G : X → E} {e : V → E} {γ L ε : ℝ} {p : Fin M → X}
    {j : E → Fin M} (hγ : 0 < γ) (hL : 0 ≤ L)
    (hG : ∀ x ∈ K, ∀ y ∈ K, γ * dist x y ≤ dist (G x) (G y))
    (hr : ∀ x ∈ K, ∀ y ∈ K, ‖(F x - G x) - (F y - G y)‖ ≤ L * dist x y)
    (hp : ∀ i, p i ∈ K) (hj : IsNearest (fun i => G (p i)) j)
    {x : X} (hx : x ∈ K) (hcov : ∃ i, dist (G x) (G (p i)) ≤ ε) {i₀ : V}
    (hm : ∀ i, i ≠ i₀ → L * ε * ‖e i₀ - e i‖ < γ * ⟪F x, e i₀ - e i⟫_ℝ) :
    StrictArgmax (logits e (hybrid G j (fun i => F (p i) - G (p i)) x)) i₀ := by
  rw [strictArgmax_logits]
  intro i hi
  refine margin_perturb (h := F x) ?_
  have h1 := table_error (r := fun x => F x - G x) hγ hL hG hr hp hj hx hcov
  have h2 : F x - hybrid G j (fun i => F (p i) - G (p i)) x =
      (F x - G x) - (F (p (j (G x))) - G (p (j (G x)))) := by rw [hybrid_eq]; abel
  rw [h2]
  refine (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_lt ?_
  have := hm i hi
  rw [show L / γ * ε * ‖e i₀ - e i‖ = L * ε * ‖e i₀ - e i‖ / γ by ring, div_lt_iff₀ hγ]
  linarith

/-- **A.2, uniform form**, exactly as in the brief: `ε_G < γ Δ₀ / (L_r D_E)`. -/
theorem one_sparse_exact {K : Set X} {F G : X → E} {e : V → E} {istar : X → V} {γ L ε Δ₀ : ℝ}
    {p : Fin M → X} {j : E → Fin M} (hγ : 0 < γ) (hL : 0 ≤ L)
    (hG : ∀ x ∈ K, ∀ y ∈ K, γ * dist x y ≤ dist (G x) (G y))
    (hr : ∀ x ∈ K, ∀ y ∈ K, ‖(F x - G x) - (F y - G y)‖ ≤ L * dist x y)
    (hΔ : ∀ x ∈ K, ∀ i, i ≠ istar x → Δ₀ ≤ ⟪F x, e (istar x) - e i⟫_ℝ)
    (hp : ∀ i, p i ∈ K) (hcov : ∀ x ∈ K, ∃ i, dist (G x) (G (p i)) ≤ ε)
    (hj : IsNearest (fun i => G (p i)) j) (hε : ε < γ * Δ₀ / (L * readoutDiam e)) :
    ∀ x ∈ K, StrictArgmax (logits e (hybrid G j (fun i => F (p i) - G (p i)) x)) (istar x) := by
  intro x hx
  have hε0 : 0 ≤ ε := by obtain ⟨i, hi⟩ := hcov x hx; exact dist_nonneg.trans hi
  have hLD : 0 < L * readoutDiam e := by
    rcases (mul_nonneg hL (readoutDiam_nonneg e)).eq_or_lt with h | h
    · rw [← h, div_zero] at hε; linarith
    · exact h
  rw [lt_div_iff₀ hLD] at hε
  refine one_sparse_pointwise hγ hL hG hr hp hj hx (hcov x hx) fun i hi => ?_
  calc L * ε * ‖e (istar x) - e i‖ ≤ L * ε * readoutDiam e :=
        mul_le_mul_of_nonneg_left (norm_le_readoutDiam e _ _) (mul_nonneg hL hε0)
    _ < γ * Δ₀ := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (hΔ x hx i hi) hγ.le

/-- **A.2, infimum form**: `ε_G < (γ/L_r) inf_{x, i ≠ i*} Δ_i(x) / ‖e_{i*} - e_i‖`. -/
theorem one_sparse_exact_inf {K : Set X} {F G : X → E} {e : V → E} {istar : X → V} {γ L ε : ℝ}
    {p : Fin M → X} {j : E → Fin M} (hγ : 0 < γ) (hL : 0 ≤ L)
    (hG : ∀ x ∈ K, ∀ y ∈ K, γ * dist x y ≤ dist (G x) (G y))
    (hr : ∀ x ∈ K, ∀ y ∈ K, ‖(F x - G x) - (F y - G y)‖ ≤ L * dist x y)
    (hF : ∀ x ∈ K, StrictArgmax (logits e (F x)) (istar x))
    (hp : ∀ i, p i ∈ K) (hcov : ∀ x ∈ K, ∃ i, dist (G x) (G (p i)) ≤ ε)
    (hj : IsNearest (fun i => G (p i)) j)
    (hε : ε < γ / L * ⨅ q : {q : X × V // q.1 ∈ K ∧ q.2 ≠ istar q.1},
      ⟪F q.1.1, e (istar q.1.1) - e q.1.2⟫_ℝ / ‖e (istar q.1.1) - e q.1.2‖) :
    ∀ x ∈ K, StrictArgmax (logits e (hybrid G j (fun i => F (p i) - G (p i)) x)) (istar x) := by
  intro x hx
  have hε0 : 0 ≤ ε := by obtain ⟨i, hi⟩ := hcov x hx; exact dist_nonneg.trans hi
  have hL' : 0 < L := by
    rcases hL.eq_or_lt with h | h
    · rw [← h, div_zero, zero_mul] at hε; linarith
    · exact h
  refine one_sparse_pointwise hγ hL hG hr hp hj hx (hcov x hx) fun i hi => ?_
  have hpos : 0 < ⟪F x, e (istar x) - e i⟫_ℝ := strictArgmax_logits.1 (hF x hx) i hi
  have hn : 0 < ‖e (istar x) - e i‖ := by
    rw [norm_pos_iff]; intro h0; rw [h0, inner_zero_right] at hpos; exact lt_irrefl _ hpos
  have hbdd : BddBelow (Set.range fun q : {q : X × V // q.1 ∈ K ∧ q.2 ≠ istar q.1} =>
      ⟪F q.1.1, e (istar q.1.1) - e q.1.2⟫_ℝ / ‖e (istar q.1.1) - e q.1.2‖) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact div_nonneg (strictArgmax_logits.1 (hF _ q.2.1) _ q.2.2).le (norm_nonneg _)
  have h1 := ciInf_le hbdd ⟨(x, i), hx, hi⟩
  have h2 : ε < γ / L * (⟪F x, e (istar x) - e i⟫_ℝ / ‖e (istar x) - e i‖) :=
    hε.trans_le (mul_le_mul_of_nonneg_left h1 (div_nonneg hγ.le hL))
  rw [div_mul_div_comm, lt_div_iff₀ (mul_pos hL' hn)] at h2
  linarith

/-! ### The exact threshold -/

/-- Two points whose core values are `ε`-close share the decision once `(γ + L) ε D < 2 γ Δ₀`. -/
lemma decision_const_of_close {K : Set X} {F G : X → E} {e : V → E} {istar : X → V}
    {γ L ε Δ₀ : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L)
    (hG : ∀ x ∈ K, ∀ y ∈ K, γ * dist x y ≤ dist (G x) (G y))
    (hr : ∀ x ∈ K, ∀ y ∈ K, ‖(F x - G x) - (F y - G y)‖ ≤ L * dist x y)
    (hΔ : ∀ x ∈ K, ∀ i, i ≠ istar x → Δ₀ ≤ ⟪F x, e (istar x) - e i⟫_ℝ)
    {x y : X} (hx : x ∈ K) (hy : y ∈ K) (hxy : dist (G x) (G y) ≤ ε)
    (hε : (γ + L) * ε * readoutDiam e < 2 * γ * Δ₀) : istar x = istar y := by
  by_contra hne
  have h1 := hΔ x hx _ (Ne.symm hne)
  have h2 := hΔ y hy _ hne
  have h3 : ⟪F x - F y, e (istar x) - e (istar y)⟫_ℝ ≤
      ‖F x - F y‖ * ‖e (istar x) - e (istar y)‖ := real_inner_le_norm _ _
  have h4 : ⟪F x - F y, e (istar x) - e (istar y)⟫_ℝ =
      ⟪F x, e (istar x) - e (istar y)⟫_ℝ + ⟪F y, e (istar y) - e (istar x)⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right]; ring
  have h5 : γ * ‖F x - F y‖ ≤ (γ + L) * ε := by
    have a : F x - F y = (G x - G y) + ((F x - G x) - (F y - G y)) := by abel
    have b : ‖F x - F y‖ ≤ dist (G x) (G y) + L * dist x y := by
      rw [a, dist_eq_norm]; exact (norm_add_le _ _).trans (add_le_add le_rfl (hr x hx y hy))
    have c := hG x hx y hy
    nlinarith [mul_le_mul_of_nonneg_left b hγ.le, mul_le_mul_of_nonneg_left c hL,
      mul_le_mul_of_nonneg_left hxy hL, mul_le_mul_of_nonneg_left hxy hγ.le]
  have hD := norm_le_readoutDiam e (istar x) (istar y)
  have hε0 : 0 ≤ ε := dist_nonneg.trans hxy
  have h6 : γ * (‖F x - F y‖ * ‖e (istar x) - e (istar y)‖) ≤ (γ + L) * ε * readoutDiam e := by
    rw [← mul_assoc]
    exact mul_le_mul h5 hD (norm_nonneg _) (by positivity)
  nlinarith

/-- **Improved uniform threshold** `ε_G < γ Δ₀ / (min(L_r, (γ+L_r)/2) D_E)`. It equals the brief's for `L_r ≤ γ` and
is strictly larger for `L_r > γ`. -/
theorem one_sparse_exact_improved {K : Set X} {F G : X → E} {e : V → E} {istar : X → V}
    {γ L ε Δ₀ : ℝ} {p : Fin M → X} {j : E → Fin M} (hγ : 0 < γ) (hL : 0 ≤ L)
    (hG : ∀ x ∈ K, ∀ y ∈ K, γ * dist x y ≤ dist (G x) (G y))
    (hr : ∀ x ∈ K, ∀ y ∈ K, ‖(F x - G x) - (F y - G y)‖ ≤ L * dist x y)
    (hΔ : ∀ x ∈ K, ∀ i, i ≠ istar x → Δ₀ ≤ ⟪F x, e (istar x) - e i⟫_ℝ)
    (hp : ∀ i, p i ∈ K) (hcov : ∀ x ∈ K, ∃ i, dist (G x) (G (p i)) ≤ ε)
    (hj : IsNearest (fun i => G (p i)) j)
    (hε : min L ((γ + L) / 2) * ε * readoutDiam e < γ * Δ₀) :
    ∀ x ∈ K, StrictArgmax (logits e (hybrid G j (fun i => F (p i) - G (p i)) x)) (istar x) := by
  intro x hx
  have hε0 : 0 ≤ ε := by obtain ⟨i, hi⟩ := hcov x hx; exact dist_nonneg.trans hi
  have hD := readoutDiam_nonneg e
  rcases le_total L γ with hc | hc
  · rw [min_eq_left (by linarith)] at hε
    refine one_sparse_pointwise hγ hL hG hr hp hj hx (hcov x hx) fun i hi => ?_
    calc L * ε * ‖e (istar x) - e i‖ ≤ L * ε * readoutDiam e :=
          mul_le_mul_of_nonneg_left (norm_le_readoutDiam e _ _) (mul_nonneg hL hε0)
      _ < γ * Δ₀ := hε
      _ ≤ _ := mul_le_mul_of_nonneg_left (hΔ x hx i hi) hγ.le
  · rw [min_eq_right (by linarith)] at hε
    obtain ⟨i₁, hi₁⟩ := hcov x hx
    have hclose : dist (G x) (G (p (j (G x)))) ≤ ε := (hj (G x) i₁).trans hi₁
    have hsame := decision_const_of_close hγ hL hG hr hΔ hx (hp (j (G x))) hclose (by linarith)
    have hεD : ε * readoutDiam e < Δ₀ := by
      have : γ * (ε * readoutDiam e) ≤ (γ + L) / 2 * ε * readoutDiam e := by
        rw [mul_assoc _ ε]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact lt_of_mul_lt_mul_left (this.trans_lt hε) hγ.le
    rw [strictArgmax_logits, hsame]
    intro i hi
    refine margin_perturb (h := F (p (j (G x)))) ?_
    have h2 : F (p (j (G x))) - hybrid G j (fun i => F (p i) - G (p i)) x =
        G (p (j (G x))) - G x := by rw [hybrid_eq]; abel
    rw [h2, ← dist_eq_norm, dist_comm]
    calc _ ≤ ε * readoutDiam e :=
          mul_le_mul hclose (norm_le_readoutDiam e _ _) (norm_nonneg _) hε0
      _ < Δ₀ := hεD
      _ ≤ _ := hΔ _ (hp _) i hi

end Separation

section SeparationB

variable {V : Type*} [Finite V] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : Type*} [PseudoMetricSpace X] {A : Type*} [PseudoMetricSpace A] {M : ℕ}

/-- **The improved threshold is optimal for every `γ, L, Δ₀, D > 0`.** At equality it fails: two points, one
centre, all hypotheses true, and `F(x₁)`'s label is not a strict maximiser of the hybrid. -/
theorem threshold_optimal {γ L Δ₀ D : ℝ} (hγ : 0 < γ) (hL : 0 < L) (hΔ₀ : 0 < Δ₀) (hD : 0 < D) :
    ∃ (x₁ : ℝ) (F G : ℝ → ℝ) (e : Fin 2 → ℝ) (istar : ℝ → Fin 2),
      readoutDiam e = D ∧
      (∀ x ∈ ({0, x₁} : Set ℝ), ∀ y ∈ ({0, x₁} : Set ℝ), γ * dist x y ≤ dist (G x) (G y)) ∧
      (∀ x ∈ ({0, x₁} : Set ℝ), ∀ y ∈ ({0, x₁} : Set ℝ),
        ‖(F x - G x) - (F y - G y)‖ ≤ L * dist x y) ∧
      (∀ x ∈ ({0, x₁} : Set ℝ), ∀ i, i ≠ istar x → Δ₀ ≤ ⟪F x, e (istar x) - e i⟫_ℝ) ∧
      (∀ x ∈ ({0, x₁} : Set ℝ), dist (G x) (G 0) ≤ γ * Δ₀ / (min L ((γ + L) / 2) * D)) ∧
      ¬ StrictArgmax (logits e (hybrid G (fun _ => (0 : Fin 1)) (fun _ => F 0 - G 0) x₁))
        (istar x₁) := by
  have hdiam : readoutDiam (![D / 2, -(D / 2)] : Fin 2 → ℝ) = D := by
    refine le_antisymm (Real.iSup_le ?_ hD.le) ?_
    · rintro ⟨i, k⟩
      have h1 : |-(D / 2) - D / 2| = D := by
        rw [show -(D / 2) - D / 2 = -D by ring, abs_neg, abs_of_pos hD]
      fin_cases i <;> fin_cases k <;> simp [abs_of_pos hD, hD.le, h1]
    · have := norm_le_readoutDiam (![D / 2, -(D / 2)] : Fin 2 → ℝ) 0 1
      simpa [abs_of_pos hD] using this
  rcases le_total L γ with hc | hc
  · -- `L ≤ γ`: the core drifts towards the wrong class and the residual compensates
    set x₁ := Δ₀ / (L * D) with hx₁
    have hx : 0 < x₁ := by positivity
    have hxD : L * x₁ * D = Δ₀ := by rw [hx₁]; field_simp
    refine ⟨x₁, fun x => (L - γ) * x + (Δ₀ / D + (γ - L) * x₁), fun x => -γ * x,
      ![D / 2, -(D / 2)], fun _ => 0, hdiam, ?_, ?_, ?_, ?_, ?_⟩
    · intro x _ y _
      rw [Real.dist_eq, Real.dist_eq, show -γ * x - -γ * y = -γ * (x - y) by ring, abs_mul, abs_neg,
        abs_of_pos hγ]
    · intro x _ y _
      have h1 : (L - γ) * x + (Δ₀ / D + (γ - L) * x₁) - -γ * x -
          ((L - γ) * y + (Δ₀ / D + (γ - L) * x₁) - -γ * y) = L * (x - y) := by ring
      rw [Real.dist_eq, Real.norm_eq_abs, h1, abs_mul, abs_of_pos hL]
    · intro x hxm i hi
      have hi1 : i = 1 := by simp only [ne_eq] at hi; omega
      subst hi1
      have hxle : x ≤ x₁ := by rcases hxm with rfl | rfl <;> linarith
      have : ⟪(L - γ) * x + (Δ₀ / D + (γ - L) * x₁),
          (![D / 2, -(D / 2)] : Fin 2 → ℝ) 0 - (![D / 2, -(D / 2)] : Fin 2 → ℝ) 1⟫_ℝ =
          Δ₀ + D * ((γ - L) * (x₁ - x)) := by
        simp; field_simp; ring
      rw [this]
      have : 0 ≤ D * ((γ - L) * (x₁ - x)) :=
        mul_nonneg hD.le (mul_nonneg (by linarith) (by linarith))
      linarith
    · intro x hxm
      rw [min_eq_left (by linarith), Real.dist_eq]
      have hb : |x| ≤ x₁ := by rcases hxm with rfl | rfl <;> simp [abs_of_pos, hx, hx.le]
      rw [show -γ * x - -γ * 0 = -γ * x by ring, abs_mul, abs_neg, abs_of_pos hγ,
        mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hb hγ.le
    · rw [strictArgmax_logits]
      push Not
      refine ⟨1, by simp, ?_⟩
      rw [hybrid_eq]
      have : -γ * x₁ + ((L - γ) * 0 + (Δ₀ / D + (γ - L) * x₁) - -γ * 0) = 0 := by
        have : Δ₀ / D = L * x₁ := by rw [← hxD]; field_simp
        rw [this]; ring
      rw [this, inner_zero_left]
  · -- `L ≥ γ`: the two points have different labels
    set x₁ := 2 * Δ₀ / ((γ + L) * D) with hx₁
    have hs : 0 < γ + L := by linarith
    have hx : 0 < x₁ := by positivity
    have hxD : (γ + L) * x₁ * D = 2 * Δ₀ := by rw [hx₁]; field_simp
    refine ⟨x₁, fun x => (γ + L) * x - Δ₀ / D, fun x => γ * x,
      ![D / 2, -(D / 2)], fun x => if x = 0 then 1 else 0, hdiam, ?_, ?_, ?_, ?_, ?_⟩
    · intro x _ y _
      rw [Real.dist_eq, Real.dist_eq, show γ * x - γ * y = γ * (x - y) by ring, abs_mul,
        abs_of_pos hγ]
    · intro x _ y _
      have h1 : (γ + L) * x - Δ₀ / D - γ * x - ((γ + L) * y - Δ₀ / D - γ * y) = L * (x - y) := by
        ring
      rw [Real.dist_eq, Real.norm_eq_abs, h1, abs_mul, abs_of_pos hL]
    · intro x hxm i hi
      rcases hxm with rfl | rfl
      · have hi1 : i = 0 := by simp at hi; omega
        subst hi1
        simp only [ite_true]
        apply le_of_eq
        simp; field_simp; ring
      · have hi1 : i = 1 := by simp [hx.ne'] at hi; omega
        subst hi1
        simp only [hx.ne', ite_false]
        apply le_of_eq
        have : (γ + L) * x₁ = 2 * Δ₀ / D := by rw [← hxD]; field_simp
        simp only [this]
        simp; field_simp; ring
    · intro x hxm
      rw [min_eq_right (by linarith), Real.dist_eq]
      have hb : |x| ≤ x₁ := by rcases hxm with rfl | rfl <;> simp [abs_of_pos, hx, hx.le]
      rw [show γ * x - γ * 0 = γ * x by ring, abs_mul, abs_of_pos hγ]
      refine (mul_le_mul_of_nonneg_left hb hγ.le).trans (le_of_eq ?_)
      rw [hx₁]; field_simp
    · rw [strictArgmax_logits]
      push Not
      refine ⟨1, by simp [hx.ne'], ?_⟩
      rw [hybrid_eq]
      simp only [hx.ne', ite_false]
      have h1 : γ * x₁ ≤ Δ₀ / D := by
        rw [le_div_iff₀ hD]; nlinarith [mul_pos hx hD]
      have : γ * x₁ + ((γ + L) * 0 - Δ₀ / D - γ * 0) ≤ 0 := by linarith
      simp
      nlinarith

end SeparationB

section SeparationC

variable {V : Type*} [Finite V] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : Type*} [PseudoMetricSpace X] {A : Type*} [PseudoMetricSpace A] {M : ℕ}

/-! ### What non-oracle addressing really requires -/

/-- **Exact criterion.** Some correction computed from `G x` alone preserves every decision iff the decision is
constant on the fibres of `G`. Separation of `G` is sufficient, not necessary. -/
theorem nonoracle_iff {K : Set X} {F G : X → E} {e : V → E} {istar : X → V}
    (hF : ∀ x ∈ K, StrictArgmax (logits e (F x)) (istar x)) :
    (∃ φ : E → E, ∀ x ∈ K, StrictArgmax (logits e (G x + φ (G x))) (istar x)) ↔
      ∀ x ∈ K, ∀ y ∈ K, G x = G y → istar x = istar y := by
  classical
  constructor
  · rintro ⟨φ, hφ⟩ x hx y hy hxy
    have h1 := hφ x hx
    rw [hxy] at h1
    exact h1.unique (hφ y hy)
  · intro h
    refine ⟨fun u => if hu : ∃ y ∈ K, G y = u then F hu.choose - u else 0, fun x hx => ?_⟩
    have hu : ∃ y ∈ K, G y = G x := ⟨x, hx, rfl⟩
    simp only [hu, dite_true, add_sub_cancel]
    rw [h x hx _ hu.choose_spec.1 hu.choose_spec.2.symm]
    exact hF _ hu.choose_spec.1

/-- One large stored vector beats a bounded core. -/
lemma boost {e : V → E} {i₀ : V} {f u : E} {Δ₀ R t : ℝ}
    (hf : ∀ i, i ≠ i₀ → Δ₀ ≤ ⟪f, e i₀ - e i⟫_ℝ) (hu : ‖u‖ ≤ R) (ht0 : 0 ≤ t)
    (ht : R * readoutDiam e < t * Δ₀) : StrictArgmax (logits e (u + t • f)) i₀ := by
  rw [strictArgmax_logits]
  intro i hi
  rw [inner_add_left, inner_smul_left]
  have h1 : -(R * readoutDiam e) ≤ ⟪u, e i₀ - e i⟫_ℝ := by
    have a := abs_real_inner_le_norm u (e i₀ - e i)
    have b : ‖u‖ * ‖e i₀ - e i‖ ≤ R * readoutDiam e :=
      mul_le_mul hu (norm_le_readoutDiam e _ _) (norm_nonneg _) ((norm_nonneg _).trans hu)
    linarith [neg_abs_le ⟪u, e i₀ - e i⟫_ℝ]
  have h2 : t * Δ₀ ≤ t * ⟪f, e i₀ - e i⟫_ℝ := mul_le_mul_of_nonneg_left (hf i hi) ht0
  simp only [conj_trivial]
  linarith

/-- **"Depends only on `G x`" does not bound complexity.** With an injective bounded core, `|V|` entries and one
active term are always enough, because the selector itself can hold the decision. The restriction that has content is
nearest-address lookup. -/
theorem selector_can_hide_decision [Nonempty V] {K : Set X} {F G : X → E} {e : V → E} {istar : X → V}
    {Δ₀ R : ℝ} (hΔ₀ : 0 < Δ₀)
    (hΔ : ∀ x ∈ K, ∀ i, i ≠ istar x → Δ₀ ≤ ⟪F x, e (istar x) - e i⟫_ℝ)
    (hR : ∀ x ∈ K, ‖G x‖ ≤ R) (hinj : Set.InjOn G K) :
    ∃ (a : E → V) (c : V → E), ∀ x ∈ K, StrictArgmax (logits e (G x + c (a (G x)))) (istar x) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨fun _ => Classical.arbitrary V, fun _ => 0, by simp⟩
  · have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR x₀ hx₀)
    set t := (R * readoutDiam e + 1) / Δ₀ with ht
    have ht0 : 0 ≤ t := by have := readoutDiam_nonneg e; positivity
    have htΔ : R * readoutDiam e < t * Δ₀ := by rw [ht]; field_simp; linarith
    refine ⟨fun u => if hu : ∃ y ∈ K, G y = u then istar hu.choose else istar x₀,
      fun i => if hi : ∃ y ∈ K, istar y = i then t • F hi.choose else 0, fun x hx => ?_⟩
    have hu : ∃ y ∈ K, G y = G x := ⟨x, hx, rfl⟩
    have hux : hu.choose = x := hinj hu.choose_spec.1 hx hu.choose_spec.2
    simp only [hu, dite_true, hux]
    have hi : ∃ y ∈ K, istar y = istar x := ⟨x, hx, rfl⟩
    simp only [hi, dite_true]
    refine boost (fun i hne => ?_) (hR x hx) ht0 htΔ
    have := hΔ _ hi.choose_spec.1 i (by rw [hi.choose_spec.2]; exact hne)
    rwa [hi.choose_spec.2] at this

/-! ### Connected domains -/

/-- **On a connected domain the decision is constant** as soon as `F` is continuous and the maximiser is unique
everywhere. In particular on `[0,1]` and `[0,1]^B`. -/
theorem decision_const_of_connected {K : Set X} (hK : IsPreconnected K) {F : X → E} {e : V → E}
    {istar : X → V} (hFc : ContinuousOn F K)
    (hF : ∀ x ∈ K, StrictArgmax (logits e (F x)) (istar x)) :
    ∀ x ∈ K, ∀ y ∈ K, istar x = istar y := by
  let _ : TopologicalSpace V := ⊥
  have : DiscreteTopology V := ⟨rfl⟩
  have hc : ContinuousOn istar K := by
    intro x hx
    have h1 : ∀ᶠ y in nhdsWithin x K, ∀ i, i ≠ istar x → 0 < ⟪F y, e (istar x) - e i⟫_ℝ := by
      rw [Filter.eventually_all]
      intro i
      by_cases hi : i = istar x
      · exact Filter.Eventually.of_forall fun _ h => absurd hi h
      · have hcont : ContinuousWithinAt (fun y => ⟪F y, e (istar x) - e i⟫_ℝ) K x :=
          (hFc x hx).inner continuousWithinAt_const
        filter_upwards [hcont.eventually_const_lt (strictArgmax_logits.1 (hF x hx) i hi)] with y hy _
          using hy
    have h2 : istar =ᶠ[nhdsWithin x K] fun _ => istar x := by
      filter_upwards [h1, self_mem_nhdsWithin] with y hy hyK
      exact (hF y hyK).unique (strictArgmax_logits.2 hy)
    exact (continuousWithinAt_const (b := istar x)).congr_of_eventuallyEq h2 rfl
  intro x hx y hy
  exact hK.constant hc hx hy

/-- **On a compact connected domain one stored vector suffices**, whatever `P` is. -/
theorem one_entry_of_connected {K : Set X} (hK : IsPreconnected K) (hKc : IsCompact K)
    {F G : X → E} {e : V → E} {istar : X → V} (hFc : ContinuousOn F K) (hGc : ContinuousOn G K)
    (hF : ∀ x ∈ K, StrictArgmax (logits e (F x)) (istar x)) :
    ∃ c : E, ∀ x ∈ K, StrictArgmax (logits e (G x + c)) (istar x) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, by simp⟩
  obtain ⟨R, hR⟩ := hKc.exists_bound_of_continuousOn hGc
  have hpos := strictArgmax_logits.1 (hF x₀ hx₀)
  obtain ⟨Δ₀, hΔ₀, hΔ⟩ : ∃ Δ₀ > 0, ∀ i, i ≠ istar x₀ → Δ₀ ≤ ⟪F x₀, e (istar x₀) - e i⟫_ℝ := by
    have := Fintype.ofFinite V
    classical
    rcases (univ.filter fun i => i ≠ istar x₀).eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun i hi => ?_⟩
      have : i ∈ univ.filter fun i => i ≠ istar x₀ := by simp [hi]
      rw [h] at this; simp at this
    · obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image _ (fun i => ⟪F x₀, e (istar x₀) - e i⟫_ℝ) h
      exact ⟨_, hpos m (by simpa using hm), fun i hi => hmin i (by simp [hi])⟩
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR x₀ hx₀)
  refine ⟨((R * readoutDiam e + 1) / Δ₀) • F x₀, fun x hx => ?_⟩
  rw [decision_const_of_connected hK hFc hF x hx x₀ hx₀]
  refine boost hΔ (hR x hx) (by have := readoutDiam_nonneg e; positivity) ?_
  field_simp; linarith

/-! ### One finite table for every `P` -/

lemma exists_net {K : Set X} (hK : IsCompact K) (hne : K.Nonempty) {g : X → A}
    (hg : ContinuousOn g K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (p : Fin (n + 1) → X), (∀ i, p i ∈ K) ∧ ∀ x ∈ K, ∃ i, dist (g x) (g (p i)) ≤ ε := by
  obtain ⟨t, hts, htf, hcov⟩ := (hK.image_of_continuousOn hg).finite_cover_balls hε
  obtain ⟨n, f, -, hf⟩ := htf.fin_param
  have hmem : ∀ i, f i ∈ g '' K := fun i => hts (hf ▸ Set.mem_range_self i)
  choose q hqK hq using hmem
  have hcov' : ∀ x ∈ K, ∃ i, dist (g x) (g (q i)) ≤ ε := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := Set.mem_iUnion₂.1 (hcov (Set.mem_image_of_mem g hx))
    rw [← hf] at hu
    obtain ⟨i, rfl⟩ := hu
    exact ⟨i, by rw [hq]; exact (Metric.mem_ball.1 hxu).le⟩
  obtain ⟨x₀, hx₀⟩ := hne
  cases n with
  | zero => exact absurd (hcov' x₀ hx₀) (by rintro ⟨i, -⟩; exact i.elim0)
  | succ n => exact ⟨n, q, hqK, hcov'⟩

/-- **`M` and the centres do not depend on `P`.** For a compact domain and fixed `γ, L, Δ₀`, one finite set of
centres works for every target in the family at once. -/
theorem exists_table_uniform_in_P {K : Set X} (hK : IsCompact K) (hne : K.Nonempty) {G : X → E}
    {e : V → E} {γ L Δ₀ : ℝ} (hγ : 0 < γ) (hL : 0 < L) (hΔ₀ : 0 < Δ₀) (hD : 0 < readoutDiam e)
    (hGc : ContinuousOn G K) (hG : ∀ x ∈ K, ∀ y ∈ K, γ * dist x y ≤ dist (G x) (G y)) :
    ∃ (n : ℕ) (p : Fin (n + 1) → X), ∀ (F : ℕ → X → E) (istar : ℕ → X → V),
      (∀ P, ∀ x ∈ K, ∀ y ∈ K, ‖(F P x - G x) - (F P y - G y)‖ ≤ L * dist x y) →
      (∀ P, ∀ x ∈ K, ∀ i, i ≠ istar P x → Δ₀ ≤ ⟪F P x, e (istar P x) - e i⟫_ℝ) →
      ∀ P, ∀ x ∈ K, StrictArgmax (logits e (hybrid G (nearest fun i => G (p i))
        (fun i => F P (p i) - G (p i)) x)) (istar P x) := by
  have hthr : 0 < γ * Δ₀ / (L * readoutDiam e) := by positivity
  obtain ⟨n, p, hp, hcov⟩ := exists_net hK hne hGc (half_pos hthr)
  exact ⟨n, p, fun F istar hr hΔ P => one_sparse_exact hγ hL.le hG (hr P) (hΔ P) hp hcov
    (nearest_spec _) (half_lt_self hthr)⟩

end SeparationC

/-! ## B.1 Factored tables -/
section Factored

variable {V : Type*} [Finite V] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : ℕ} {Xf : Fin B → Type*} [∀ b, PseudoMetricSpace (Xf b)]
  {Af : Fin B → Type*} [∀ b, PseudoMetricSpace (Af b)] {N : Fin B → ℕ}

/-- All stored entries of the `B` factor tables. -/
abbrev TableIdx {B : ℕ} (N : Fin B → ℕ) := Σ b, Fin (N b)

lemma card_tableIdx (N : Fin B → ℕ) : Fintype.card (TableIdx N) = ∑ b, N b := by simp

/-- The factored selector: `q b` reads the `b`-th address out of the core value `u`. -/
def factoredSel (q : ∀ b, E → Af b) (j : ∀ b, Af b → Fin (N b)) (u : E) : TableIdx N → ℝ :=
  fun s => oneHot (j s.1) (q s.1 u) s.2

/-- Exactly `B` active entries at every input. -/
lemma factoredSel_support (q : ∀ b, E → Af b) (j : ∀ b, Af b → Fin (N b)) (u : E) :
    (univ.filter fun s => factoredSel q j u s ≠ 0).card = B := by
  calc _ = ∑ b, (univ.filter fun i => oneHot (j b) (q b u) i ≠ 0).card := by
        simp only [Finset.card_filter]
        exact Fintype.sum_sigma _
    _ = B := by
        simp only [oneHot_support, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one]

/-- `H(x) = G(x) + ∑_{(b,i)} a_{b,i}(G(x)) c_{b,i}`. -/
noncomputable def factoredHybrid (G : (∀ b, Xf b) → E) (q : ∀ b, E → Af b)
    (j : ∀ b, Af b → Fin (N b)) (c : ∀ b, Fin (N b) → E) (x : ∀ b, Xf b) : E :=
  G x + ∑ s : TableIdx N, factoredSel q j (G x) s • c s.1 s.2

lemma factoredHybrid_eq (G : (∀ b, Xf b) → E) (q : ∀ b, E → Af b)
    (j : ∀ b, Af b → Fin (N b)) (c : ∀ b, Fin (N b) → E) (x : ∀ b, Xf b) :
    factoredHybrid G q j c x = G x + ∑ b, c b (j b (q b (G x))) := by
  simp [factoredHybrid, factoredSel, oneHot, Fintype.sum_sigma]

variable {K : ∀ b, Set (Xf b)} {G : (∀ b, Xf b) → E} {g : ∀ b, Xf b → Af b} {q : ∀ b, E → Af b}
  {r : ∀ b, Xf b → E} {p : ∀ b, Fin (N b) → Xf b} {j : ∀ b, Af b → Fin (N b)}
  {γ L ε : Fin B → ℝ} {e : V → E}

/-- **B.1, per-coordinate form.** -/
theorem factored_pointwise (hγ : ∀ b, 0 < γ b) (hL : ∀ b, 0 ≤ L b)
    (hg : ∀ b, ∀ x ∈ K b, ∀ y ∈ K b, γ b * dist x y ≤ dist (g b x) (g b y))
    (hr : ∀ b, ∀ x ∈ K b, ∀ y ∈ K b, ‖r b x - r b y‖ ≤ L b * dist x y)
    (hp : ∀ b i, p b i ∈ K b) (hcov : ∀ b, ∀ x ∈ K b, ∃ i, dist (g b x) (g b (p b i)) ≤ ε b)
    (hj : ∀ b, IsNearest (fun i => g b (p b i)) (j b))
    {x : ∀ b, Xf b} (hx : ∀ b, x b ∈ K b) (hq : ∀ b, q b (G x) = g b (x b)) {i₀ : V}
    (hm : ∀ i, i ≠ i₀ → (∑ b, L b / γ b * ε b) * ‖e i₀ - e i‖ <
      ⟪G x + ∑ b, r b (x b), e i₀ - e i⟫_ℝ) :
    StrictArgmax (logits e (factoredHybrid G q j (fun b i => r b (p b i)) x)) i₀ := by
  rw [strictArgmax_logits]
  intro i hi
  refine margin_perturb (h := G x + ∑ b, r b (x b)) ((mul_le_mul_of_nonneg_right ?_
    (norm_nonneg _)).trans_lt (hm i hi))
  rw [factoredHybrid_eq, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [hq b]
  exact table_error (hγ b) (hL b) (hg b) (hr b) (hp b) (hj b) (hx b) (hcov b _ (hx b))

/-- **B.1, uniform form.** `∑ (L_b/γ_b) ε_b < Δ₀ / D_E` gives exact decisions on all of `S ⊆ ∏ K_b`. -/
theorem factored_exact {S : Set (∀ b, Xf b)} {istar : (∀ b, Xf b) → V} {Δ₀ : ℝ}
    (hγ : ∀ b, 0 < γ b) (hL : ∀ b, 0 ≤ L b) (hε : ∀ b, 0 ≤ ε b)
    (hg : ∀ b, ∀ x ∈ K b, ∀ y ∈ K b, γ b * dist x y ≤ dist (g b x) (g b y))
    (hr : ∀ b, ∀ x ∈ K b, ∀ y ∈ K b, ‖r b x - r b y‖ ≤ L b * dist x y)
    (hp : ∀ b i, p b i ∈ K b) (hcov : ∀ b, ∀ x ∈ K b, ∃ i, dist (g b x) (g b (p b i)) ≤ ε b)
    (hj : ∀ b, IsNearest (fun i => g b (p b i)) (j b))
    (hS : ∀ x ∈ S, ∀ b, x b ∈ K b) (hq : ∀ x ∈ S, ∀ b, q b (G x) = g b (x b))
    (hΔ : ∀ x ∈ S, ∀ i, i ≠ istar x → Δ₀ ≤ ⟪G x + ∑ b, r b (x b), e (istar x) - e i⟫_ℝ)
    (hsum : ∑ b, L b / γ b * ε b < Δ₀ / readoutDiam e) :
    ∀ x ∈ S, StrictArgmax (logits e (factoredHybrid G q j (fun b i => r b (p b i)) x))
      (istar x) := by
  intro x hx
  have h0 : 0 ≤ ∑ b, L b / γ b * ε b :=
    Finset.sum_nonneg fun b _ => mul_nonneg (div_nonneg (hL b) (hγ b).le) (hε b)
  have hD : 0 < readoutDiam e := by
    rcases (readoutDiam_nonneg e).eq_or_lt with h | h
    · rw [← h, div_zero] at hsum; linarith
    · exact h
  rw [lt_div_iff₀ hD] at hsum
  refine factored_pointwise hγ hL hg hr hp hcov hj (hS x hx) (hq x hx) fun i hi => ?_
  exact (mul_le_mul_of_nonneg_left (norm_le_readoutDiam e _ _) h0).trans_lt
    (hsum.trans_le (hΔ x hx i hi))

/-! ### Table sizes -/

lemma sum_prod_aux : ∀ (n : ℕ) (N : Fin (n + 1) → ℕ), (∀ b, 2 ≤ N b) →
    ∑ b, N b ≤ ∏ b, N b ∧ 2 ≤ ∏ b, N b ∧ (∏ b, N b = 2 → n = 0)
  | 0, N, h => by simpa using h 0
  | n + 1, N, h => by
    obtain ⟨h1, h2, -⟩ := sum_prod_aux n (fun b => N b.succ) fun b => h _
    have h0 := h 0
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
    have h4 : N 0 + ∏ b : Fin (n + 1), N b.succ ≤ N 0 * ∏ b : Fin (n + 1), N b.succ :=
      Nat.add_le_mul h0 h2
    have h5 := Nat.mul_le_mul h0 h2
    exact ⟨by omega, by omega, fun h => by omega⟩

/-- **Exact size comparison.** For `B ≥ 2` and `N_b ≥ 2`, `∑ N_b < ∏ N_b` except when `B = 2` and `N = (2,2)`, where
both are 4. -/
theorem sum_lt_prod_iff {B : ℕ} (hB : 2 ≤ B) (N : Fin B → ℕ) (h : ∀ b, 2 ≤ N b) :
    ∑ b, N b < ∏ b, N b ↔ ¬ (B = 2 ∧ ∀ b, N b = 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, B = n + 2 := ⟨B - 2, by omega⟩
  constructor
  · rintro hlt ⟨hn, hN⟩
    obtain rfl : n = 0 := by omega
    simp [hN] at hlt
  · intro hne
    obtain ⟨h1, h2, h3⟩ := sum_prod_aux n (fun b => N b.succ) fun b => h _
    have h0 := h 0
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
    by_contra hcon
    push Not at hcon
    generalize hP : ∏ b : Fin (n + 1), N b.succ = P at *
    have hle : N 0 * P ≤ N 0 + P := by omega
    have hN0 : N 0 = 2 := by nlinarith
    have hP2 : P = 2 := by rw [hN0] at hle; omega
    obtain rfl : n = 0 := h3 hP2
    refine hne ⟨rfl, fun b => ?_⟩
    have h1' : N 1 = P := by rw [← hP]; simp
    fin_cases b
    · exact hN0
    · exact h1'.trans hP2

/-- `B m < m^B` for `B ≥ 2`, `m ≥ 3`. -/
theorem mul_lt_pow {B m : ℕ} (hB : 2 ≤ B) (hm : 3 ≤ m) : B * m < m ^ B := by
  have := (sum_lt_prod_iff hB (fun _ => m) fun _ => by omega).2 fun h => by
    have := h.2 ⟨0, by omega⟩; omega
  simpa using this

/-! ### Grids on `[0,1]` and the exact flat covering number of the cube -/

/-- Midpoint grid. -/
noncomputable def grid (m : ℕ) (i : Fin m) : ℝ := (2 * (i : ℝ) + 1) / (2 * m)

lemma grid_mem {m : ℕ} (i : Fin m) : grid m i ∈ Set.Icc (0 : ℝ) 1 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast i.pos
  have hi : (i : ℝ) + 1 ≤ m := by exact_mod_cast i.2
  have h0 : (0 : ℝ) ≤ i := by positivity
  constructor
  · unfold grid; positivity
  · unfold grid; rw [div_le_one (by positivity)]; linarith

lemma grid_cover {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ i, |x - grid m i| ≤ 1 / (2 * m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have key : ∀ i : Fin m, (i : ℝ) ≤ x * m → x * m ≤ i + 1 → |x - grid m i| ≤ 1 / (2 * m) := by
    intro i h1 h2
    have : x - grid m i = (2 * (x * m) - 2 * i - 1) / (2 * m) := by unfold grid; field_simp; ring
    rw [this, abs_div, abs_of_pos (show (0 : ℝ) < 2 * m by positivity)]
    refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (by positivity) <;> linarith
  have hxm : 0 ≤ x * m := mul_nonneg hx.1 hm0.le
  by_cases h : ⌊x * m⌋₊ < m
  · exact ⟨⟨_, h⟩, key _ (Nat.floor_le hxm) (Nat.lt_floor_add_one _).le⟩
  · have h1 : (m : ℝ) ≤ x * m := (Nat.cast_le.2 (not_lt.1 h)).trans (Nat.floor_le hxm)
    have h2 : x * m ≤ m := by nlinarith [hx.2]
    have hcast : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub hm]; simp
    exact ⟨⟨m - 1, by omega⟩, key _ (by simp only [hcast]; linarith) (by simp only [hcast]; linarith)⟩

/-- `S` covers the cube `[0,1]^B` to sup-radius `ρ`. -/
def CoversCube (B : ℕ) (S : Finset (Fin B → ℝ)) (ρ : ℝ) : Prop :=
  ∀ x : Fin B → ℝ, (∀ b, x b ∈ Set.Icc (0 : ℝ) 1) → ∃ s ∈ S, ∀ b, |x b - s b| ≤ ρ

/-- **Any** flat cover of the cube at the resolution of the `m`-point grid needs `m^B` centres. -/
theorem cube_cover_lower {B m : ℕ} (hm : 1 ≤ m) (S : Finset (Fin B → ℝ))
    (hS : CoversCube B S (1 / (2 * m))) : m ^ B ≤ S.card := by
  classical
  let pt : (Fin B → Fin m) → Fin B → ℝ := fun i b => (i b : ℝ) / (m - 1)
  have hpt : ∀ i b, pt i b ∈ Set.Icc (0 : ℝ) 1 := by
    intro i b
    have h1 : ((i b : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast (i b).2
    have h0 : (0 : ℝ) ≤ (i b : ℕ) := by positivity
    exact ⟨div_nonneg h0 (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩
  choose s hsS hs using fun i => hS (pt i) (hpt i)
  have hinj : Function.Injective fun i => (⟨s i, hsS i⟩ : S) := by
    intro i i' hii
    have hs' : s i = s i' := congrArg Subtype.val hii
    funext b
    by_contra hne
    have hne' : (i b : ℕ) ≠ (i' b : ℕ) := fun h => hne (Fin.ext h)
    have hm2 : 2 ≤ m := by have := (i b).2; have := (i' b).2; omega
    have hm1 : (0 : ℝ) < m - 1 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      linarith
    have hm0 : (0 : ℝ) < m := by linarith
    have h1 : |pt i b - pt i' b| ≤ 1 / m := by
      have a := hs i b
      have b' := hs i' b
      rw [← hs'] at b'
      rw [abs_le] at a b' ⊢
      have : (1 : ℝ) / m = 1 / (2 * m) + 1 / (2 * m) := by field_simp; norm_num
      rw [this]
      constructor <;> linarith [a.1, a.2, b'.1, b'.2]
    have h2 : (1 : ℝ) ≤ |((i b : ℕ) : ℝ) - ((i' b : ℕ) : ℝ)| := by
      have : (1 : ℤ) ≤ |((i b : ℕ) : ℤ) - ((i' b : ℕ) : ℤ)| := Int.one_le_abs (by omega)
      exact_mod_cast this
    have h3 : |pt i b - pt i' b| = |((i b : ℕ) : ℝ) - ((i' b : ℕ) : ℝ)| / (m - 1) := by
      simp only [pt]; rw [← sub_div, abs_div, abs_of_pos hm1]
    rw [h3, div_le_div_iff₀ hm1 hm0] at h1
    nlinarith
  have := Fintype.card_le_of_injective _ hinj
  simpa [Fintype.card_fun] using this

/-- The product grid attains it, so `m^B` is the exact flat covering number. -/
theorem cube_cover_attained {B m : ℕ} (hm : 1 ≤ m) :
    ∃ S : Finset (Fin B → ℝ), CoversCube B S (1 / (2 * m)) ∧ S.card = m ^ B := by
  classical
  refine ⟨univ.image fun (i : Fin B → Fin m) b => grid m (i b), fun x hx => ?_, ?_⟩
  · choose i hi using fun b => grid_cover hm (hx b)
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩
  · rw [Finset.card_image_of_injective]
    · simp
    · intro i i' h
      funext b
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
      have h1 := congrFun h b
      simp only [grid] at h1
      rw [div_left_inj₀ (by positivity)] at h1
      have : ((i b : ℕ) : ℝ) = (i' b : ℕ) := by linarith
      exact Fin.ext (by exact_mod_cast this)

end Factored

/-! ## B.2 Multi-stage composition -/
section Stages

variable {V : Type*} [Finite V] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `h_0 = x`, `h_{b+1} = Φ_b(h_b)`. -/
def orbit (Φ : ℕ → E → E) (x : E) : ℕ → E
  | 0 => x
  | n + 1 => Φ n (orbit Φ x n)

/-- The error budget `δ_0 = 0`, `δ_{b+1} = K_b δ_b + η_b`. -/
def budget (K η : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => K n * budget K η n + η n

/-- **Closed form**: `δ_B = ∑_{b<B} η_b ∏_{b<c<B} K_c`. -/
theorem budget_closed (K η : ℕ → ℝ) (B : ℕ) :
    budget K η B = ∑ b ∈ range B, η b * ∏ c ∈ Ico (b + 1) B, K c := by
  induction B with
  | zero => simp [budget]
  | succ B ih =>
    rw [budget, ih, Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, mul_one,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.prod_Ico_succ_top (by have := Finset.mem_range.1 hb; omega)]
    ring

lemma budget_nonneg {K η : ℕ → ℝ} {B : ℕ} (hK : ∀ b < B, 0 ≤ K b) (hη : ∀ b < B, 0 ≤ η b) :
    ∀ b ≤ B, 0 ≤ budget K η b
  | 0, _ => le_rfl
  | n + 1, h => add_nonneg (mul_nonneg (hK n h) (budget_nonneg hK hη n (by omega))) (hη n h)

/-- Discrete Grönwall. -/
lemma gronwall {K η err : ℕ → ℝ} {B : ℕ} (hK : ∀ b < B, 0 ≤ K b) (h0 : err 0 ≤ 0)
    (hstep : ∀ b < B, err (b + 1) ≤ K b * err b + η b) : ∀ b ≤ B, err b ≤ budget K η b
  | 0, _ => h0
  | n + 1, h => (hstep n h).trans (by
      rw [budget]
      exact add_le_add (mul_le_mul_of_nonneg_left (gronwall hK h0 hstep n (by omega)) (hK n h))
        le_rfl)

/-- **B.2, first reading**: `Φ_b = g_b + r_b` is `K_b`-Lipschitz and the table error is measured at the state the
hybrid is actually in. Both are needed only on a tube of radius `δ_b` around the exact orbit. -/
theorem stage_error {Φ Ψ : ℕ → E → E} {K η : ℕ → ℝ} {B : ℕ} {S : ℕ → Set E} {x : E}
    (hK : ∀ b < B, 0 ≤ K b) (hη : ∀ b < B, 0 ≤ η b)
    (htube : ∀ b < B, ∀ u, ‖u - orbit Φ x b‖ ≤ budget K η b → u ∈ S b)
    (hLip : ∀ b < B, ∀ u ∈ S b, ∀ v ∈ S b, ‖Φ b u - Φ b v‖ ≤ K b * ‖u - v‖)
    (htab : ∀ b < B, ∀ u ∈ S b, ‖Ψ b u - Φ b u‖ ≤ η b) :
    ∀ b ≤ B, ‖orbit Ψ x b - orbit Φ x b‖ ≤ budget K η b
  | 0, _ => by simp [orbit, budget]
  | n + 1, h => by
    have ih := stage_error hK hη htube hLip htab n (by omega)
    have h1 : orbit Ψ x n ∈ S n := htube n h _ ih
    have h2 : orbit Φ x n ∈ S n :=
      htube n h _ (by simpa using budget_nonneg hK hη n (by omega))
    have h3 : orbit Ψ x (n + 1) - orbit Φ x (n + 1) =
        (Φ n (orbit Ψ x n) - Φ n (orbit Φ x n)) + (Ψ n (orbit Ψ x n) - Φ n (orbit Ψ x n)) := by
      simp only [orbit]; abel
    rw [h3, budget]
    refine (norm_add_le _ _).trans (add_le_add ?_ (htab n h _ h1))
    exact (hLip n h _ h1 _ h2).trans (mul_le_mul_of_nonneg_left ih (hK n h))

/-- **B.2, second reading**: only `g_b` is `K_b`-Lipschitz; then the table error must be measured against the residual
at the *exact* state. -/
theorem stage_error_core {g r c : ℕ → E → E} {K η : ℕ → ℝ} {B : ℕ} {x : E}
    (hK : ∀ b < B, 0 ≤ K b)
    (hLip : ∀ b < B, ‖g b (orbit (fun b u => g b u + c b u) x b) -
      g b (orbit (fun b u => g b u + r b u) x b)‖ ≤
        K b * ‖orbit (fun b u => g b u + c b u) x b - orbit (fun b u => g b u + r b u) x b‖)
    (htab : ∀ b < B, ‖c b (orbit (fun b u => g b u + c b u) x b) -
      r b (orbit (fun b u => g b u + r b u) x b)‖ ≤ η b) :
    ∀ b ≤ B, ‖orbit (fun b u => g b u + c b u) x b - orbit (fun b u => g b u + r b u) x b‖ ≤
      budget K η b := by
  refine gronwall (err := fun b => ‖orbit (fun b u => g b u + c b u) x b -
    orbit (fun b u => g b u + r b u) x b‖) hK (by simp [orbit]) fun b hb => ?_
  have h3 : orbit (fun b u => g b u + c b u) x (b + 1) - orbit (fun b u => g b u + r b u) x (b + 1) =
      (g b (orbit (fun b u => g b u + c b u) x b) - g b (orbit (fun b u => g b u + r b u) x b)) +
      (c b (orbit (fun b u => g b u + c b u) x b) - r b (orbit (fun b u => g b u + r b u) x b)) := by
    simp only [orbit]; abel
  simp only [h3]
  exact (norm_add_le _ _).trans (add_le_add (hLip b hb) (htab b hb))

/-- The bound cannot be improved given only `K` and `η`: some stages attain it, and with the margin equal to the bound
the decision is lost. -/
theorem stage_bound_optimal (K η : ℕ → ℝ) (hK : ∀ b, 0 ≤ K b) (hη : ∀ b, 0 ≤ η b) (B : ℕ)
    (hB : 1 ≤ B) :
    ∃ Φ Ψ : ℕ → ℝ → ℝ, (∀ b u v, ‖Φ b u - Φ b v‖ ≤ K b * ‖u - v‖) ∧
      (∀ b u, ‖Ψ b u - Φ b u‖ ≤ η b) ∧
      ‖orbit Ψ 0 B - orbit Φ 0 B‖ = budget K η B ∧
      logits (![1, 0] : Fin 2 → ℝ) (orbit Φ 0 B) 0 - logits (![1, 0] : Fin 2 → ℝ) (orbit Φ 0 B) 1 =
        budget K η B ∧
      ¬ StrictArgmax (logits (![1, 0] : Fin 2 → ℝ) (orbit Ψ 0 B)) 0 := by
  set β := budget K η B
  let Φ : ℕ → ℝ → ℝ := fun b u => K b * u + if b + 1 = B then β else 0
  let Ψ : ℕ → ℝ → ℝ := fun b u => Φ b u - η b
  have h1 : ∀ b, b < B → orbit Φ 0 b = 0 := by
    intro b
    induction b with
    | zero => intro _; rfl
    | succ b ih =>
      intro hb
      have : b + 1 ≠ B := by omega
      simp [orbit, Φ, ih (by omega), this]
  have h2 : orbit Φ 0 B = β := by
    obtain ⟨n, rfl⟩ : ∃ n, B = n + 1 := ⟨B - 1, by omega⟩
    have h0 := h1 n (by omega)
    simp only [orbit, h0]
    simp [Φ]
  have h3 : ∀ b, orbit Ψ 0 b = orbit Φ 0 b - budget K η b := by
    intro b
    induction b with
    | zero => simp [orbit, budget]
    | succ b ih => simp only [orbit, Ψ, Φ, budget, ih]; ring
  have h4 : orbit Ψ 0 B = 0 := by rw [h3, h2]; exact sub_self _
  refine ⟨Φ, Ψ, fun b u v => ?_, fun b u => ?_, ?_, ?_, ?_⟩
  · have : Φ b u - Φ b v = K b * (u - v) := by simp only [Φ]; ring
    rw [this, norm_mul, Real.norm_of_nonneg (hK b)]
  · have : Ψ b u - Φ b u = -η b := by simp only [Ψ]; ring
    rw [this, norm_neg, Real.norm_of_nonneg (hη b)]
  · rw [h4, h2, zero_sub, norm_neg,
      Real.norm_of_nonneg (budget_nonneg (fun b _ => hK b) (fun b _ => hη b) B le_rfl)]
  · simp [logits, h2]
  · intro h
    have := h 1 (by simp)
    simp [logits, h4] at this

/-- **B.2 with real tables.** Nearest-address tables of radius `ε_b` at every stage, address read from `g_b(ĥ_b)` only,
one active entry per stage. Under `(∑_b (L_b/γ_b) ε_b ∏_{c>b} K_c) ‖e_{i*} - e_i‖ < Δ_i(x)` the `B`-stage hybrid
keeps the decision of the exact composition. -/
theorem stages_exact {N : ℕ → ℕ} {g r : ℕ → E → E} {p : ∀ b, Fin (N b) → E}
    {j : ∀ b, E → Fin (N b)} {γ L ε K : ℕ → ℝ} {B : ℕ} {S : ℕ → Set E} {x : E} {e : V → E} {i₀ : V}
    (hγ : ∀ b < B, 0 < γ b) (hL : ∀ b < B, 0 ≤ L b) (hε : ∀ b < B, 0 ≤ ε b) (hK : ∀ b < B, 0 ≤ K b)
    (hg : ∀ b < B, ∀ u ∈ S b, ∀ v ∈ S b, γ b * dist u v ≤ dist (g b u) (g b v))
    (hr : ∀ b < B, ∀ u ∈ S b, ∀ v ∈ S b, ‖r b u - r b v‖ ≤ L b * dist u v)
    (hLip : ∀ b < B, ∀ u ∈ S b, ∀ v ∈ S b, ‖(g b u + r b u) - (g b v + r b v)‖ ≤ K b * ‖u - v‖)
    (hp : ∀ b < B, ∀ i, p b i ∈ S b)
    (hcov : ∀ b < B, ∀ u ∈ S b, ∃ i, dist (g b u) (g b (p b i)) ≤ ε b)
    (hj : ∀ b < B, IsNearest (fun i => g b (p b i)) (j b))
    (htube : ∀ b < B, ∀ u, ‖u - orbit (fun b u => g b u + r b u) x b‖ ≤
      budget K (fun b => L b / γ b * ε b) b → u ∈ S b)
    (hm : ∀ i, i ≠ i₀ → (∑ b ∈ range B, L b / γ b * ε b * ∏ c ∈ Ico (b + 1) B, K c) *
      ‖e i₀ - e i‖ < ⟪orbit (fun b u => g b u + r b u) x B, e i₀ - e i⟫_ℝ) :
    ‖orbit (fun b => hybrid (g b) (j b) fun i => r b (p b i)) x B -
        orbit (fun b u => g b u + r b u) x B‖ ≤
      ∑ b ∈ range B, L b / γ b * ε b * ∏ c ∈ Ico (b + 1) B, K c ∧
    StrictArgmax (logits e (orbit (fun b => hybrid (g b) (j b) fun i => r b (p b i)) x B)) i₀ := by
  have key := stage_error (Ψ := fun b => hybrid (g b) (j b) fun i => r b (p b i)) hK
    (fun b hb => mul_nonneg (div_nonneg (hL b hb) (hγ b hb).le) (hε b hb)) htube hLip
    (fun b hb u hu => by
      rw [hybrid_eq, add_sub_add_left_eq_sub, norm_sub_rev]
      exact table_error (hγ b hb) (hL b hb) (hg b hb) (hr b hb) (hp b hb) (hj b hb) hu
        (hcov b hb u hu)) B le_rfl
  rw [budget_closed] at key
  refine ⟨key, strictArgmax_logits.2 fun i hi => ?_⟩
  refine margin_perturb (h := orbit (fun b u => g b u + r b u) x B) ?_
  rw [norm_sub_rev]
  exact (mul_le_mul_of_nonneg_right key (norm_nonneg _)).trans_lt (hm i hi)

/-- Total active support over `B` stages is exactly `B`. -/
lemma stages_support {N : ℕ → ℕ} (j : ∀ b, E → Fin (N b)) (u : ℕ → E) (B : ℕ) :
    ∑ b ∈ range B, (univ.filter fun i => oneHot (j b) (u b) i ≠ 0).card = B := by
  simp [oneHot_support]

/-! ### Adjoint form -/

/-- Apply stages `b, b+1, …, b+n-1`. -/
def run (Φ : ℕ → E → E) : ℕ → ℕ → E → E
  | _, 0, h => h
  | b, n + 1, h => run Φ (b + 1) n (Φ b h)

lemma run_orbit (Φ : ℕ → E → E) (x : E) : ∀ n b, run Φ b n (orbit Φ x b) = orbit Φ x (b + n)
  | 0, _ => rfl
  | n + 1, b => by
    have := run_orbit Φ x n (b + 1)
    rw [run, show b + (n + 1) = b + 1 + n by omega, ← this]; rfl

/-- What the local error at stage `b` becomes after the remaining exact stages. -/
def carried (Φ Ψ : ℕ → E → E) (x : E) (B b : ℕ) : E :=
  run Φ (b + 1) (B - (b + 1)) (Ψ b (orbit Ψ x b)) - run Φ (b + 1) (B - (b + 1)) (Φ b (orbit Ψ x b))

/-- **Exact error identity** (no inequality): the final error is the sum of the carried local errors. -/
theorem error_telescope (Φ Ψ : ℕ → E → E) (x : E) (B : ℕ) :
    orbit Ψ x B - orbit Φ x B = ∑ b ∈ range B, carried Φ Ψ x B b := by
  have h := Finset.sum_range_sub (fun b => run Φ b (B - b) (orbit Ψ x b)) B
  have h0 : run Φ 0 (B - 0) (orbit Ψ x 0) = orbit Φ x B := by
    have := run_orbit Φ x B 0
    simpa [orbit] using this
  simp only [Nat.sub_self] at h
  rw [h0] at h
  rw [show orbit Ψ x B = run Φ B 0 (orbit Ψ x B) from rfl, ← h]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb' := Finset.mem_range.1 hb
  rw [carried, show B - b = (B - (b + 1)) + 1 by omega]
  rfl

/-- **Exact decision criterion** for the composition: an equivalence, coordinate by coordinate. -/
theorem stages_iff (Φ Ψ : ℕ → E → E) (x : E) (B : ℕ) (e : V → E) (i₀ : V) :
    StrictArgmax (logits e (orbit Ψ x B)) i₀ ↔ ∀ i, i ≠ i₀ →
      -∑ b ∈ range B, ⟪carried Φ Ψ x B b, e i₀ - e i⟫_ℝ < ⟪orbit Φ x B, e i₀ - e i⟫_ℝ := by
  rw [strictArgmax_logits]
  refine forall₂_congr fun i _ => ?_
  have : orbit Ψ x B = orbit Φ x B + ∑ b ∈ range B, carried Φ Ψ x B b := by
    rw [← error_telescope]; abel
  rw [this, inner_add_left, sum_inner]
  constructor <;> intro h <;> linarith

/-- **Adjoint margin inequality.** `Λ b i` is a Lipschitz constant of the scalar map "run the remaining stages, then
read `e_{i*} - e_i`" along the hybrid orbit. It can always be taken at most `(∏_{c>b} K_c) ‖e_{i*} - e_i‖`. -/
theorem stages_adjoint {Φ Ψ : ℕ → E → E} {x : E} {B : ℕ} {e : V → E} {i₀ : V} {Λ : ℕ → V → ℝ}
    {η : ℕ → ℝ} (hΛ0 : ∀ b < B, ∀ i, 0 ≤ Λ b i)
    (hΛ : ∀ b < B, ∀ i, |⟪carried Φ Ψ x B b, e i₀ - e i⟫_ℝ| ≤
      Λ b i * ‖Ψ b (orbit Ψ x b) - Φ b (orbit Ψ x b)‖)
    (hη : ∀ b < B, ‖Ψ b (orbit Ψ x b) - Φ b (orbit Ψ x b)‖ ≤ η b)
    (hm : ∀ i, i ≠ i₀ → ∑ b ∈ range B, Λ b i * η b < ⟪orbit Φ x B, e i₀ - e i⟫_ℝ) :
    StrictArgmax (logits e (orbit Ψ x B)) i₀ := by
  rw [stages_iff Φ Ψ]
  intro i hi
  refine lt_of_le_of_lt ?_ (hm i hi)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun b hb => ?_
  have hb' := Finset.mem_range.1 hb
  exact (neg_le_abs _).trans ((hΛ b hb' i).trans
    (mul_le_mul_of_nonneg_left (hη b hb') (hΛ0 b hb' i)))

end Stages

/-! ## B.3 Sparse patches in readout space -/
section Patch

variable {V : Type*} [Fintype V] [DecidableEq V] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {X : Type*} [PseudoMetricSpace X] {M : ℕ}

/-- **B.3.** If the decision is constant on each cell and `i*(x)` is among the top `s+1` core logits, one patch per cell
with at most `min s 1` nonzero coordinates restores every decision. -/
theorem sparse_patch {K : Set X} {G : X → E} {e : V → E} {istar : X → V} {p : Fin M → X}
    {j : E → Fin M} {R : ℝ} {s : ℕ} (hR : ∀ x ∈ K, ‖G x‖ ≤ R)
    (hcell : ∀ x ∈ K, istar x = istar (p (j (G x))))
    (htop : ∀ x ∈ K, (univ.filter fun k => k ≠ istar x ∧
      logits e (G x) (istar x) ≤ logits e (G x) k).card ≤ s) :
    ∃ u : Fin M → V → ℝ, (∀ i, (univ.filter fun k => u i k ≠ 0).card ≤ min s 1) ∧
      ∀ x ∈ K, StrictArgmax (logits e (G x) + u (j (G x))) (istar x) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · refine ⟨fun _ _ => 0, by simp, fun x hx k hk => ?_⟩
    have h := Finset.card_eq_zero.1 (Nat.le_zero.1 (htop x hx))
    have : k ∉ univ.filter fun k => k ≠ istar x ∧
      logits e (G x) (istar x) ≤ logits e (G x) k := by rw [h]; simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at this
    simpa using this hk
  · refine ⟨fun i => Pi.single (istar (p i)) (R * readoutDiam e + 1), fun i => ?_,
      fun x hx k hk => ?_⟩
    · rw [min_eq_right hs]
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.single_apply, ne_eq,
        ite_eq_right_iff, Classical.not_imp] at ha hb
      rw [ha.1, hb.1]
    · rw [hcell x hx] at hk ⊢
      set i₀ := istar (p (j (G x)))
      have h2 : (Pi.single i₀ (R * readoutDiam e + 1) : V → ℝ) i₀ = R * readoutDiam e + 1 :=
        Pi.single_eq_same _ _
      have h3 : (Pi.single i₀ (R * readoutDiam e + 1) : V → ℝ) k = 0 := Pi.single_eq_of_ne hk _
      change logits e (G x) k + (Pi.single i₀ (R * readoutDiam e + 1) : V → ℝ) k <
        logits e (G x) i₀ + (Pi.single i₀ (R * readoutDiam e + 1) : V → ℝ) i₀
      rw [h2, h3]
      have h1 : logits e (G x) k - logits e (G x) i₀ ≤ R * readoutDiam e := by
        rw [logits, logits, ← inner_sub_right]
        exact (real_inner_le_norm _ _).trans (mul_le_mul (hR x hx) (norm_le_readoutDiam e _ _)
          (norm_nonneg _) ((norm_nonneg _).trans (hR x hx)))
      linarith

/-- **B.3 on covered cells.** The hypotheses of A.2 with `(γ + L) ε D_E < 2 γ Δ₀` make cells decision-constant. -/
theorem sparse_patch_covered {K : Set X} {F G : X → E} {e : V → E} {istar : X → V} {γ L ε Δ₀ R : ℝ}
    {p : Fin M → X} {j : E → Fin M} {s : ℕ} (hγ : 0 < γ) (hL : 0 ≤ L)
    (hG : ∀ x ∈ K, ∀ y ∈ K, γ * dist x y ≤ dist (G x) (G y))
    (hr : ∀ x ∈ K, ∀ y ∈ K, ‖(F x - G x) - (F y - G y)‖ ≤ L * dist x y)
    (hΔ : ∀ x ∈ K, ∀ i, i ≠ istar x → Δ₀ ≤ ⟪F x, e (istar x) - e i⟫_ℝ)
    (hp : ∀ i, p i ∈ K) (hcov : ∀ x ∈ K, ∃ i, dist (G x) (G (p i)) ≤ ε)
    (hj : IsNearest (fun i => G (p i)) j) (hε : (γ + L) * ε * readoutDiam e < 2 * γ * Δ₀)
    (hR : ∀ x ∈ K, ‖G x‖ ≤ R)
    (htop : ∀ x ∈ K, (univ.filter fun k => k ≠ istar x ∧
      logits e (G x) (istar x) ≤ logits e (G x) k).card ≤ s) :
    ∃ u : Fin M → V → ℝ, (∀ i, (univ.filter fun k => u i k ≠ 0).card ≤ min s 1) ∧
      ∀ x ∈ K, StrictArgmax (logits e (G x) + u (j (G x))) (istar x) := by
  refine sparse_patch (p := p) hR (fun x hx => ?_) htop
  obtain ⟨i, hi⟩ := hcov x hx
  exact decision_const_of_close hγ hL hG hr hΔ hx (hp _) ((hj (G x) i).trans hi) hε

/-- **Without decision-constant cells the claim is false.** Core logits `(5,6,0)` and `(0,5,6)` with targets 0 and 1:
the target is in the top 2 both times and the dense vector `(2,0,-2)` corrects both, but no 1-sparse vector does. -/
theorem sparse_patch_needs_cells :
    StrictArgmax (![5, 6, 0] + ![2, 0, -2] : Fin 3 → ℝ) 0 ∧
    StrictArgmax (![0, 5, 6] + ![2, 0, -2] : Fin 3 → ℝ) 1 ∧
    ∀ u : Fin 3 → ℝ, (univ.filter fun k => u k ≠ 0).card ≤ 1 →
      ¬ (StrictArgmax (![5, 6, 0] + u) 0 ∧ StrictArgmax (![0, 5, 6] + u) 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk; fin_cases k <;> simp at hk ⊢ <;> norm_num
  · intro k hk; fin_cases k <;> simp at hk ⊢ <;> norm_num
  · rintro u hu ⟨h1, h2⟩
    have a := h1 1 (by decide)
    have b := h2 2 (by decide)
    simp at a b
    have hone := Finset.card_le_one.1 hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hone
    by_cases h0 : u 0 = 0
    · have h1' : u 1 ≠ 0 := fun h => by rw [h0, h] at a; norm_num at a
      by_cases h2' : u 2 = 0
      · rw [h0] at a; rw [h2'] at b; linarith
      · exact absurd (hone 1 h1' 2 h2') (by decide)
    · have h1' : u 1 = 0 := by_contra fun h => absurd (hone 0 h0 1 h) (by decide)
      have h2' : u 2 = 0 := by_contra fun h => absurd (hone 0 h0 2 h) (by decide)
      rw [h1', h2'] at b; norm_num at b

end Patch

/-! ## C.0 The readout shared by the witnesses -/
section Readout

/-- `2 × (n+1)` readout with rows `(1, 1, …, 1)` and `(-1, 1, …, 1)`: coordinate 0 decides. For `n = 1` it is
`[[1, 1], [-1, 1]]`. -/
def rdout (n : ℕ) : Matrix (Fin 2) (Fin (n + 1)) ℝ :=
  fun i k => if k = 0 then (if i = 0 then 1 else -1) else 1

variable {n : ℕ}

lemma rdout_one : rdout 1 = !![1, 1; -1, 1] := by
  ext i k; fin_cases i <;> fin_cases k <;> simp [rdout]

lemma rdout_mulVec (h : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin 2) :
    (rdout n).mulVec h.ofLp i = (if i = 0 then 1 else -1) * h 0 + ∑ k : Fin n, h k.succ := by
  simp [rdout, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.succ_ne_zero]

/-- The label read off the deciding coordinate. -/
noncomputable def label (d : ℝ) : Fin 2 := if 0 < d then 0 else 1

lemma argmax_zero_iff (h : EuclideanSpace ℝ (Fin (n + 1))) :
    argmaxSet ((rdout n).mulVec h.ofLp) = {0} ↔ 0 < h 0 := by
  constructor
  · intro hs
    by_contra hn
    have : (1 : Fin 2) ∈ argmaxSet ((rdout n).mulVec h.ofLp) := by
      intro k; rw [rdout_mulVec, rdout_mulVec]
      fin_cases k
      · simp; linarith
      · simp
    rw [hs] at this; simp at this
  · intro hp
    refine StrictArgmax.argmaxSet_eq fun k hk => ?_
    rw [rdout_mulVec, rdout_mulVec]
    fin_cases k
    · exact absurd rfl hk
    · simp; linarith

lemma argmax_one_iff (h : EuclideanSpace ℝ (Fin (n + 1))) :
    argmaxSet ((rdout n).mulVec h.ofLp) = {1} ↔ h 0 < 0 := by
  constructor
  · intro hs
    by_contra hn
    have : (0 : Fin 2) ∈ argmaxSet ((rdout n).mulVec h.ofLp) := by
      intro k; rw [rdout_mulVec, rdout_mulVec]
      fin_cases k
      · simp
      · simp; linarith
    rw [hs] at this; simp at this
  · intro hp
    refine StrictArgmax.argmaxSet_eq fun k hk => ?_
    rw [rdout_mulVec, rdout_mulVec]
    fin_cases k
    · simp; linarith
    · exact absurd rfl hk

lemma argmax_label (h : EuclideanSpace ℝ (Fin (n + 1))) (h0 : h 0 ≠ 0) :
    argmaxSet ((rdout n).mulVec h.ofLp) = {label (h 0)} := by
  unfold label
  split_ifs with hp
  · exact (argmax_zero_iff h).2 hp
  · exact (argmax_one_iff h).2 (lt_of_le_of_ne (not_lt.1 hp) h0)

lemma rdout_margin (h : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin 2) (hi : i ≠ label (h 0)) :
    ⟪h, row (rdout n) (label (h 0)) - row (rdout n) i⟫_ℝ = 2 * |h 0| := by
  have h1 : ∀ i, ⟪h, row (rdout n) i⟫_ℝ = (rdout n).mulVec h.ofLp i := fun i =>
    congrFun (logits_row (rdout n) h) i
  rw [inner_sub_right, h1, h1, rdout_mulVec, rdout_mulVec]
  by_cases hp : 0 < h 0
  · have hl : label (h 0) = 0 := by simp [label, hp]
    rw [hl] at hi ⊢
    have : i = 1 := by omega
    subst this
    rw [abs_of_pos hp]; simp; ring
  · have hl : label (h 0) = 1 := by simp [label, hp]
    rw [hl] at hi ⊢
    have : i = 0 := by omega
    subst this
    rw [abs_of_nonpos (not_lt.1 hp)]; simp; ring

lemma rdout_row_dist (i k : Fin 2) : ‖row (rdout n) i - row (rdout n) k‖ ≤ 2 := by
  have : row (rdout n) i - row (rdout n) k = EuclideanSpace.single (0 : Fin (n + 1))
      ((if i = 0 then (1 : ℝ) else -1) - if k = 0 then 1 else -1) := by
    ext l
    refine Fin.cases ?_ (fun l => ?_) l
    · simp [row, rdout]
    · simp [row, rdout, Fin.succ_ne_zero]
  rw [this, PiLp.norm_single, Real.norm_eq_abs]
  split_ifs <;> norm_num

end Readout

/-! ## C.2 Witness 2: depth-`P` residual compositions, one table -/
section Witness2

/-- The state space `ℝ²` with the Euclidean norm. -/
abbrev Pl := EuclideanSpace ℝ (Fin 2)

/-- The fixed core `G(x) = (4x - 2, x)`. It never sees `P`. -/
noncomputable def wG (x : ℝ) : Pl := !₂[4 * x - 2, x]

/-- Strength of layer `l`. -/
noncomputable def wτ (l : ℕ) : ℝ := (1 / 2) ^ (l + 2)

/-- The nonlinearity `φ(h) = (sin h₀, cos h₀)`. -/
noncomputable def wφ (h : Pl) : Pl := !₂[Real.sin (h 0), Real.cos (h 0)]

/-- Residual branch `f_l(h) = -2h + τ_l φ(h)`. -/
noncomputable def wf (l : ℕ) (h : Pl) : Pl := (-2 : ℝ) • h + wτ l • wφ h

/-- `F_P(x)`: `P` residual layers `h_{l+1} = h_l + f_l(h_l)` on top of the embedding `ι`. -/
noncomputable def wDeep (ι : ℝ → Pl) (P : ℕ) (x : ℝ) : Pl := orbit (fun l h => h + wf l h) (ι x) P

/-- Embedding for the literal witness on `[0,1]`. -/
noncomputable def wι (x : ℝ) : Pl := !₂[1 + x, x]

lemma pl_norm_sq (h : Pl) : ‖h‖ ^ 2 = h 0 ^ 2 + h 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

lemma sin_sq_le_sq' (t : ℝ) : Real.sin t ^ 2 ≤ t ^ 2 := by
  have key : ∀ t : ℝ, 0 ≤ t → |Real.sin t| ≤ t := by
    intro t ht
    rcases le_or_gt t 1 with h | h
    · have hb := Real.sin_bound (x := t) (by rwa [abs_of_nonneg ht])
      rw [abs_of_nonneg ht] at hb
      have h3 : 0 ≤ t ^ 3 := by positivity
      have h5 : t ^ 5 ≤ t ^ 3 := pow_le_pow_of_le_one ht h (by norm_num)
      have h31 : t ^ 3 ≤ t := by simpa using pow_le_pow_of_le_one ht h (show 1 ≤ 3 by norm_num)
      rw [abs_le] at hb ⊢
      constructor <;> linarith [hb.1, hb.2]
    · exact (Real.abs_sin_le_one t).trans h.le
  rcases le_total 0 t with h | h
  · exact sq_le_sq' (by linarith [neg_abs_le (Real.sin t), key t h]) ((le_abs_self _).trans (key t h))
  · have := key (-t) (by linarith)
    rw [Real.sin_neg, abs_neg] at this
    rw [← neg_sq t]
    exact sq_le_sq' (by linarith [neg_abs_le (Real.sin t)]) ((le_abs_self _).trans this)

lemma wφ_lip (h h' : Pl) : ‖wφ h - wφ h'‖ ≤ ‖h - h'‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [pl_norm_sq, pl_norm_sq]
  simp only [wφ, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  set a := h 0
  set b := h' 0
  have h1 : (Real.sin a - Real.sin b) ^ 2 + (Real.cos a - Real.cos b) ^ 2 =
      4 * Real.sin ((a - b) / 2) ^ 2 := by
    rw [Real.sin_sub_sin, Real.cos_sub_cos]
    have := Real.sin_sq_add_cos_sq ((a + b) / 2)
    linear_combination 4 * Real.sin ((a - b) / 2) ^ 2 * this
  have h2 := sin_sq_le_sq' ((a - b) / 2)
  nlinarith [sq_nonneg (h 1 - h' 1)]

lemma wτ_pos (l : ℕ) : 0 < wτ l := by unfold wτ; positivity

lemma wτ_le (l : ℕ) : wτ l ≤ 1 / 4 := by
  unfold wτ
  calc ((1 : ℝ) / 2) ^ (l + 2) ≤ (1 / 2) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = 1 / 4 := by norm_num

/-- **Lipschitz constant at most 2 for every depth.** -/
lemma wDeep_lip (ι : ℝ → Pl) (P : ℕ) (x y : ℝ) :
    ‖wDeep ι P x - wDeep ι P y‖ ≤ 2 * ‖ι x - ι y‖ := by
  have key : ‖wDeep ι P x - wDeep ι P y‖ * (1 / 2 + 2 * wτ P) ≤ ‖ι x - ι y‖ := by
    induction P with
    | zero => simp [wDeep, orbit, wτ]; norm_num
    | succ P ih =>
      set a := wDeep ι P x
      set b := wDeep ι P y
      have e1 : wDeep ι (P + 1) x - wDeep ι (P + 1) y =
          -(a - b) + wτ P • (wφ a - wφ b) := by
        change (a + wf P a) - (b + wf P b) = _
        simp only [wf, smul_sub]; module
      have e2 : ‖wDeep ι (P + 1) x - wDeep ι (P + 1) y‖ ≤ (1 + wτ P) * ‖a - b‖ := by
        rw [e1]
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (wτ_pos P).le]
        nlinarith [mul_le_mul_of_nonneg_left (wφ_lip a b) (wτ_pos P).le]
      have e3 : wτ (P + 1) = wτ P / 2 := by simp only [wτ]; ring
      rw [e3]
      have h1 := wτ_pos P
      have h2 := wτ_le P
      calc _ ≤ (1 + wτ P) * ‖a - b‖ * (1 / 2 + 2 * (wτ P / 2)) :=
            mul_le_mul_of_nonneg_right e2 (by linarith)
        _ = ‖a - b‖ * ((1 + wτ P) * (1 / 2 + wτ P)) := by ring
        _ ≤ ‖a - b‖ * (1 / 2 + 2 * wτ P) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (norm_nonneg _)
        _ ≤ _ := ih
  have h1 := wτ_pos P
  nlinarith [norm_nonneg (wDeep ι P x - wDeep ι P y)]

/-- The size of the deciding coordinate after `P` layers, started at `v`. -/
noncomputable def amp : ℕ → ℝ → ℝ
  | 0, v => v
  | P + 1, v => amp P v - wτ P * Real.sin (amp P v)

lemma amp_neg (P : ℕ) (v : ℝ) : amp P (-v) = -amp P v := by
  induction P with
  | zero => rfl
  | succ P ih => simp only [amp, ih, Real.sin_neg]; ring

/-- The deciding coordinate flips sign at every layer. -/
lemma wDeep_zero (ι : ℝ → Pl) (P : ℕ) (x : ℝ) :
    wDeep ι P x 0 = (-1) ^ P * amp P (ι x 0) := by
  induction P with
  | zero => simp [wDeep, orbit, amp]
  | succ P ih =>
    have e : wDeep ι (P + 1) x 0 = -(wDeep ι P x 0) + wτ P * Real.sin (wDeep ι P x 0) := by
      change (wDeep ι P x + wf P (wDeep ι P x)) 0 = _
      simp [wf, wφ]; ring
    rw [e, ih]
    rcases neg_one_pow_eq_or ℝ P with h | h <;> simp only [amp, pow_succ, h, one_mul, neg_mul,
      Real.sin_neg, mul_neg, mul_one] <;> ring

lemma amp_bounds {v : ℝ} (h1 : 1 ≤ v) (h2 : v ≤ 2) (P : ℕ) :
    v - 1 / 2 + 2 * wτ P ≤ amp P v ∧ amp P v ≤ v := by
  induction P with
  | zero => simp only [amp, wτ]; constructor <;> norm_num
  | succ P ih =>
    have h3 := wτ_pos P
    have hs0 := Real.sin_pos_of_pos_of_le_two (x := amp P v) (by linarith [ih.1]) (by linarith [ih.2])
    have hs1 := Real.sin_le_one (amp P v)
    have e3 : wτ (P + 1) = wτ P / 2 := by simp only [wτ]; ring
    simp only [amp, e3]
    constructor
    · nlinarith [ih.1]
    · nlinarith [ih.2, mul_pos h3 hs0]

lemma amp_gt_half {v : ℝ} (h1 : 1 ≤ v) (h2 : v ≤ 2) (P : ℕ) : 1 / 2 < amp P v := by
  have := (amp_bounds h1 h2 P).1
  have := wτ_pos P
  linarith

lemma amp_anti {v : ℝ} (h1 : 1 ≤ v) (h2 : v ≤ 2) : StrictAnti fun P => amp P v := by
  refine strictAnti_nat_of_succ_lt fun P => ?_
  have hs0 := Real.sin_pos_of_pos_of_le_two (x := amp P v)
    (by linarith [amp_gt_half h1 h2 P]) (by linarith [(amp_bounds h1 h2 P).2])
  simp only [amp]
  linarith [mul_pos (wτ_pos P) hs0]

/-- The core is bi-Lipschitz with constants 4 and 5. -/
lemma wG_bilip (x y : ℝ) : 4 * dist x y ≤ dist (wG x) (wG y) ∧ dist (wG x) (wG y) ≤ 5 * dist x y := by
  have h : ‖wG x - wG y‖ ^ 2 = 17 * |x - y| ^ 2 := by
    rw [pl_norm_sq, sq_abs]; simp [wG]; ring
  rw [dist_eq_norm (wG x), Real.dist_eq]
  have h0 := abs_nonneg (x - y)
  constructor
  · refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
    rw [h]; nlinarith [sq_nonneg |x - y|]
  · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [h]; nlinarith [sq_nonneg |x - y|]

/-- The hybrid of Witness 2: midpoint grid with `M` centres, nearest address in `G`-space, stored residuals
`F_P(p_i) - G(p_i)`. -/
noncomputable def wH (ι : ℝ → Pl) (M : ℕ) [NeZero M] (P : ℕ) : ℝ → Pl :=
  hybrid wG (nearest fun i => wG (grid M i)) fun i => wDeep ι P (grid M i) - wG (grid M i)

/-- For every depth at once: wherever the deciding coordinate is at least 1/2 in size, the hybrid is exact. -/
lemma wH_exact {ι : ℝ → Pl} {C : ℝ} (hC : 0 ≤ C) (hι : ∀ x y, ‖ι x - ι y‖ ≤ C * dist x y) (M : ℕ)
    [NeZero M] (hM : (2 * C + 5) * 5 < 4 * M) (P : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hd : 1 / 2 ≤ |wDeep ι P x 0|) :
    argmaxSet ((rdout 1).mulVec (wH ι M P x).ofLp) = {label (wDeep ι P x 0)} ∧
    argmaxSet ((rdout 1).mulVec (wDeep ι P x).ofLp) = {label (wDeep ι P x 0)} := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hne : wDeep ι P x 0 ≠ 0 := fun h => by rw [h, abs_zero] at hd; norm_num at hd
  refine ⟨?_, argmax_label _ hne⟩
  rw [← logits_row]
  refine StrictArgmax.argmaxSet_eq (one_sparse_pointwise (K := Set.Icc 0 1) (γ := 4)
    (L := 2 * C + 5) (ε := 5 / (2 * M)) (by norm_num) (by linarith)
    (fun x _ y _ => (wG_bilip x y).1) (fun x _ y _ => ?_) (fun i => grid_mem i) (nearest_spec _) hx ?_
    fun i hi => ?_)
  · have e : wDeep ι P x - wG x - (wDeep ι P y - wG y) =
        (wDeep ι P x - wDeep ι P y) - (wG x - wG y) := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have a := wDeep_lip ι P x y
    have b := hι x y
    have c := (wG_bilip x y).2
    rw [dist_eq_norm (wG x)] at c
    linarith
  · obtain ⟨i, hi⟩ := grid_cover (Nat.pos_of_ne_zero (NeZero.ne M)) hx
    refine ⟨i, (wG_bilip _ _).2.trans ?_⟩
    rw [Real.dist_eq]
    calc 5 * |x - grid M i| ≤ 5 * (1 / (2 * M)) := by linarith
      _ = _ := by ring
  · rw [rdout_margin _ i hi]
    have h1 : (2 * C + 5) * (5 / (2 * M)) * 2 < 4 := by
      rw [show (2 * C + 5) * (5 / (2 * M)) * 2 = (2 * C + 5) * 5 / M by field_simp, div_lt_iff₀ hM0]
      exact hM
    have h2 : (0 : ℝ) ≤ (2 * C + 5) * (5 / (2 * M)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (rdout_row_dist (n := 1) (label (wDeep ι P x 0)) i) h2]

lemma wι_lip (x y : ℝ) : ‖wι x - wι y‖ ≤ 3 / 2 * dist x y := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [pl_norm_sq, Real.dist_eq, mul_pow, sq_abs]
  simp [wι]; nlinarith [sq_nonneg (x - y)]

lemma wι_abs {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (P : ℕ) :
    |wDeep wι P x 0| = amp P (1 + x) ∧ 1 / 2 < amp P (1 + x) := by
  have h := amp_gt_half (v := 1 + x) (by linarith [hx.1]) (by linarith [hx.2]) P
  refine ⟨?_, h⟩
  rw [wDeep_zero, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  simp only [wι, Matrix.cons_val_zero]
  exact abs_of_pos (by linarith)

lemma wι_label {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (P : ℕ) :
    label (wDeep wι P x 0) = if Even P then 0 else 1 := by
  have h := (wι_abs hx P).2
  have e : wDeep wι P x 0 = (-1) ^ P * amp P (1 + x) := by rw [wDeep_zero]; simp [wι]
  rw [e]
  rcases Nat.even_or_odd P with hP | hP
  · rw [hP.neg_one_pow, one_mul, ite_eq_left hP, label, ite_eq_left (by linarith)]
  · rw [hP.neg_one_pow, ite_eq_right (Nat.not_even_iff_odd.2 hP), label, ite_eq_right (by linarith)]

/-- **Witness 2.** One core, one grid of `M ≥ 11` centres, one active entry, all depths `P`, all `x ∈ [0,1]`. -/
theorem witness2 (M : ℕ) [NeZero M] (hM : 11 ≤ M) :
    -- the core is bi-Lipschitz and does not mention `P`
    (∀ x y : ℝ, 4 * dist x y ≤ dist (wG x) (wG y) ∧ dist (wG x) (wG y) ≤ 5 * dist x y) ∧
    -- the targets are pairwise different at every point
    (∀ P Q : ℕ, P ≠ Q → ∀ x ∈ Set.Icc (0 : ℝ) 1, wDeep wι P x ≠ wDeep wι Q x) ∧
    -- exact decisions, with exactly one active entry selected from `G x`
    (∀ P : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      argmaxSet ((rdout 1).mulVec (wH wι M P x).ofLp) =
        argmaxSet ((rdout 1).mulVec (wDeep wι P x).ofLp) ∧
      argmaxSet ((rdout 1).mulVec (wDeep wι P x).ofLp) = {if Even P then 0 else 1} ∧
      (univ.filter fun i => oneHot (nearest fun i => wG (grid M i)) (wG x) i ≠ 0).card = 1) ∧
    -- the core alone is wrong somewhere, for every `P`
    (∀ P : ℕ, ∃ x ∈ Set.Icc (0 : ℝ) 1, argmaxSet ((rdout 1).mulVec (wG x).ofLp) ≠
      argmaxSet ((rdout 1).mulVec (wDeep wι P x).ofLp)) ∧
    -- no single centre works for all `P`
    (∀ p ∈ Set.Icc (0 : ℝ) 1, ∃ P : ℕ, ∃ x ∈ Set.Icc (0 : ℝ) 1,
      argmaxSet ((rdout 1).mulVec (wG x + (wDeep wι P p - wG p)).ofLp) ≠
        argmaxSet ((rdout 1).mulVec (wDeep wι P x).ofLp)) := by
  have hM' : (11 : ℝ) ≤ M := by exact_mod_cast hM
  have hF : ∀ P : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      argmaxSet ((rdout 1).mulVec (wDeep wι P x).ofLp) = {if Even P then 0 else 1} := by
    intro P x hx
    have h := wι_abs hx P
    rw [argmax_label _ fun h0 => by rw [h0, abs_zero] at h; linarith [h.1, h.2], wι_label hx]
  refine ⟨wG_bilip, fun P Q hPQ x hx h => hPQ ?_, fun P x hx => ?_, fun P => ?_, fun p hp => ?_⟩
  · have h1 := (wι_abs hx P).1
    rw [h, (wι_abs hx Q).1] at h1
    exact (amp_anti (by linarith [hx.1]) (by linarith [hx.2])).injective h1.symm
  · have h := wι_abs hx P
    have := wH_exact (by norm_num) wι_lip M (by linarith) P hx (by rw [h.1]; exact h.2.le)
    exact ⟨this.1.trans this.2.symm, hF P x hx, oneHot_support _ _⟩
  · rcases Nat.even_or_odd P with hP | hP
    · refine ⟨0, by simp, ?_⟩
      rw [hF P 0 (by simp), ite_eq_left hP, Ne, argmax_zero_iff]
      simp [wG]
    · refine ⟨1, by simp, ?_⟩
      rw [hF P 1 (by simp), ite_eq_right (Nat.not_even_iff_odd.2 hP), Ne, argmax_one_iff]
      simp [wG]; norm_num
  · rcases lt_or_ge (1 / 3) p with h | h
    · refine ⟨0, 0, by simp, ?_⟩
      rw [hF 0 0 (by simp), ite_eq_left (by simp), Ne, argmax_zero_iff]
      simp [wG, wDeep, orbit, wι]; linarith
    · refine ⟨1, 1, by simp, ?_⟩
      rw [hF 1 1 (by simp), ite_eq_right (by simp), Ne, argmax_one_iff]
      have h1 := Real.neg_one_le_sin (1 + p)
      have e : (wG 1 + (wDeep wι 1 p - wG p)) 0 = 2 + (-(1 + p) + 1 / 4 * Real.sin (1 + p)) -
          (4 * p - 2) := by
        rw [PiLp.add_apply, PiLp.sub_apply, wDeep_zero]
        simp [wG, wι, amp, wτ]; ring
      rw [e]; linarith

/-- Two separated intervals. -/
def twoIntervals : Set ℝ := {x | x ∈ Set.Icc (0 : ℝ) (1 / 4) ∨ x ∈ Set.Icc (3 / 4 : ℝ) 1}

/-- **Witness 2, decision varying with `x`.** Same core, grid and layers, started from the core itself, on two
intervals. The label depends on `x` and on `P`, and for odd `P` no single stored vector works at all. -/
theorem witness2_varying (M : ℕ) [NeZero M] (hM : 19 ≤ M) :
    (∀ P : ℕ, ∀ x ∈ twoIntervals,
      argmaxSet ((rdout 1).mulVec (wH wG M P x).ofLp) =
        argmaxSet ((rdout 1).mulVec (wDeep wG P x).ofLp) ∧
      argmaxSet ((rdout 1).mulVec (wDeep wG P x).ofLp) = {if (Even P ↔ 3 / 4 ≤ x) then 0 else 1}) ∧
    (∀ P : ℕ, Odd P → ∀ c : Pl, ∃ x ∈ twoIntervals,
      argmaxSet ((rdout 1).mulVec (wG x + c).ofLp) ≠
        argmaxSet ((rdout 1).mulVec (wDeep wG P x).ofLp)) := by
  have hM' : (19 : ℝ) ≤ M := by exact_mod_cast hM
  have hd : ∀ P : ℕ, ∀ x ∈ twoIntervals, 1 / 2 ≤ |wDeep wG P x 0| ∧
      label (wDeep wG P x 0) = if (Even P ↔ 3 / 4 ≤ x) then 0 else 1 := by
    intro P x hx
    have e : wDeep wG P x 0 = (-1) ^ P * amp P (4 * x - 2) := by rw [wDeep_zero]; simp [wG]
    rcases hx with hx | hx
    · have h := amp_gt_half (v := -(4 * x - 2)) (by linarith [hx.2]) (by linarith [hx.1]) P
      rw [amp_neg] at h
      have hx' : ¬ 3 / 4 ≤ x := by linarith [hx.2]
      rw [e]
      rcases Nat.even_or_odd P with hP | hP
      · rw [hP.neg_one_pow, one_mul, label, ite_eq_right (by linarith), ite_eq_right (by tauto),
          abs_of_neg (by linarith)]
        exact ⟨h.le, rfl⟩
      · have hP' := Nat.not_even_iff_odd.2 hP
        rw [hP.neg_one_pow, neg_one_mul, label, ite_eq_left (by linarith), ite_eq_left (by tauto),
          abs_of_pos (by linarith)]
        exact ⟨h.le, rfl⟩
    · have h := amp_gt_half (v := 4 * x - 2) (by linarith [hx.1]) (by linarith [hx.2]) P
      have hx' : 3 / 4 ≤ x := hx.1
      rw [e]
      rcases Nat.even_or_odd P with hP | hP
      · rw [hP.neg_one_pow, one_mul, label, ite_eq_left (by linarith), ite_eq_left (iff_of_true hP hx'),
          abs_of_pos (by linarith)]
        exact ⟨h.le, rfl⟩
      · have hP' := Nat.not_even_iff_odd.2 hP
        rw [hP.neg_one_pow, neg_one_mul, label, ite_eq_right (by linarith), ite_eq_right (by tauto),
          abs_of_neg (by linarith)]
        exact ⟨by linarith, rfl⟩
  have hmem : ∀ x ∈ twoIntervals, x ∈ Set.Icc (0 : ℝ) 1 := by
    rintro x (hx | hx)
    · exact ⟨hx.1, by linarith [hx.2]⟩
    · exact ⟨by linarith [hx.1], hx.2⟩
  have hex : ∀ P : ℕ, ∀ x ∈ twoIntervals, _ := fun P x hx =>
    wH_exact (ι := wG) (C := 5) (by norm_num) (fun x y => by
      rw [← dist_eq_norm]; exact (wG_bilip x y).2) M (by linarith) P (hmem x hx) (hd P x hx).1
  refine ⟨fun P x hx => ⟨(hex P x hx).1.trans (hex P x hx).2.symm, ?_⟩, fun P hP c => ?_⟩
  · rw [(hex P x hx).2, (hd P x hx).2]
  · by_contra hcon
    push Not at hcon
    have h0 : (0 : ℝ) ∈ twoIntervals := Or.inl (by constructor <;> norm_num)
    have h1 : (1 : ℝ) ∈ twoIntervals := Or.inr (by constructor <;> norm_num)
    have hP' := Nat.not_even_iff_odd.2 hP
    have a := hcon 0 h0
    have b := hcon 1 h1
    rw [(hex P 0 h0).2, (hd P 0 h0).2, ite_eq_left (iff_of_false hP' (by norm_num)), argmax_zero_iff] at a
    rw [(hex P 1 h1).2, (hd P 1 h1).2, ite_eq_right (fun h => hP' (h.2 (by norm_num))), argmax_one_iff] at b
    simp [wG] at a b
    linarith

end Witness2

/-! ## C.3 Witness 3: `B` factor tables instead of one product table -/
section Witness3

/-- State space `ℝ^{B+1}`: coordinate 0 decides, coordinates `1..B` carry the addresses. -/
abbrev Cu (B : ℕ) := EuclideanSpace ℝ (Fin (B + 1))

/-- A state with deciding coordinate `d` and addresses `x`. -/
def cuMk {B : ℕ} (d : ℝ) (x : Fin B → ℝ) : Cu B := WithLp.toLp 2 (Fin.cons d x : Fin (B + 1) → ℝ)

/-- Read address `b` from a core value. -/
def cuAddr {B : ℕ} (b : Fin B) (u : Cu B) : ℝ := u b.succ

/-- `B` copies of the midpoint grid, addressed coordinate by coordinate, total `B m` entries. -/
noncomputable def cuH {B : ℕ} (m : ℕ) [NeZero m] (G : (Fin B → ℝ) → Cu B) (r : Fin B → ℝ → Cu B) :
    (Fin B → ℝ) → Cu B :=
  factoredHybrid (Xf := fun _ => ℝ) (Af := fun _ => ℝ) (N := fun _ => m) G cuAddr
    (fun _ => nearest (grid m)) (fun b i => r b (grid m i))

/-- The selector used by `cuH`, a function of the core value only. -/
noncomputable def cuSel {B : ℕ} (m : ℕ) [NeZero m] : Cu B → TableIdx (fun _ : Fin B => m) → ℝ :=
  factoredSel (Af := fun _ => ℝ) (N := fun _ => m) cuAddr (fun _ => nearest (grid m))

lemma cuSel_support {B : ℕ} (m : ℕ) [NeZero m] (u : Cu B) :
    (univ.filter fun s => cuSel m u s ≠ 0).card = B :=
  factoredSel_support (Af := fun _ => ℝ) (N := fun _ => m) cuAddr (fun _ => nearest (grid m)) u

/-- Exactness for scalar factor residuals that act on the deciding coordinate. -/
lemma cuH_exact {B : ℕ} (m : ℕ) [NeZero m] {core : (Fin B → ℝ) → ℝ} {ρ : Fin B → ℝ → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hρ : ∀ b, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |ρ b x - ρ b y| ≤ L * |x - y|) {x : Fin B → ℝ} (hx : ∀ b, x b ∈ Set.Icc (0 : ℝ) 1) {d : ℝ}
    (hd : core x + ∑ b, ρ b (x b) = d) (hm : B * L / (2 * m) < |d|) :
    argmaxSet ((rdout B).mulVec (cuH m (fun x => cuMk (core x) x)
      (fun b t => EuclideanSpace.single 0 (ρ b t)) x).ofLp) = {label d} := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hF : (cuMk (core x) x + ∑ b, EuclideanSpace.single 0 (ρ b (x b)) : Cu B) 0 = d := by
    rw [← hd]; simp [cuMk]
  have hsum : ∑ _b : Fin B, L / 1 * (1 / (2 * (m : ℝ))) = B * L / (2 * m) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hmarg : ∀ i, i ≠ label d → (∑ _b : Fin B, L / 1 * (1 / (2 * (m : ℝ)))) *
      ‖row (rdout B) (label d) - row (rdout B) i‖ <
        ⟪cuMk (core x) x + ∑ b, EuclideanSpace.single 0 (ρ b (x b)),
          row (rdout B) (label d) - row (rdout B) i⟫_ℝ := by
    intro i hi
    have h1 := rdout_margin (cuMk (core x) x + ∑ b, EuclideanSpace.single 0 (ρ b (x b)) : Cu B) i
      (by rw [hF]; exact hi)
    rw [hF] at h1
    rw [h1, hsum]
    have h2 : (0 : ℝ) ≤ B * L / (2 * m) := by positivity
    have h4 := mul_le_mul_of_nonneg_left (rdout_row_dist (n := B) (label d) i) h2
    linarith
  have hres : ∀ b : Fin B, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(EuclideanSpace.single 0 (ρ b s) : Cu B) - EuclideanSpace.single 0 (ρ b t)‖ ≤
        L * dist s t := by
    intro b s hs t ht
    rw [← dist_eq_norm, PiLp.dist_single_same, Real.dist_eq, Real.dist_eq]
    exact hρ b s hs t ht
  have hgrid : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ i, dist s (grid m i) ≤ 1 / (2 * m) := by
    intro s hs
    obtain ⟨i, hi⟩ := grid_cover (Nat.pos_of_ne_zero (NeZero.ne m)) hs
    exact ⟨i, by rw [Real.dist_eq]; exact hi⟩
  have hone : ∀ _b : Fin B, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 : ℝ) * dist s t ≤ dist s t := fun _ s _ t _ => (one_mul _).le
  rw [← logits_row]
  apply StrictArgmax.argmaxSet_eq
  exact factored_pointwise (B := B) (Xf := fun _ => ℝ) (Af := fun _ => ℝ)
    (N := fun _ => m) (K := fun _ => Set.Icc 0 1) (g := fun _ t => t) (q := cuAddr)
    (r := fun b t => EuclideanSpace.single 0 (ρ b t)) (p := fun _ => grid m)
    (j := fun _ => nearest (grid m)) (γ := fun _ => 1) (L := fun _ => L)
    (ε := fun _ => 1 / (2 * m)) (e := row (rdout B)) (G := fun x => cuMk (core x) x)
    (fun _ => one_pos) (fun _ => hL) hone hres (fun _ i => grid_mem i) (fun _ => hgrid)
    (fun _ => nearest_spec (grid m)) (x := x) hx (fun _ => rfl) hmarg

/-! ### The literal witness on the whole cube -/

/-- Core: `G(x) = (mean(x_b - 1/2), x_1, …, x_B)`. -/
noncomputable def cubeG (B : ℕ) (x : Fin B → ℝ) : Cu B := cuMk ((1 / B) * ∑ b, (x b - 1 / 2)) x

/-- Target: `F(x) = (mean(1 + x_b²/4), x_1, …, x_B)`. -/
noncomputable def cubeF (B : ℕ) (x : Fin B → ℝ) : Cu B := cuMk ((1 / B) * ∑ b, (1 + x b ^ 2 / 4)) x

/-- Factor residual `r_b(t)`. -/
noncomputable def cubeR (B : ℕ) (_ : Fin B) (t : ℝ) : Cu B :=
  EuclideanSpace.single 0 ((1 / B) * (3 / 2 + t ^ 2 / 4 - t))

lemma cube_factored (B : ℕ) (x : Fin B → ℝ) : cubeF B x = cubeG B x + ∑ b, cubeR B b (x b) := by
  ext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp only [cubeF, cubeG, cubeR, cuMk, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.single_apply, ite_true, Fin.cons_zero, ← Finset.mul_sum]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun b _ => by ring
  · simp [cubeF, cubeG, cubeR, cuMk, Fin.succ_ne_zero]

/-- **Witness 3.** For all `B ≥ 2`, `m ≥ 3`: `B m` stored entries, `B` active, exact on all of `[0,1]^B`, while any flat
cover at the same resolution has at least `m^B > B m` centres. -/
theorem witness3 (B m : ℕ) [NeZero m] (hB : 2 ≤ B) (hm : 3 ≤ m) :
    B * m < m ^ B ∧
    Fintype.card (TableIdx fun _ : Fin B => m) = B * m ∧
    (∀ S : Finset (Fin B → ℝ), CoversCube B S (1 / (2 * m)) → m ^ B ≤ S.card) ∧
    (∃ S : Finset (Fin B → ℝ), CoversCube B S (1 / (2 * m)) ∧ S.card = m ^ B) ∧
    (∀ x : Fin B → ℝ, cubeF B x = cubeG B x + ∑ b, cubeR B b (x b)) ∧
    (∀ x : Fin B → ℝ, (∀ b, x b ∈ Set.Icc (0 : ℝ) 1) →
      argmaxSet ((rdout B).mulVec (cuH m (cubeG B) (cubeR B) x).ofLp) =
        argmaxSet ((rdout B).mulVec (cubeF B x).ofLp) ∧
      argmaxSet ((rdout B).mulVec (cubeF B x).ofLp) = {0} ∧
      (univ.filter fun s => cuSel m (cubeG B x) s ≠ 0).card = B) ∧
    argmaxSet ((rdout B).mulVec (cubeG B fun _ => 0).ofLp) ≠
      argmaxSet ((rdout B).mulVec (cubeF B fun _ => 0).ofLp) := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hval : ∀ x : Fin B → ℝ, 1 ≤ (1 / (B : ℝ)) * ∑ b, (1 + x b ^ 2 / 4) := by
    intro x
    have h1 : (B : ℝ) ≤ ∑ b, (1 + x b ^ 2 / 4) := by
      calc (B : ℝ) = ∑ _b : Fin B, (1 : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun b _ => by nlinarith [sq_nonneg (x b)]
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hB0]; linarith
  have hF : ∀ x : Fin B → ℝ, argmaxSet ((rdout B).mulVec (cubeF B x).ofLp) = {0} := fun x => by
    rw [argmax_zero_iff]
    have := hval x
    change 0 < (1 / (B : ℝ)) * ∑ b, (1 + x b ^ 2 / 4)
    linarith
  refine ⟨mul_lt_pow hB hm, by simp, fun S hS => cube_cover_lower (by omega) S hS,
    cube_cover_attained (by omega), cube_factored B, fun x hx => ?_, ?_⟩
  · have h := cuH_exact m (core := fun x => (1 / (B : ℝ)) * ∑ b, (x b - 1 / 2))
      (ρ := fun _ t => (1 / (B : ℝ)) * (3 / 2 + t ^ 2 / 4 - t)) (L := 1 / B) (by positivity)
      (fun b s hs t ht => by
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / B)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [show 3 / 2 + s ^ 2 / 4 - s - (3 / 2 + t ^ 2 / 4 - t) = (s - t) * ((s + t) / 4 - 1) by ring,
          abs_mul]
        refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;>
          linarith [hs.1, hs.2, ht.1, ht.2]) hx
      (d := (1 / (B : ℝ)) * ∑ b, (1 + x b ^ 2 / 4)) (by
        rw [← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun b _ => by ring) (by
        rw [abs_of_pos (by linarith [hval x])]
        refine lt_of_lt_of_le ?_ (hval x)
        rw [show (B : ℝ) * (1 / B) / (2 * m) = 1 / (2 * m) by field_simp,
          div_lt_one (by positivity)]
        linarith)
    have hl : label ((1 / (B : ℝ)) * ∑ b, (1 + x b ^ 2 / 4)) = 0 := by
      rw [label, ite_eq_left (by linarith [hval x])]
    rw [hl] at h
    exact ⟨h.trans (hF x).symm, hF x, cuSel_support m _⟩
  · rw [hF, Ne, argmax_zero_iff]
    change ¬ 0 < (1 / (B : ℝ)) * ∑ _b : Fin B, ((0 : ℝ) - 1 / 2)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show 1 / (B : ℝ) * (B * (0 - 1 / 2)) = -(1 / 2) by field_simp; ring]
    norm_num

/-! ### A version where every factor takes part in the decision -/

/-- A vote: `-1` on `[0,1/4]`, `+1` on `[3/4,1]`, linear between. -/
noncomputable def vote (t : ℝ) : ℝ := max (-1) (min 1 (4 * t - 2))

lemma vote_lip (s t : ℝ) : |vote s - vote t| ≤ 4 * |s - t| := by
  unfold vote
  have h1 : |max (-1 : ℝ) (min 1 (4 * s - 2)) - max (-1) (min 1 (4 * t - 2))| ≤
      |min 1 (4 * s - 2) - min 1 (4 * t - 2)| :=
    (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) le_rfl)
  have h2 : |min (1 : ℝ) (4 * s - 2) - min 1 (4 * t - 2)| ≤ |4 * s - 2 - (4 * t - 2)| :=
    (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)
  refine (h1.trans h2).trans (le_of_eq ?_)
  rw [show 4 * s - 2 - (4 * t - 2) = 4 * (s - t) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]

lemma vote_int {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 4) ∨ t ∈ Set.Icc (3 / 4 : ℝ) 1) :
    ∃ z : ℤ, vote t = z := by
  unfold vote
  rcases ht with h | h
  · exact ⟨-1, by rw [min_eq_right (by linarith [h.2]), max_eq_left (by linarith [h.2])]; simp⟩
  · exact ⟨1, by rw [min_eq_left (by linarith [h.1]), max_eq_right (by norm_num)]; simp⟩

/-- Core whose own decision opposes the vote. -/
noncomputable def voteG (B : ℕ) (x : Fin B → ℝ) : Cu B := cuMk (∑ b, (1 / 2 - x b)) x

/-- Factor residual of the vote target. -/
noncomputable def voteR (B : ℕ) (_ : Fin B) (t : ℝ) : Cu B :=
  EuclideanSpace.single 0 (vote t + (t - 1 / 2) + 1 / (2 * B))

/-- Target: the sum of the votes, plus 1/2. -/
noncomputable def voteF (B : ℕ) (x : Fin B → ℝ) : Cu B := cuMk (∑ b, vote (x b) + 1 / 2) x

/-- **Witness 3, decision varying with `x`.** Majority vote of `B` factors on `([0,1/4] ∪ [3/4,1])^B`. `B m` entries and
`B` active terms are exact for `m > 5B`; the core alone is wrong when all votes agree. -/
theorem witness3_varying (B m : ℕ) [NeZero m] (hB : 2 ≤ B) (hm : 5 * B < m) :
    B * m < m ^ B ∧
    (∀ x : Fin B → ℝ, voteF B x = voteG B x + ∑ b, voteR B b (x b)) ∧
    (∀ x : Fin B → ℝ, (∀ b, x b ∈ Set.Icc (0 : ℝ) (1 / 4) ∨ x b ∈ Set.Icc (3 / 4 : ℝ) 1) →
      argmaxSet ((rdout B).mulVec (cuH m (voteG B) (voteR B) x).ofLp) =
        argmaxSet ((rdout B).mulVec (voteF B x).ofLp) ∧
      argmaxSet ((rdout B).mulVec (voteF B x).ofLp) = {if 0 ≤ ∑ b, vote (x b) then 0 else 1} ∧
      (univ.filter fun s => cuSel m (voteG B x) s ≠ 0).card = B) ∧
    argmaxSet ((rdout B).mulVec (voteF B fun _ => 1).ofLp) = {0} ∧
    argmaxSet ((rdout B).mulVec (voteF B fun _ => 0).ofLp) = {1} ∧
    argmaxSet ((rdout B).mulVec (voteG B fun _ => 1).ofLp) = {1} ∧
    argmaxSet ((rdout B).mulVec (voteG B fun _ => 0).ofLp) = {0} := by
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hB0 : (0 : ℝ) < B := by linarith
  have hm5 : 5 * (B : ℝ) < m := by exact_mod_cast hm
  have hv1 : vote 1 = 1 := by unfold vote; norm_num
  have hv0 : vote 0 = -1 := by unfold vote; norm_num
  have hfac : ∀ x : Fin B → ℝ, ∑ b, (1 / 2 - x b) +
      ∑ b, (vote (x b) + (x b - 1 / 2) + 1 / (2 * (B : ℝ))) = ∑ b, vote (x b) + 1 / 2 := by
    intro x
    have h1 : ∑ _b : Fin B, 1 / (2 * (B : ℝ)) = 1 / 2 := by simp; field_simp
    rw [← h1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  refine ⟨mul_lt_pow hB (by omega), fun x => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · ext k
    refine Fin.cases ?_ (fun k => ?_) k
    · simp only [voteF, voteG, voteR, cuMk, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
        PiLp.single_apply, ite_true, Fin.cons_zero]
      exact (hfac x).symm
    · simp [voteF, voteG, voteR, cuMk, Fin.succ_ne_zero]
  · choose z hz using fun b => vote_int (hx b)
    have hsum : ∑ b, vote (x b) = ((∑ b, z b : ℤ) : ℝ) := by
      rw [Int.cast_sum]; exact Finset.sum_congr rfl fun b _ => hz b
    have hcube : ∀ b, x b ∈ Set.Icc (0 : ℝ) 1 := fun b => by
      rcases hx b with h | h
      · exact ⟨h.1, by linarith [h.2]⟩
      · exact ⟨by linarith [h.1], h.2⟩
    have hlab : 1 / 2 ≤ |∑ b, vote (x b) + 1 / 2| ∧
        label (∑ b, vote (x b) + 1 / 2) = if 0 ≤ ∑ b, vote (x b) then 0 else 1 := by
      rw [hsum]
      rcases le_or_gt 0 (∑ b, z b) with h | h
      · have h' : (0 : ℝ) ≤ ((∑ b, z b : ℤ) : ℝ) := by exact_mod_cast h
        rw [ite_eq_left h', label, ite_eq_left (by linarith), abs_of_pos (by linarith)]
        exact ⟨by linarith, rfl⟩
      · have h' : ((∑ b, z b : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : ∑ b, z b ≤ -1)
        rw [ite_eq_right (by linarith), label, ite_eq_right (by linarith), abs_of_neg (by linarith)]
        exact ⟨by linarith, rfl⟩
    have h := cuH_exact m (core := fun x => ∑ b, (1 / 2 - x b))
      (ρ := fun _ t => vote t + (t - 1 / 2) + 1 / (2 * (B : ℝ))) (L := 5) (by norm_num)
      (fun b s _ t _ => by
        have e : vote s + (s - 1 / 2) + 1 / (2 * (B : ℝ)) - (vote t + (t - 1 / 2) + 1 / (2 * (B : ℝ))) =
            (vote s - vote t) + (s - t) := by ring
        rw [e]
        exact (abs_add_le _ _).trans (by linarith [vote_lip s t])) hcube (hfac x) (by
        refine lt_of_lt_of_le ?_ hlab.1
        rw [div_lt_iff₀ (by linarith)]; linarith)
    have hF : argmaxSet ((rdout B).mulVec (voteF B x).ofLp) = {label (∑ b, vote (x b) + 1 / 2)} :=
      argmax_label (voteF B x) (by
        change ∑ b, vote (x b) + 1 / 2 ≠ 0
        intro h0; rw [h0, abs_zero] at hlab; linarith [hlab.1])
    exact ⟨h.trans hF.symm, by rw [hF, hlab.2], cuSel_support m _⟩
  · rw [argmax_zero_iff]
    change 0 < ∑ _b : Fin B, vote 1 + 1 / 2
    simp [hv1]; linarith
  · rw [argmax_one_iff]
    change ∑ _b : Fin B, vote 0 + 1 / 2 < 0
    simp [hv0]; linarith
  · rw [argmax_one_iff]
    change ∑ _b : Fin B, ((1 : ℝ) / 2 - 1) < 0
    simp; nlinarith
  · rw [argmax_zero_iff]
    change 0 < ∑ _b : Fin B, ((1 : ℝ) / 2 - 0)
    simp; linarith

end Witness3

/-! ## Main theorem -/
section Main

/-- **A.2 in the notation of the brief**: states in `ℝ^d`, a `V × d` readout matrix, `M` centres, nearest-address
selector, argmax sets of the matrix-vector products. -/
theorem partA2_euclidean {d v M : ℕ} [NeZero M] {K : Set (EuclideanSpace ℝ (Fin d))}
    {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {A : Matrix (Fin v) (Fin d) ℝ}
    {istar : EuclideanSpace ℝ (Fin d) → Fin v} {p : Fin M → EuclideanSpace ℝ (Fin d)}
    {γ L ε Δ₀ : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) (hΔ₀ : 0 < Δ₀)
    (hG : ∀ x ∈ K, ∀ y ∈ K, γ * ‖x - y‖ ≤ ‖G x - G y‖)
    (hr : ∀ x ∈ K, ∀ y ∈ K, ‖(F x - G x) - (F y - G y)‖ ≤ L * ‖x - y‖)
    (hΔ : ∀ x ∈ K, ∀ i, i ≠ istar x → Δ₀ ≤ ⟪F x, row A (istar x) - row A i⟫_ℝ)
    (hp : ∀ i, p i ∈ K) (hcov : ∀ x ∈ K, ∃ i, ‖G x - G (p i)‖ ≤ ε)
    (hε : ε < γ * Δ₀ / (L * readoutDiam (row A))) :
    ∀ x ∈ K,
      argmaxSet (A.mulVec (hybrid G (nearest fun i => G (p i)) (fun i => F (p i) - G (p i)) x).ofLp) =
        argmaxSet (A.mulVec (F x).ofLp) ∧
      argmaxSet (A.mulVec (F x).ofLp) = {istar x} ∧
      (univ.filter fun i => oneHot (nearest fun i => G (p i)) (G x) i ≠ 0).card = 1 := by
  intro x hx
  have h1 := one_sparse_exact (F := F) (G := G) (e := row A) hγ hL
    (by simpa only [dist_eq_norm] using hG) (by simpa only [dist_eq_norm] using hr) hΔ hp
    (by simpa only [dist_eq_norm] using hcov) (nearest_spec _) hε x hx
  have h2 : StrictArgmax (logits (row A) (F x)) (istar x) :=
    strictArgmax_logits.2 fun i hi => hΔ₀.trans_le (hΔ x hx i hi)
  rw [logits_row] at h1 h2
  exact ⟨h1.argmaxSet_eq.trans h2.argmaxSet_eq.symm, h2.argmaxSet_eq, oneHot_support _ _⟩

/-- **Main theorem.** The three witnesses together, each with its universal quantifiers. -/
theorem main_theorem :
    -- Witness 1: the count, and a map outside the class for every core, table size, selector and table
    (Fintype.card (Fin 2) * Fintype.card w1Alphabet ^ (2 * Fintype.card (Fin 3)) <
        Fintype.card (ZMod 7) ^ Fintype.card (Fin 3) ∧
      ∃ F : Fin 3 → ZMod 7, ∀ (g : Fin 2) (M : ℕ) (S : ZMod 7 → Finset (Fin M))
        (c : Fin M → ZMod 7), (∀ u, (S u).card ≤ 2) → (∀ i, c i ∈ w1Alphabet) →
        ∃ x, F x ≠ w1Core g x + ∑ i ∈ S (w1Core g x), c i) ∧
    -- Witness 2: all depths `P`, all `x ∈ [0,1]`, one active entry selected from `G x`
    (∀ (M : ℕ) [NeZero M], 11 ≤ M →
      (∀ x y : ℝ, 4 * dist x y ≤ dist (wG x) (wG y) ∧ dist (wG x) (wG y) ≤ 5 * dist x y) ∧
      (∀ P Q : ℕ, P ≠ Q → ∀ x ∈ Set.Icc (0 : ℝ) 1, wDeep wι P x ≠ wDeep wι Q x) ∧
      ∀ P : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        argmaxSet ((rdout 1).mulVec (wG x + (wDeep wι P (grid M (nearest (fun i => wG (grid M i))
          (wG x))) - wG (grid M (nearest (fun i => wG (grid M i)) (wG x))))).ofLp) =
          argmaxSet ((rdout 1).mulVec (wDeep wι P x).ofLp) ∧
        argmaxSet ((rdout 1).mulVec (wDeep wι P x).ofLp) = {if Even P then 0 else 1} ∧
        (univ.filter fun i => oneHot (nearest fun i => wG (grid M i)) (wG x) i ≠ 0).card = 1) ∧
    -- Witness 3: `B m < m^B` entries, `B` active, exact on the whole cube
    (∀ (B m : ℕ) [NeZero m], 2 ≤ B → 3 ≤ m →
      B * m < m ^ B ∧ Fintype.card (TableIdx fun _ : Fin B => m) = B * m ∧
      (∀ S : Finset (Fin B → ℝ), CoversCube B S (1 / (2 * m)) → m ^ B ≤ S.card) ∧
      ∀ x : Fin B → ℝ, (∀ b, x b ∈ Set.Icc (0 : ℝ) 1) →
        argmaxSet ((rdout B).mulVec (cuH m (cubeG B) (cubeR B) x).ofLp) =
          argmaxSet ((rdout B).mulVec (cubeF B x).ofLp) ∧
        (univ.filter fun s => cuSel m (cubeG B x) s ≠ 0).card = B) := by
  refine ⟨⟨witness1_count, witness1⟩, fun M _ hM => ?_, fun B m _ hB hm => ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := witness2 M hM
    refine ⟨h1, h2, fun P x hx => ?_⟩
    have h := h3 P x hx
    rw [wH, hybrid_eq] at h
    exact h
  · obtain ⟨h1, h2, h3, -, -, h6, -⟩ := witness3 B m hB hm
    exact ⟨h1, h2, h3, fun x hx => ⟨(h6 x hx).1, (h6 x hx).2.2⟩⟩

end Main

end SparseDecomp

#print axioms SparseDecomp.card_le_of_encoding
#print axioms SparseDecomp.card_le_slots
#print axioms SparseDecomp.card_slots_sharp
#print axioms SparseDecomp.card_le_at_most
#print axioms SparseDecomp.at_most_literal_false
#print axioms SparseDecomp.card_le_additive
#print axioms SparseDecomp.exists_unrepresentable
#print axioms SparseDecomp.card_le_shared
#print axioms SparseDecomp.card_shared_sharp
#print axioms SparseDecomp.card_le_shared_brief
#print axioms SparseDecomp.sharedCount_lt
#print axioms SparseDecomp.product_cover_can_be_smaller
#print axioms SparseDecomp.one_sparse_pointwise
#print axioms SparseDecomp.one_sparse_exact
#print axioms SparseDecomp.one_sparse_exact_inf
#print axioms SparseDecomp.one_sparse_exact_improved
#print axioms SparseDecomp.threshold_optimal
#print axioms SparseDecomp.nonoracle_iff
#print axioms SparseDecomp.selector_can_hide_decision
#print axioms SparseDecomp.decision_const_of_connected
#print axioms SparseDecomp.one_entry_of_connected
#print axioms SparseDecomp.exists_table_uniform_in_P
#print axioms SparseDecomp.factored_exact
#print axioms SparseDecomp.sum_lt_prod_iff
#print axioms SparseDecomp.cube_cover_lower
#print axioms SparseDecomp.cube_cover_attained
#print axioms SparseDecomp.budget_closed
#print axioms SparseDecomp.stage_error
#print axioms SparseDecomp.stage_error_core
#print axioms SparseDecomp.stages_exact
#print axioms SparseDecomp.stage_bound_optimal
#print axioms SparseDecomp.stages_iff
#print axioms SparseDecomp.stages_adjoint
#print axioms SparseDecomp.sparse_patch
#print axioms SparseDecomp.sparse_patch_covered
#print axioms SparseDecomp.sparse_patch_needs_cells
#print axioms SparseDecomp.partA2_euclidean
#print axioms SparseDecomp.witness1
#print axioms SparseDecomp.witness2
#print axioms SparseDecomp.witness2_varying
#print axioms SparseDecomp.witness3
#print axioms SparseDecomp.witness3_varying
#print axioms SparseDecomp.main_theorem
