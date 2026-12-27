module

public import Curvature.Reduction
public import Curvature.Reversal
public import Curvature.FullSupport
public import Curvature.Strict

/-!
Main results. There is no universal strict population comparison. The last result
gives a positive example, a negative example, and the obstruction
to any data-only rule. Every comparison uses the Frobenius matrix norm.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Frobenius

namespace Curvature

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {q N : ℕ}

theorem estimator_guarantees {G : Fin N → Matrix m m ℝ} {A : Fin N → Matrix n n ℝ}
    (hN : 0 < N) (h : Budget m n q) (hg : ∀ i, (G i).PosSemidef)
    (ha : ∀ i, (A i).PosSemidef) {s K : ℝ} (hs : 0 < s) (hk : 1 < K) :
    q < min (Fintype.card m ^ 2) (Fintype.card n ^ 2) ∧
    (rearrange (raw (empirical G A) h)).rank ≤ q ∧
    (∀ B, (rearrange B).rank ≤ q →
      ‖empirical G A - raw (empirical G A) h‖ ≤ ‖empirical G A - B‖) ∧
    (2 ≤ q → rearrange (centered G A) ≠ 0 →
      ‖empirical G A - raw (empirical G A) h‖ < ‖empirical G A - separate G A‖) ∧
    0 < (fit G A h s K).gamma ∧
    (fit G A h s K).matrix.PosDef ∧ IsUnit (fit G A h s K).matrix ∧
    0 < margin N s K (empirical G A) (raw (empirical G A) h) ∧
    (∀ i, (fit_posDef h hs hk hg ha).isHermitian.eigenvalues i ∈
      Set.Icc (margin N s K (empirical G A) (raw (empirical G A) h))
        (K * margin N s K (empirical G A) (raw (empirical G A) h))) ∧
    (∀ i j, (fit_posDef h hs hk hg ha).isHermitian.eigenvalues i /
      (fit_posDef h hs hk hg ha).isHermitian.eigenvalues j ≤ K) ∧
    (∀ W, (fit G A h s K).matrix *ᵥ flat W = flat ((fit G A h s K).act W)) := by
  exact ⟨h.small, raw_rank _ h, fun B => kronecker_optimal _ B h,
    raw_strict_centered G A hN h, fit_shift_pos G A h hs K,
    fit_posDef h hs hk hg ha, (fit_posDef h hs hk hg ha).isUnit,
    margin_pos hs K N _ _, fit_eigenvalues h hs hk hg ha,
    fit_condition_bound h hs hk hg ha, Compact.action_correct _⟩

open Witness

/-- The same samples allow strict improvement and strict reversal. A single
data-dependent output cannot give a strictly smaller population error for
every possible dependent law, even if its storage is unrestricted. -/
theorem main_theorem :
    Budget I₂ I₂ 2 ∧ (∀ i, (data i).PosSemidef) ∧
    0 < mass 1 0 0 * mass 1 1 1 ∧ population 1 = M ∧
    rearrange (centered data data) ≠ 0 ∧
    M.PosSemidef ∧ M.det = 0 ∧ ¬M.PosDef ∧
    (∀ (U V : Small) (a : ℝ), population 1 ≠ Matrix.kronecker U V + a • (1 : Op)) ∧
    (fit data data budget2 (1/4) 9).matrix = E ∧
    (∀ (U V : Small) (a : ℝ), E ≠ Matrix.kronecker U V + a • (1 : Op)) ∧
    E.PosDef ∧ IsUnit E ∧
    ‖population 1 - E‖ ^ 2 = 1 / 24 ∧ ‖population 1 - S‖ ^ 2 = 1 / 16 ∧
    ‖population 1 - E‖ < ‖population 1 - S‖ ∧
    (∀ U V : Small, ‖population 1 - E‖ < ‖population 1 - Matrix.kronecker U V‖) ∧
    (∀ t, ‖population t - E‖ < ‖population t - S‖ ↔ 3 / 4 < t) ∧
    ‖population (1 / 2) - S‖ < ‖population (1 / 2) - E‖ ∧
    (∀ output : Op, ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (population t).PosDef ∧
      0 < mass t 0 0 * mass t 1 1 ∧
      rearrange (population t - Matrix.kronecker (gMean t) (aMean t)) ≠ 0 ∧
      ‖population t - S‖ ≤ ‖population t - output‖) := by
  have hc : rearrange (centered data data) ≠ 0 := by
    rw [centered_nonzero.1]
    exact (map_ne_zero_iff _ rearrange.injective).mpr centered_nonzero.2
  refine ⟨budget2, samples_psd, observed_possible one_pos, population_one, hc, m_psd,
    empirical_singular, empirical_not_pos, genuinely_nonseparable one_ne_zero, fit_eq,
    needs_two_terms, estimate_pos, estimate_pos.isUnit, ?_, ?_, ?_, beats_every_product,
    strict_threshold, positive_signal_failure, ?_⟩
  · rw [population_one, exact_errors.1]
  · rw [population_one, exact_errors.2]
  · rw [population_one]
    exact strict_witness
  · intro output
    obtain ⟨t, ht, ht', _, _, hp, hd, _, hz, _, he⟩ := impossible_full_support output
    exact ⟨t, ht, ht', hd, hp, hz, he⟩

end Curvature

#print axioms Curvature.rearrangeIsometry
#print axioms Curvature.estimator_guarantees
#print axioms Curvature.factor_estimator_exists
#print axioms Curvature.core_spec
#print axioms Curvature.discarded_energy
#print axioms Curvature.raw_strict_centered
#print axioms Curvature.strict_of_sampling_bound
#print axioms Curvature.strict_with_margin
#print axioms Curvature.weighted_energy
#print axioms Curvature.weighted_left_bound
#print axioms Curvature.weighted_right_bound
#print axioms Curvature.Witness.one_vs_two
#print axioms Curvature.Witness.impossible_uniform
#print axioms Curvature.Witness.full_support_win
#print axioms Curvature.Witness.impossible_full_support
#print axioms Curvature.Reversal.subspace_reversal
#print axioms Curvature.main_theorem
