module

public import Curvature.Witness

/-!
A finite family of joint laws with fixed marginals. We sum all four atoms
explicitly. The universal negative statement quantifies over every matrix
an estimator might return after observing the same two pairs.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped Kronecker Matrix.Norms.Frobenius
namespace Curvature.Witness

def mass (t : ℝ) (i j : Fin 2) : ℝ := if i = j then (1+t)/4 else (1-t)/4

def population (t : ℝ) : Op :=
  ∑ i : Fin 2, ∑ j : Fin 2, mass t i j • Matrix.kronecker (data i) (data j)

def gMean (t : ℝ) : Small := ∑ i : Fin 2, ∑ j : Fin 2, mass t i j • data i
def aMean (t : ℝ) : Small := ∑ i : Fin 2, ∑ j : Fin 2, mass t i j • data j

theorem mass_nonneg {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (i j : Fin 2) :
    0 ≤ mass t i j := by
  rcases ht with ⟨h₁, h₂⟩
  unfold mass
  split <;> linarith

theorem mass_total (t : ℝ) : ∑ i : Fin 2, ∑ j : Fin 2, mass t i j = 1 := by
  norm_num [Fin.sum_univ_two, mass]
  ring

theorem means (t : ℝ) : gMean t = plus ∧ aMean t = plus := by
  constructor <;> ext i j <;>
    norm_num [gMean, aMean, mass, data, plus, Fin.sum_univ_two] <;> ring

theorem population_separate (t : ℝ) : Matrix.kronecker (gMean t) (aMean t) = S := by
  rw [(means t).1, (means t).2, sep_eq]

theorem population_eq (t : ℝ) : population t = S + t • D := by
  rw [sep_eq]
  ext ⟨i,k⟩ ⟨j,l⟩
  norm_num [population, Fin.sum_univ_two, mass, data, Matrix.kronecker_apply, D, plus, minus]
  ring

theorem population_psd {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (population t).PosSemidef := by
  unfold population
  apply Matrix.posSemidef_sum
  intro i _
  apply Matrix.posSemidef_sum
  exact fun j _ => ((samples_psd i).kronecker (samples_psd j)).smul (mass_nonneg ht i j)

/-- Positive chance of the ordered data ((P,P),(Q,Q)) on two independent draws. -/
theorem observed_possible {t : ℝ} (ht : 0 < t) : 0 < mass t 0 0 * mass t 1 1 := by
  change 0 < ((1 + t) / 4) * ((1 + t) / 4)
  positivity

theorem covariance_nonzero {t : ℝ} (ht : t ≠ 0) :
    rearrange (population t - Matrix.kronecker (gMean t) (aMean t)) ≠ 0 := by
  rw [population_separate, population_eq, add_sub_cancel_left]
  exact (map_ne_zero_iff _ rearrange.injective).mpr (smul_ne_zero ht centered_nonzero.2)

/-- Stronger than a nonzero covariance. No other single product works either. -/
theorem genuinely_nonseparable {t : ℝ} (ht : t ≠ 0) (U V : Small) (a : ℝ) :
    population t ≠ Matrix.kronecker U V + a • (1 : Op) := by
  have hp : minor (population t) = t / 16 := by
    rw [population_eq, sep_eq]
    norm_num [minor, D, plus, minus, Matrix.kronecker_apply, P, Q, Matrix.diagonal_apply]
    ring
  intro h
  rw [h, minor_one_term] at hp
  exact ht (by linarith)

theorem population_one : population 1 = M := by
  rw [population_eq, one_smul, decompose]

/-- The estimate actually wins exactly above this positive correlation strength. -/
theorem strict_threshold (t : ℝ) :
    ‖population t - E‖ < ‖population t - S‖ ↔ 3 / 4 < t := by
  have he : ‖E - S‖ ^ 2 = 1 / 16 := by
    rw [estimate_exact, paired_eq, sep_eq]
    norm_num [norm_sq_entries, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kronecker_apply,
      Matrix.one_apply, plus, P, Q, Matrix.diagonal_apply]
  have hc : frobInner (t • D) (E - S) = t / 24 := by
    rw [estimate_exact, paired_eq, sep_eq]
    norm_num [frobInner_eq_sum, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kronecker_apply,
      Matrix.one_apply, D, minus, plus, P, Q, Matrix.diagonal_apply]
    ring
  rw [strict_iff, he, population_eq, add_sub_cancel_left, hc]
  constructor <;> intro h <;> linarith

theorem positive_signal_failure : ‖population (1 / 2) - S‖ < ‖population (1 / 2) - E‖ := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), population_eq, estimate_exact,
    paired_eq, sep_eq]
  norm_num [norm_sq_entries, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kronecker_apply,
    Matrix.one_apply, D, minus, plus, P, Q, Matrix.diagonal_apply]

/-- No data-only rule, including one with no storage constraint, can guarantee
strict improvement on every law with nonzero centered cross moment. -/
theorem impossible_uniform (output : Op) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      (∀ i j, 0 ≤ mass t i j) ∧ (∑ i : Fin 2, ∑ j : Fin 2, mass t i j) = 1 ∧
      0 < mass t 0 0 * mass t 1 1 ∧
      Matrix.kronecker (gMean t) (aMean t) = S ∧
      rearrange (population t - Matrix.kronecker (gMean t) (aMean t)) ≠ 0 ∧
      (∀ (U V : Small) (a : ℝ), population t ≠ Matrix.kronecker U V + a • (1 : Op)) ∧
      ‖population t - S‖ ≤ ‖population t - output‖ := by
  obtain ⟨t, hp, ht, h⟩ := small_signal S D output
  refine ⟨t, hp, ht, mass_nonneg ⟨by linarith, ht⟩, mass_total t, observed_possible hp,
    population_separate t, covariance_nonzero hp.ne', genuinely_nonseparable hp.ne', ?_⟩
  rwa [population_eq]

end Curvature.Witness
