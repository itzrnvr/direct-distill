module

public import Curvature.Population

/-!
The statistical obstruction persists for populations with full support on
the four pairs and a strictly positive definite population moment.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Frobenius
namespace Curvature.Witness

theorem mean_positive : plus.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · exact ((p_psd.isHermitian.add q_psd.isHermitian).smul (by simp [IsSelfAdjoint]))
  · intro x hx
    have hz : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h
      apply hx
      funext i
      fin_cases i <;> simp [h.1, h.2]
    have he : star x ⬝ᵥ plus *ᵥ x = (x 0) ^ 2 / 2 + (x 0 + x 1) ^ 2 / 4 := by
      simp [plus, P, Q, Matrix.diagonal_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    rw [he]
    by_cases h : x 0 = 0
    · have h' := hz.resolve_left (not_not.mpr h)
      rw [h, zero_add]
      nlinarith [sq_pos_of_ne_zero h']
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0 + x 1)]

theorem sep_positive : S.PosDef := by
  rw [sep_eq]
  exact mean_positive.kronecker mean_positive

theorem positive_population {t : ℝ} (hp : 0 ≤ t) (ht : t < 1) : (population t).PosDef := by
  have he : population t = (1-t) • S + t • M := by
    rw [population_eq, decompose]
    module
  rw [he]
  exact (sep_positive.smul (sub_pos.mpr ht)).add_posSemidef (m_psd.smul hp)

theorem mass_positive {t : ℝ} (hp : 0 < t) (ht : t < 1) (i j : Fin 2) :
    0 < mass t i j := by
  unfold mass
  split <;> linarith

theorem full_support_win :
    (population (7/8)).PosDef ∧ (∀ i j, 0 < mass (7/8) i j) ∧
      ‖population (7/8) - E‖ < ‖population (7/8) - S‖ :=
  ⟨positive_population (by norm_num) (by norm_num),
    mass_positive (by norm_num) (by norm_num), (strict_threshold _).mpr (by norm_num)⟩

/-- The same sample event has positive probability. Even full support and
strict positive definiteness of the target cannot give a uniform guarantee. -/
theorem impossible_full_support (output : Op) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (∀ i j, 0 < mass t i j) ∧
      (∑ i : Fin 2, ∑ j : Fin 2, mass t i j) = 1 ∧
      0 < mass t 0 0 * mass t 1 1 ∧ (population t).PosDef ∧
      Matrix.kronecker (gMean t) (aMean t) = S ∧
      rearrange (population t - Matrix.kronecker (gMean t) (aMean t)) ≠ 0 ∧
      (∀ (U V : Small) (a : ℝ), population t ≠ Matrix.kronecker U V + a • (1 : Op)) ∧
      ‖population t - S‖ ≤ ‖population t - output‖ := by
  obtain ⟨u, hu, hu', he⟩ := small_signal S ((1/2 : ℝ) • D) output
  have hp : 0 < u / 2 := by positivity
  have ht : u / 2 < 1 := by linarith
  refine ⟨u / 2, hp, ht, mass_positive hp ht, mass_total _, observed_possible hp,
    positive_population hp.le ht, population_separate _, covariance_nonzero hp.ne',
    genuinely_nonseparable hp.ne', ?_⟩
  rw [population_eq]
  rwa [smul_smul, show u * (1 / 2) = u / 2 by ring] at he

end Curvature.Witness
