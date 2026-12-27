module

public import Curvature.Basic

/-!
The population target is T, the baseline is S, and the update is D.
We compare norms under the Frobenius instance throughout.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Frobenius
namespace Curvature

variable {m n : Type} [Fintype m] [Fintype n]

theorem loss_identity (T S D : Matrix m n ℝ) :
    ‖T - (S + D)‖ ^ 2 = ‖T - S‖ ^ 2 + ‖D‖ ^ 2 - 2 * frobInner (T - S) D := by
  simp only [norm_sq_entries, frobInner_eq_sum, Matrix.sub_apply, Matrix.add_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The exact necessary and sufficient condition, including shrinkage and the shift. -/
theorem strict_iff (T S E : Matrix m n ℝ) :
    ‖T - E‖ < ‖T - S‖ ↔ ‖E - S‖ ^ 2 < 2 * frobInner (T - S) (E - S) := by
  have h := loss_identity T S (E - S)
  rw [show S + (E - S) = E by abel] at h
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), h]
  constructor <;> intro hlt <;> linarith

theorem frobInner_sub (A B D : Matrix m n ℝ) :
    frobInner (A - B) D = frobInner A D - frobInner B D := by
  simp only [frobInner_eq_sum, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem abs_frobInner_le (A B : Matrix m n ℝ) :
    |frobInner A B| ≤ ‖A‖ * ‖B‖ := by
  rw [frobInner_eq_trace, ← Real.norm_eq_abs]
  simpa only [Matrix.frobenius_norm_transpose] using
    Matrix.norm_trace_mul_le_frobenius_norm A Bᵀ

/-- A robust certificate using a known bound on the sampling error. -/
theorem strict_of_sampling_bound (T H S E : Matrix m n ℝ) {ε : ℝ}
    (hsample : ‖T - H‖ ≤ ε)
    (hgain : ‖E - S‖ ^ 2 + 2 * ε * ‖E - S‖ < 2 * frobInner (H - S) (E - S)) :
    ‖T - E‖ < ‖T - S‖ := by
  rw [strict_iff]
  have h := (abs_le.mp (abs_frobInner_le (T - H) (E - S))).1
  have he := mul_le_mul_of_nonneg_right hsample (norm_nonneg (E - S))
  rw [frobInner_sub] at h hgain ⊢
  linarith

/-- For the same data and opposite population deviations, some comparison must fail. -/
theorem opposite_targets (S Z E : Matrix m n ℝ) :
    ‖(S + Z) - S‖ ≤ ‖(S + Z) - E‖ ∨ ‖(S - Z) - S‖ ≤ ‖(S - Z) - E‖ := by
  by_contra! h
  have hp := (strict_iff _ _ _).mp h.1
  have hm := (strict_iff _ _ _).mp h.2
  rw [add_sub_cancel_left] at hp
  rw [show S - Z - S = -Z by abel] at hm
  have hn : frobInner (-Z) (E - S) = -frobInner Z (E - S) := by
    simp [frobInner_eq_sum, Finset.sum_neg_distrib]
  rw [hn] at hm
  linarith [sq_nonneg ‖E - S‖]

/-- Even the direction of the population correlation can be fixed in advance.
For some strictly positive strength at most one, every fixed estimate fails. -/
theorem small_signal (S D E : Matrix m n ℝ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      ‖(S + t • D) - S‖ ≤ ‖(S + t • D) - E‖ := by
  by_cases he : E = S
  · exact ⟨1, by norm_num, le_rfl, by rw [he]⟩
  have ha : 0 < ‖E - S‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  let t := min 1 (‖E - S‖ / (2 * (‖D‖ + 1)))
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t, ht, min_le_left _ _, ?_⟩
  have hb : t * (2 * (‖D‖ + 1)) ≤ ‖E - S‖ :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hstep : ‖E - S‖ ≤ ‖S + t • D - E‖ + ‖S + t • D - S‖ := by
    rw [norm_sub_rev (S + t • D) E]
    simpa only [sub_add_sub_cancel] using norm_add_le (E - (S + t • D)) (S + t • D - S)
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hstep ⊢
  linarith

end Curvature
