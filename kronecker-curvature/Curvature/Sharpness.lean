module

public import Curvature.Population
public import Curvature.Weighting

/-!
The two-sample example is the output of the general spectral estimator.
The baseline is even a best single product for the population at t = 1.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Frobenius
namespace Curvature.Witness

theorem budget2 : Budget I₂ I₂ 2 := by
  constructor <;> norm_num [I₂]

theorem budget1 : Budget I₂ I₂ 1 := by
  constructor <;> norm_num [I₂]

theorem data_rank_le : (rearrange M).rank ≤ 2 := by
  rw [← two_terms]
  exact rank_rearrange_terms _ _

theorem raw_two : raw M budget2 = M := exact_if_rank_le M budget2 data_rank_le

theorem fit_eq : (fit data data budget2 (1/4) 9).matrix = E := by
  rw [fit_spec]
  change regularize 2 (1/4) 9 M (raw M budget2) = regularize 2 (1/4) 9 M (terms factors factors)
  rw [raw_two, two_terms]

def top : Op := (4/3 : ℝ) • rearrange S
def rest : Op := (4 : ℝ) • rearrange D

theorem top_trace : top.trace = 1 := by
  rw [top, trace_smul, sep_eq, rearrange_kronecker, trace_vecMulVec, flat_energy,
    orthogonal_factors.2.1, smul_eq_mul]
  norm_num

theorem top_projector : Projector top := by
  constructor
  · rw [top, sep_eq, rearrange_kronecker, transpose_smul, transpose_vecMulVec]
  · rw [top, sep_eq, rearrange_kronecker, Matrix.smul_mul, Matrix.mul_smul,
      vecMulVec_mul_vecMulVec, flat_energy, orthogonal_factors.2.1]
    ext i j
    simp only [vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem rest_projector : Projector rest := by
  constructor
  · rw [rest, D, rearrange_kronecker, transpose_smul, transpose_vecMulVec]
  · rw [rest, D, rearrange_kronecker, Matrix.smul_mul, Matrix.mul_smul,
      vecMulVec_mul_vecMulVec, flat_energy, orthogonal_factors.2.2]
    ext i j
    simp only [vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem top_rest : top * rest = 0 := by
  have ho : flat plus ⬝ᵥ flat minus = 0 := by
    simp only [dotProduct, Fintype.sum_prod_type, flat]
    exact (frobInner_eq_sum plus minus).symm.trans orthogonal_factors.1
  rw [top, rest, sep_eq, D, rearrange_kronecker, rearrange_kronecker, Matrix.smul_mul,
    Matrix.mul_smul, vecMulVec_mul_vecMulVec, ho]
  simp

theorem rest_top : rest * top = 0 := by
  simpa only [transpose_mul, top_projector.symm, rest_projector.symm, transpose_zero] using
    congrArg Matrix.transpose top_rest

theorem spectral_pair : rearrange M = (3/4 : ℝ) • top + (1/4 : ℝ) • rest := by
  rw [decompose, map_add, top, rest, smul_smul, smul_smul]
  norm_num

theorem top_recovers_sep : top * rearrange M = rearrange S := by
  rw [spectral_pair, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    top_projector.idem, top_rest, smul_zero, add_zero, top, smul_smul]
  norm_num

theorem pair_gram : rearrange M * (rearrange M)ᵀ =
    (9/16 : ℝ) • top + (1/16 : ℝ) • rest := by
  rw [spectral_pair, transpose_add, transpose_smul, transpose_smul, top_projector.symm,
    rest_projector.symm]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, top_projector.idem,
    rest_projector.idem, top_rest, rest_top, smul_zero, add_zero, zero_add, smul_smul]
  norm_num

theorem pair_leading : Leading (rearrange M * (rearrange M)ᵀ) top (9/16) (1/16) := by
  rw [pair_gram]
  refine ⟨top_projector, by norm_num, ?_, ?_⟩
  · simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.add_mul,
      top_projector.idem, rest_top, smul_zero, add_zero, sub_self]
    exact Matrix.PosSemidef.zero
  · have hp : Projector (top + rest) := by
      constructor
      · rw [transpose_add, top_projector.symm, rest_projector.symm]
      · simp only [Matrix.add_mul, Matrix.mul_add, top_projector.idem,
          rest_projector.idem, top_rest, rest_top, add_zero, zero_add]
    have hh : (1 - (top + rest)).PosSemidef := by
      have ht := gram_psd (1 - (top + rest))
      rwa [hp.complement.symm, hp.complement.idem] at ht
    have he : ((1/16 : ℝ) • (1 : Op) - ((9/16 : ℝ) • top + (1/16 : ℝ) • rest)) *
        (1 - top) = (1/16 : ℝ) • (1 - (top + rest)) := by
      simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_sub, Matrix.mul_one, top_projector.idem, rest_top, smul_zero]
      module
    rw [he]
    exact hh.smul (by norm_num)

theorem best_single (B : Op) (hb : (rearrange B).rank ≤ 1) :
    ‖M - S‖ ≤ ‖M - B‖ := by
  obtain ⟨Q, hq, ht, hfix⟩ := range_projector (rearrange B)
  have htr : Q.trace ≤ top.trace := by
    rw [top_trace]
    exact ht.trans (by exact_mod_cast hb)
  rw [← rearrange_norm (M - S), ← rearrange_norm (M - B), map_sub, map_sub,
    ← top_recovers_sep]
  exact projected_optimal pair_leading (by norm_num) hq htr hfix

theorem one_vs_two :
    ‖M - raw M budget1‖ ^ 2 = 1 / 16 ∧ ‖M - raw M budget2‖ = 0 := by
  have hs : (rearrange S).rank ≤ 1 := by
    rw [sep_eq, rearrange_kronecker]
    exact Matrix.rank_vecMulVec_le _ _
  have he := le_antisymm (kronecker_optimal M S budget1 hs)
    (best_single _ (raw_rank M budget1))
  rw [he, exact_errors.2, raw_two, sub_self, norm_zero]
  exact ⟨rfl, rfl⟩

theorem beats_every_product (U V : Small) :
    ‖population 1 - E‖ < ‖population 1 - Matrix.kronecker U V‖ := by
  rw [population_one]
  apply lt_of_lt_of_le strict_witness
  apply best_single
  rw [rearrange_kronecker]
  exact Matrix.rank_vecMulVec_le _ _

end Curvature.Witness
