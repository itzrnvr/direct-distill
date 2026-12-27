module

public import Curvature.Projection

/-!
Diagonal masks give explicit spectral projections. The range projector of a
competitor is formed from the support of its squared singular values.
The matrices here specify the exact answer, independently of the small-core
algorithm used to evaluate it.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Frobenius
namespace Curvature

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable (U : Matrix.unitaryGroup ι ℝ) (d e : ι → ℝ)

/-- Conjugate a real diagonal matrix by the orthogonal matrix U. -/
def spectralForm : Matrix ι ι ℝ := U.val * diagonal d * U.valᵀ

theorem ortho_left : U.valᵀ * U.val = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_star_mul_self U

theorem ortho_right : U.val * U.valᵀ = 1 := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
  exact Unitary.coe_mul_star_self U

theorem spectral_eq {S : Matrix ι ι ℝ} (h : S.IsHermitian) :
    S = spectralForm h.eigenvectorUnitary h.eigenvalues := by
  simpa [spectralForm, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Function.comp_def] using h.spectral_theorem

theorem spectral_diag :
    U.valᵀ * spectralForm U d * U.val = diagonal d := by
  unfold spectralForm
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ortho_left, Matrix.one_mul,
    Matrix.mul_assoc, ortho_left, Matrix.mul_one]

theorem spectral_trace : (spectralForm U d).trace = ∑ i, d i := by
  rw [spectralForm, trace_mul_cycle, ortho_left, Matrix.one_mul, trace_diagonal]

theorem spectral_mul :
    spectralForm U d * spectralForm U e = spectralForm U (fun i => d i * e i) := by
  unfold spectralForm
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (U.val * diagonal d),
    ortho_left, Matrix.mul_one, Matrix.mul_assoc U.val, diagonal_mul_diagonal]

theorem spectral_sub :
    spectralForm U d - spectralForm U e = spectralForm U (fun i => d i - e i) := by
  unfold spectralForm
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]

theorem spectral_const (c : ℝ) :
    spectralForm U (fun _ => c) = c • (1 : Matrix ι ι ℝ) := by
  have hd : diagonal (fun _ : ι => c) = c • (1 : Matrix ι ι ℝ) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [spectralForm, hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ortho_right]

theorem spectral_psd (h : ∀ i, 0 ≤ d i) : (spectralForm U d).PosSemidef := by
  have hd : (diagonal d).PosSemidef := Matrix.posSemidef_diagonal_iff.mpr h
  simpa only [spectralForm, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hd.mul_mul_conjTranspose_same U.val

def mask (s : Finset ι) (i : ι) : ℝ := if i ∈ s then 1 else 0

def select (s : Finset ι) := spectralForm U (mask s)

theorem select_trace (s : Finset ι) : (select U s).trace = (s.card : ℝ) := by
  rw [select, spectral_trace]
  simp [mask, Finset.sum_ite_mem]

theorem select_projector (s : Finset ι) : Projector (select U s) := by
  constructor
  · unfold select spectralForm
    rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  · unfold select
    rw [spectral_mul]
    congr 1
    funext i
    by_cases h : i ∈ s <;> simp [mask, h]

theorem select_leading (s : Finset ι) (a b : ℝ) (hab : b ≤ a)
    (h₁ : ∀ i ∈ s, a ≤ d i) (h₂ : ∀ i ∉ s, d i ≤ b) :
    Leading (spectralForm U d) (select U s) a b := by
  refine ⟨select_projector U s, hab, ?_, ?_⟩
  · rw [← spectral_const U a, spectral_sub, select, spectral_mul]
    apply spectral_psd
    intro i
    by_cases hi : i ∈ s
    · simpa [mask, hi] using sub_nonneg.mpr (h₁ i hi)
    · simp [mask, hi]
  · have ho : (1 : Matrix ι ι ℝ) = spectralForm U (fun _ => 1) := by
      simp only [spectral_const, one_smul]
    rw [← spectral_const U b, spectral_sub, select, ho, spectral_sub, spectral_mul]
    apply spectral_psd
    intro i
    by_cases hi : i ∈ s
    · simp [mask, hi]
    · simpa [mask, hi] using sub_nonneg.mpr (h₂ i hi)

omit [Fintype ι] [DecidableEq ι] in
theorem gram_psd (A : Matrix ι κ ℝ) : (A * Aᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose A

/-- Any competitor is fixed by a projector of trace at most its rank. -/
theorem range_projector (B : Matrix ι κ ℝ) :
    ∃ Q : Matrix ι ι ℝ, Projector Q ∧ Q.trace ≤ (B.rank : ℝ) ∧ Q * B = B := by
  classical
  let h := (gram_psd B).isHermitian
  let V := h.eigenvectorUnitary
  let w := h.eigenvalues
  let s := Finset.univ.filter (fun i => w i ≠ 0)
  have hs : B * Bᵀ = spectralForm V w := spectral_eq h
  have hQ := select_projector V s
  refine ⟨select V s, hQ, ?_, ?_⟩
  · have he : (diagonal w).rank = s.card := by
      rw [Matrix.rank_diagonal, Fintype.card_subtype]
    have hr : (diagonal w).rank ≤ B.rank := by
      rw [← spectral_diag V w, ← hs]
      exact (Matrix.rank_mul_le_left _ _).trans
        ((Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _))
    rw [select_trace, ← he]
    exact_mod_cast hr
  · have hfix : B * Bᵀ * select V s = B * Bᵀ := by
      rw [hs, select, spectral_mul]
      congr 1
      funext i
      by_cases hwi : w i = 0 <;> simp [mask, s, hwi]
    have hn := projection_error hQ B
    rw [hfix, ← norm_sq_trace, sub_self] at hn
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))).symm

end Curvature
