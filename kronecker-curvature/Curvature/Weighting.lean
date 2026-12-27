module

public import Curvature.Subspace

/-!
Weight W by the positive square root of a general curvature operator,
then restore its original shape. This bound works even when both curvatures
are singular. It uses no simultaneous diagonalization assumption.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Frobenius MatrixOrder
namespace Curvature

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A scalar consequence of testing two PSD squares on an eigenvector
of the difference of their roots. -/
theorem root_eigen_estimate {X Y : Matrix ι ι ℝ} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    {x : ι → ℝ} (hn : x ≠ 0) {r : ℝ} (hr : (X - Y) *ᵥ x = r • x) :
    r ^ 2 ≤ ‖X * X - Y * Y‖ := by
  let D := X - Y
  have hd : D.IsHermitian := hx.isHermitian.sub hy.isHermitian
  have hdx : D *ᵥ x = r • x := hr
  have hc : x ⬝ᵥ D *ᵥ (X *ᵥ x) = (X *ᵥ x) ⬝ᵥ D *ᵥ x := by
    simpa using hd.star_dotProduct_mulVec_comm x (X *ᵥ x)
  have he : x ⬝ᵥ (X * X - Y * Y) *ᵥ x =
      r * (x ⬝ᵥ X *ᵥ x + x ⬝ᵥ Y *ᵥ x) := by
    have hs : X * X - Y * Y = D * X + Y * D := by
      unfold D
      rw [Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [hs, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_add,
      hc, hdx, Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm (X *ᵥ x) x, mul_add]
  have ht : x ⬝ᵥ X *ᵥ x - x ⬝ᵥ Y *ᵥ x = r * (x ⬝ᵥ x) := by
    rw [← dotProduct_sub, ← Matrix.sub_mulVec, hr, dotProduct_smul, smul_eq_mul]
  have h₁ : 0 ≤ x ⬝ᵥ X *ᵥ x := by simpa using hx.dotProduct_mulVec_nonneg x
  have h₂ : 0 ≤ x ⬝ᵥ Y *ᵥ x := by simpa using hy.dotProduct_mulVec_nonneg x
  have h := abs_le.mp (quadratic_bound (X * X - Y * Y) x)
  rw [he] at h
  apply le_of_mul_le_mul_right _ (energy_pos hn)
  rcases le_total 0 r with hp | hp
  · linarith only [h.2, congrArg (fun z : ℝ => r * z) ht, mul_nonneg hp h₂]
  · linarith only [h.1, congrArg (fun z : ℝ => r * z) ht, mul_nonpos_of_nonpos_of_nonneg hp h₁]

theorem square_bound_of_eigen {D : Matrix ι ι ℝ} (hd : D.IsHermitian) {δ : ℝ}
    (h : ∀ i, (hd.eigenvalues i) ^ 2 ≤ δ) : (δ • (1 : Matrix ι ι ℝ) - Dᵀ * D).PosSemidef := by
  rw [show Dᵀ = D from hd.isSymm, spectral_eq hd, spectral_mul,
    ← spectral_const hd.eigenvectorUnitary δ, spectral_sub]
  apply spectral_psd
  intro i
  exact sub_nonneg.mpr (by simpa only [sq] using h i)

theorem root_energy_bound {X Y : Matrix ι ι ℝ} (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (w : ι → ℝ) :
    ((X - Y) *ᵥ w) ⬝ᵥ ((X - Y) *ᵥ w) ≤ ‖X * X - Y * Y‖ * (w ⬝ᵥ w) := by
  let hd := hx.isHermitian.sub hy.isHermitian
  have h : ∀ i, hd.eigenvalues i ^ 2 ≤ ‖X * X - Y * Y‖ := by
    intro i
    apply root_eigen_estimate hx hy _ (hd.mulVec_eigenvectorBasis i)
    intro he
    apply hd.eigenvectorBasis.orthonormal.ne_zero i
    ext j
    exact congrFun he j
  have ht := (square_bound_of_eigen hd h).dotProduct_mulVec_nonneg w
  have he : w ⬝ᵥ ((X - Y)ᵀ * (X - Y)) *ᵥ w =
      ((X - Y) *ᵥ w) ⬝ᵥ ((X - Y) *ᵥ w) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, he, sub_nonneg] using ht

variable {m n : Type} [Fintype m] [Fintype n]

theorem flat_energy (W : Matrix m n ℝ) : flat W ⬝ᵥ flat W = ‖W‖ ^ 2 := by
  rw [norm_sq_entries]
  simp only [dotProduct, Fintype.sum_prod_type, flat, sq]

variable [DecidableEq m] [DecidableEq n]

/-- The PSD square root from Mathlib's continuous functional calculus. -/
def weighted (H : Matrix (m × n) (m × n) ℝ) (W : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j => (CFC.sqrt H *ᵥ flat W) (i,j)

theorem weighted_energy {H : Matrix (m × n) (m × n) ℝ} (hh : H.PosSemidef)
    (W : Matrix m n ℝ) : ‖weighted H W‖ ^ 2 = flat W ⬝ᵥ H *ᵥ flat W := by
  have hx : (CFC.sqrt H).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)
  have ht : (CFC.sqrt H)ᵀ = CFC.sqrt H := hx.isHermitian.isSymm
  have he : flat (weighted H W) = CFC.sqrt H *ᵥ flat W := rfl
  rw [← flat_energy, he]
  calc
    _ = flat W ⬝ᵥ (CFC.sqrt H)ᵀ *ᵥ (CFC.sqrt H *ᵥ flat W) := by
      conv_rhs => rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = _ := by rw [ht, Matrix.mulVec_mulVec, CFC.sqrt_mul_sqrt_self H hh.nonneg]

theorem flat_weighted_sub (H B : Matrix (m × n) (m × n) ℝ) (W : Matrix m n ℝ) :
    flat (weighted H W - weighted B W) = (CFC.sqrt H - CFC.sqrt B) *ᵥ flat W := by
  rw [Matrix.sub_mulVec]
  rfl

theorem weighted_difference {H B : Matrix (m × n) (m × n) ℝ} (hh : H.PosSemidef)
    (hb : B.PosSemidef) (W : Matrix m n ℝ) :
    ‖weighted H W - weighted B W‖ ≤ Real.sqrt ‖H - B‖ * ‖W‖ := by
  have hx : (CFC.sqrt H).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)
  have hy : (CFC.sqrt B).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hr := root_energy_bound hx hy (flat W)
  rw [CFC.sqrt_mul_sqrt_self H hh.nonneg, CFC.sqrt_mul_sqrt_self B hb.nonneg,
    flat_energy, ← flat_weighted_sub, flat_energy] at hr
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (norm_nonneg _)]
  exact hr

/-- Compare equal-dimensional left singular subspaces for any PSD candidate B.
Set B to the estimate or to the separable baseline. -/
theorem weighted_subspace {H B : Matrix (m × n) (m × n) ℝ} (hh : H.PosSemidef)
    (hb : B.PosSemidef) (W : Matrix m n ℝ) {P Q : Matrix m m ℝ} {a b c d : ℝ}
    (hp : Leading (weighted H W * (weighted H W)ᵀ) P a b)
    (hq : Leading (weighted B W * (weighted B W)ᵀ) Q c d)
    (htr : P.trace = Q.trace) (hg : b < a) :
    ‖P - Q‖ ≤ 2 * ((‖weighted H W‖ + ‖weighted B W‖) *
      (Real.sqrt ‖H - B‖ * ‖W‖)) / (a - b) := by
  apply (singular_subspace_bound hp hq htr hg).trans
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (weighted_difference hh hb W)
      (by positivity)) (by norm_num)) (sub_nonneg.mpr hg.le)

/-- An error-only bound. The same function is used for both candidates. -/
def radius (x w δ gap : ℝ) : ℝ :=
  2 * ((2 * x + Real.sqrt δ * w) * (Real.sqrt δ * w)) / gap

theorem radius_mono {x w δ ε gap : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w)
    (hδε : δ ≤ ε) (hg : 0 < gap) :
    radius x w δ gap ≤ radius x w ε gap := by
  unfold radius
  have he := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hδε) hw
  apply div_le_div_of_nonneg_right _ hg.le
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact mul_le_mul (add_le_add_right he _) he (by positivity) (by positivity)

theorem error_only_bound {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {X Y : Matrix ι κ ℝ} {P Q : Matrix ι ι ℝ} {a b c d δ w : ℝ}
    (hp : Leading (X * Xᵀ) P a b) (hq : Leading (Y * Yᵀ) Q c d)
    (htr : P.trace = Q.trace) (hg : b < a) (he : ‖X - Y‖ ≤ Real.sqrt δ * w) :
    ‖P - Q‖ ≤ radius ‖X‖ w δ (a - b) := by
  have ht : ‖Y‖ ≤ ‖X‖ + ‖X - Y‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le X (X - Y)
  have hx : ‖X‖ + ‖Y‖ ≤ 2 * ‖X‖ + Real.sqrt δ * w := by linarith
  apply (singular_subspace_bound hp hq htr hg).trans
  unfold radius
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hg.le)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact mul_le_mul hx he (norm_nonneg _) ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hx)

theorem weighted_left_bound {H B : Matrix (m × n) (m × n) ℝ} (hh : H.PosSemidef)
    (hb : B.PosSemidef) (W : Matrix m n ℝ) {P Q : Matrix m m ℝ} {a b c d : ℝ}
    (hp : Leading (weighted H W * (weighted H W)ᵀ) P a b)
    (hq : Leading (weighted B W * (weighted B W)ᵀ) Q c d)
    (htr : P.trace = Q.trace) (hg : b < a) :
    ‖P - Q‖ ≤ radius ‖weighted H W‖ ‖W‖ ‖H - B‖ (a - b) :=
  error_only_bound hp hq htr hg (weighted_difference hh hb W)

theorem weighted_right_bound {H B : Matrix (m × n) (m × n) ℝ} (hh : H.PosSemidef)
    (hb : B.PosSemidef) (W : Matrix m n ℝ) {P Q : Matrix n n ℝ} {a b c d : ℝ}
    (hp : Leading ((weighted H W)ᵀ * weighted H W) P a b)
    (hq : Leading ((weighted B W)ᵀ * weighted B W) Q c d)
    (htr : P.trace = Q.trace) (hg : b < a) :
    ‖P - Q‖ ≤ radius ‖weighted H W‖ ‖W‖ ‖H - B‖ (a - b) := by
  let X := weighted H W
  let Y := weighted B W
  have hx : Leading (Xᵀ * Xᵀᵀ) P a b := by simpa only [transpose_transpose] using hp
  have hy : Leading (Yᵀ * Yᵀᵀ) Q c d := by simpa only [transpose_transpose] using hq
  have he : ‖Xᵀ - Yᵀ‖ ≤ Real.sqrt ‖H - B‖ * ‖W‖ := by
    rw [← transpose_sub, Matrix.frobenius_norm_transpose]
    exact weighted_difference hh hb W
  simpa only [Matrix.frobenius_norm_transpose] using error_only_bound hx hy htr hg he

end Curvature
