module

public import Curvature.Basic

/-!
A truncation may be indefinite. Its distance to a positive semidefinite
matrix controls how far a quadratic form can fall below zero. The extra
margin gives a user-specified bound on the spectral condition number.
-/

@[expose] public section
noncomputable section
open Matrix WithLp
open scoped Kronecker Matrix.Norms.Frobenius
namespace Curvature

variable {m n ι : Type} {N q : ℕ}

theorem empirical_psd {G : Fin N → Matrix m m ℝ} {A : Fin N → Matrix n n ℝ}
    (hg : ∀ i, (G i).PosSemidef) (ha : ∀ i, (A i).PosSemidef) :
    (empirical G A).PosSemidef := by
  unfold empirical terms
  apply Matrix.PosSemidef.smul _ (by positivity)
  apply Matrix.posSemidef_sum
  exact fun i _ => (hg i).kronecker (ha i)

theorem terms_hermitian {U : Fin q → Matrix m m ℝ} {V : Fin q → Matrix n n ℝ}
    (hu : ∀ i, (U i).IsHermitian) (hv : ∀ i, (V i).IsHermitian) :
    (terms U V).IsHermitian := by
  unfold IsHermitian
  ext ⟨i,k⟩ ⟨j,l⟩
  have hu' (t : Fin q) : U t j i = U t i j := by
    simpa using congrArg (fun Z : Matrix m m ℝ => Z i j) (hu t).eq
  have hv' (t : Fin q) : V t l k = V t k l := by
    simpa using congrArg (fun Z : Matrix n n ℝ => Z k l) (hv t).eq
  simp only [terms, Matrix.conjTranspose_apply, star_trivial, Matrix.sum_apply,
    Matrix.kronecker, Matrix.kronecker_apply, hu', hv']

variable [Fintype ι]

theorem energy_nonneg (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simpa using dotProduct_star_self_nonneg x

theorem energy_pos {x : ι → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (energy_nonneg x) (fun h => hx (dotProduct_self_eq_zero.mp h.symm))

theorem outer_norm (x : ι → ℝ) : ‖vecMulVec x x‖ = x ⬝ᵥ x := by
  apply (sq_eq_sq₀ (norm_nonneg _) (energy_nonneg x)).mp
  rw [norm_sq_entries]
  simp only [vecMulVec_apply, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [dotProduct, sq]

theorem quadratic_bound (E : Matrix ι ι ℝ) (x : ι → ℝ) :
    |x ⬝ᵥ E *ᵥ x| ≤ ‖E‖ * (x ⬝ᵥ x) := by
  have hid : (E * vecMulVec x x).trace = x ⬝ᵥ E *ᵥ x := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply, dotProduct,
      Matrix.mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h := Matrix.norm_trace_mul_le_frobenius_norm E (vecMulVec x x)
  rwa [hid, Real.norm_eq_abs, outer_norm] at h

/-- Shrinkage toward one prior observation. -/
def weight (N : ℕ) : ℝ := (N : ℝ) / ((N : ℝ) + 1)

/-- Minimum eigenvalue certificate, where s is a positive prior scale and K > 1. -/
def margin (N : ℕ) (s K : ℝ) (H B : Matrix ι ι ℝ) : ℝ :=
  max (s / ((N : ℝ) + 1)) (weight N * (‖H - B‖ + ‖B‖) / (K - 1))

def shift (N : ℕ) (s K : ℝ) (H B : Matrix ι ι ℝ) :=
  margin N s K H B + weight N * ‖H - B‖

theorem weight_nonneg (N : ℕ) : 0 ≤ weight N := by unfold weight; positivity

theorem margin_pos {s : ℝ} (hs : 0 < s) (K : ℝ) (N : ℕ) (H B : Matrix ι ι ℝ) :
    0 < margin N s K H B :=
  lt_of_lt_of_le (by positivity : 0 < s / ((N : ℝ) + 1)) (le_max_left _ _)

theorem shift_pos {s : ℝ} (hs : 0 < s) (K : ℝ) (N : ℕ) (H B : Matrix ι ι ℝ) :
    0 < shift N s K H B :=
  add_pos_of_pos_of_nonneg (margin_pos hs K N H B)
    (mul_nonneg (weight_nonneg N) (norm_nonneg _))

variable [DecidableEq ι]

/-- Mathematical specification. Both norms can be read from the small singular spectrum. -/
def regularize (N : ℕ) (s K : ℝ) (H B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  weight N • B + shift N s K H B • (1 : Matrix ι ι ℝ)

theorem regularize_hermitian (N : ℕ) (s K : ℝ) (H : Matrix ι ι ℝ)
    {B : Matrix ι ι ℝ} (hb : B.IsHermitian) :
    (regularize N s K H B).IsHermitian := by
  exact (hb.smul (by simp [IsSelfAdjoint])).add
    (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint]))

/-- Two-sided Rayleigh bounds, also valid on the null space of H. -/
theorem regularize_window (N : ℕ) (s : ℝ) {K : ℝ} (hk : 1 < K)
    {H : Matrix ι ι ℝ} (hh : H.PosSemidef) (B : Matrix ι ι ℝ) (x : ι → ℝ) :
    margin N s K H B * (x ⬝ᵥ x) ≤ x ⬝ᵥ regularize N s K H B *ᵥ x ∧
    x ⬝ᵥ regularize N s K H B *ᵥ x ≤ K * margin N s K H B * (x ⬝ᵥ x) := by
  have ht : 0 ≤ x ⬝ᵥ H *ᵥ x := by simpa using hh.dotProduct_mulVec_nonneg x
  have hr := (abs_le.mp (quadratic_bound (H - B) x)).2
  rw [Matrix.sub_mulVec, dotProduct_sub] at hr
  have ha := weight_nonneg N
  have hu := (abs_le.mp (quadratic_bound B x)).2
  have hc : weight N * (‖H - B‖ + ‖B‖) ≤ margin N s K H B * (K - 1) :=
    (div_le_iff₀ (sub_pos.mpr hk)).mp (le_max_right _ _)
  simp only [regularize, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, shift]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hr ha, mul_nonneg ha ht]
  · linarith only [mul_le_mul_of_nonneg_left hu ha,
      mul_le_mul_of_nonneg_right hc (energy_nonneg x)]

theorem regularize_posDef (N : ℕ) {s K : ℝ} (hs : 0 < s) (hk : 1 < K)
    {H B : Matrix ι ι ℝ} (hh : H.PosSemidef) (hb : B.IsHermitian) :
    (regularize N s K H B).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (regularize_hermitian N s K H hb)
  intro x hx
  simpa using lt_of_lt_of_le (mul_pos (margin_pos hs K N H B) (energy_pos hx))
    (regularize_window N s hk hh B x).1

/-- Every eigenvalue lies in the same explicit interval [c,Kc]. -/
theorem eigenvalue_window (N : ℕ) (s : ℝ) {K : ℝ} (hk : 1 < K)
    {H B : Matrix ι ι ℝ} (hh : H.PosSemidef) (hb : B.IsHermitian) (i : ι) :
    (regularize_hermitian N s K H hb).eigenvalues i ∈
      Set.Icc (margin N s K H B) (K * margin N s K H B) := by
  let he := regularize_hermitian N s K H hb
  let x : ι → ℝ := (he.eigenvectorBasis i).ofLp
  have hx : x ≠ 0 := by
    intro h
    apply he.eigenvectorBasis.orthonormal.ne_zero i
    ext j
    exact congrFun h j
  have hw := regularize_window N s hk hh B x
  have heq : regularize N s K H B *ᵥ x = he.eigenvalues i • x :=
    he.mulVec_eigenvectorBasis i
  rw [heq, dotProduct_smul, smul_eq_mul] at hw
  exact ⟨le_of_mul_le_mul_right hw.1 (energy_pos hx),
    le_of_mul_le_mul_right hw.2 (energy_pos hx)⟩

variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The estimator accepts the q retained pairs and the original paired samples. -/
def estimate (G : Fin N → Matrix m m ℝ) (A : Fin N → Matrix n n ℝ)
    (U : Fin q → Matrix m m ℝ) (V : Fin q → Matrix n n ℝ) (s K : ℝ) :=
  regularize N s K (empirical G A) (terms U V)

theorem estimate_as_terms (G : Fin N → Matrix m m ℝ) (A : Fin N → Matrix n n ℝ)
    (U : Fin q → Matrix m m ℝ) (V : Fin q → Matrix n n ℝ) (s K : ℝ) :
    estimate G A U V s K = terms (fun j => weight N • U j) V +
      shift N s K (empirical G A) (terms U V) • (1 : Matrix (m × n) (m × n) ℝ) := by
  simp only [estimate, regularize, terms, Matrix.kronecker, Matrix.smul_kronecker,
    Finset.smul_sum]

theorem estimate_posDef {G : Fin N → Matrix m m ℝ} {A : Fin N → Matrix n n ℝ}
    {U : Fin q → Matrix m m ℝ} {V : Fin q → Matrix n n ℝ} {s K : ℝ}
    (hs : 0 < s) (hk : 1 < K) (hg : ∀ i, (G i).PosSemidef)
    (ha : ∀ i, (A i).PosSemidef) (hu : ∀ i, (U i).IsHermitian)
    (hv : ∀ i, (V i).IsHermitian) : (estimate G A U V s K).PosDef :=
  regularize_posDef N hs hk (empirical_psd hg ha) (terms_hermitian hu hv)

end Curvature
