module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
The index order is ((i,k),(j,l)). A Kronecker product acts on a matrix W
by U * W * Vᵀ. All norms of matrices in this project are Frobenius norms.
-/

@[expose] public section
noncomputable section
open Matrix WithLp
open scoped Kronecker Matrix.Norms.Frobenius
namespace Curvature

variable {m n : Type} {N q : ℕ}

/-- Read the entries in row-column order. -/
def flat (A : Matrix m n ℝ) (p : m × n) : ℝ := A p.1 p.2

/-- Van Loan–Pitsianis rearrangement and its inverse as a linear equivalence. -/
def rearrange :
    Matrix (m × n) (m × n) ℝ ≃ₗ[ℝ] Matrix (m × m) (n × n) ℝ where
  toFun H := Matrix.of fun ij kl => H (ij.1, kl.1) (ij.2, kl.2)
  invFun T := Matrix.of fun ik jl => T (ik.1, jl.1) (ik.2, jl.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rearrange_apply (H : Matrix (m × n) (m × n) ℝ) (ij : m × m) (kl : n × n) :
    rearrange H ij kl = H (ij.1, kl.1) (ij.2, kl.2) := rfl

theorem rearrange_kronecker (U : Matrix m m ℝ) (V : Matrix n n ℝ) :
    rearrange (Matrix.kronecker U V) = Matrix.vecMulVec (flat U) (flat V) := rfl

/-- A list of q pairs of factors may contain zero terms. -/
def terms (U : Fin q → Matrix m m ℝ) (V : Fin q → Matrix n n ℝ) :=
  ∑ i, Matrix.kronecker (U i) (V i)

theorem rearrange_terms (U : Fin q → Matrix m m ℝ) (V : Fin q → Matrix n n ℝ) :
    rearrange (terms U V) =
      (Matrix.of fun p i => flat (U i) p) * (Matrix.of fun i p => flat (V i) p) := by
  ext p r
  simp only [terms, map_sum, rearrange_kronecker, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Matrix.mul_apply, Matrix.of_apply]

theorem rank_rearrange_terms [Fintype n] (U : Fin q → Matrix m m ℝ)
    (V : Fin q → Matrix n n ℝ) : (rearrange (terms U V)).rank ≤ q := by
  rw [rearrange_terms]
  apply (Matrix.rank_mul_le _ _).trans
  apply (min_le_left _ _).trans
  simpa using Matrix.rank_le_card_width (Matrix.of fun (p : m × m) i => flat (U i) p)

def average (G : Fin N → Matrix m m ℝ) := (N : ℝ)⁻¹ • ∑ i, G i

def empirical (G : Fin N → Matrix m m ℝ) (A : Fin N → Matrix n n ℝ) :=
  (N : ℝ)⁻¹ • terms G A

def separate (G : Fin N → Matrix m m ℝ) (A : Fin N → Matrix n n ℝ) :=
  Matrix.kronecker (average G) (average A)

def centered (G : Fin N → Matrix m m ℝ) (A : Fin N → Matrix n n ℝ) :=
  empirical (fun i => G i - average G) (fun i => A i - average A)

/-- The centered cross moment plus the mean product is the full empirical moment. -/
theorem centered_eq (hN : 0 < N) (G : Fin N → Matrix m m ℝ)
    (A : Fin N → Matrix n n ℝ) : centered G A = empirical G A - separate G A := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [centered, empirical, terms, separate, average, Matrix.sum_apply, Matrix.kronecker,
    Matrix.kronecker_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

variable [Fintype m] [Fintype n]

/-- Mathlib's matrix inner product with identity weight, i.e. the Frobenius product. -/
def frobInner (A B : Matrix m n ℝ) : ℝ := by
  classical
  let I : Matrix n n ℝ := 1
  have hi : I.PosSemidef := Matrix.PosSemidef.one
  letI := Matrix.toMatrixSeminormedAddCommGroup m I hi
  letI := Matrix.toMatrixInnerProductSpace m I hi
  exact inner ℝ A B

theorem frobInner_eq_sum (A B : Matrix m n ℝ) :
    frobInner A B = ∑ i, ∑ j, A i j * B i j := by
  classical
  change (B * (1 : Matrix n n ℝ) * Aᴴ).trace = _
  simp [Matrix.trace, Matrix.mul_apply, mul_comm]

theorem frobInner_eq_euclidean (A B : Matrix m n ℝ) :
    frobInner A B = inner ℝ (toLp 2 (flat A) : EuclideanSpace ℝ (m × n))
      (toLp 2 (flat B) : EuclideanSpace ℝ (m × n)) := by
  simp [frobInner_eq_sum, EuclideanSpace.inner_toLp_toLp, dotProduct, Fintype.sum_prod_type,
    flat, mul_comm]

theorem frobInner_eq_trace (A B : Matrix m n ℝ) :
    frobInner A B = (A * Bᵀ).trace := by
  simp [frobInner_eq_sum, Matrix.trace, Matrix.mul_apply]

theorem frobInner_self (A : Matrix m n ℝ) : frobInner A A = ‖A‖ ^ 2 := by
  rw [frobInner_eq_trace]
  simpa using (Matrix.frobenius_norm_sq_eq_trace A).symm

theorem norm_sq_entries (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  rw [← frobInner_self, frobInner_eq_sum]
  simp only [sq]

theorem rearrange_inner (H J : Matrix (m × n) (m × n) ℝ) :
    frobInner (rearrange H) (rearrange J) = frobInner H J := by
  simp only [frobInner_eq_sum, Fintype.sum_prod_type, rearrange_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

theorem rearrange_norm (H : Matrix (m × n) (m × n) ℝ) : ‖rearrange H‖ = ‖H‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← frobInner_self, ← frobInner_self, rearrange_inner]

def rearrangeIsometry :
    Matrix (m × n) (m × n) ℝ ≃ₗᵢ[ℝ] Matrix (m × m) (n × n) ℝ :=
  { rearrange with norm_map' := rearrange_norm }

/-- Matrix-free application with the same index order as the rearrangement. -/
theorem kronecker_action (U : Matrix m m ℝ) (V : Matrix n n ℝ) (W : Matrix m n ℝ) :
    Matrix.kronecker U V *ᵥ flat W = flat (U * W * Vᵀ) := by
  funext ⟨i,k⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker,
    Matrix.kronecker_apply, flat, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro j _
  ring

end Curvature
