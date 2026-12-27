module

public import Curvature.Kronecker

/-!
A fitted object only stores q pairs of small matrices and one positive shift.
The large matrix is its mathematical specification. The action uses no entry
of that matrix. The small-core implementation is treated separately.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Frobenius Kronecker
namespace Curvature

structure Compact (m n : Type) (q : ℕ) where
  left : Fin q → Matrix m m ℝ
  right : Fin q → Matrix n n ℝ
  gamma : ℝ

variable {m n : Type} {q N : ℕ}

def Compact.matrix [DecidableEq m] [DecidableEq n] (C : Compact m n q) :=
  terms C.left C.right + C.gamma • (1 : Matrix (m × n) (m × n) ℝ)

variable [Fintype m] [Fintype n]

def Compact.act (C : Compact m n q) (W : Matrix m n ℝ) :=
  (∑ j, C.left j * W * (C.right j)ᵀ) + C.gamma • W

variable [DecidableEq m] [DecidableEq n]

theorem Compact.action_correct (C : Compact m n q) (W : Matrix m n ℝ) :
    C.matrix *ᵥ flat W = flat (C.act W) := by
  rw [Compact.matrix, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  unfold terms
  rw [Matrix.sum_mulVec]
  simp_rw [kronecker_action]
  funext p
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, flat, Compact.act, Matrix.add_apply,
    Matrix.sum_apply, Matrix.smul_apply]

/-- The margin and the shift require just the retained and discarded norms. -/
def scalarMargin (N : ℕ) (s K kept tail : ℝ) : ℝ :=
  max (s / ((N : ℝ) + 1)) (weight N * (tail + kept) / (K - 1))

def storeFactors (N : ℕ) (s K kept tail : ℝ)
    (U : Fin q → Matrix m m ℝ) (V : Fin q → Matrix n n ℝ) : Compact m n q where
  left i := weight N • U i
  right := V
  gamma := scalarMargin N s K kept tail + weight N * tail

theorem stored_spec (N : ℕ) (s K : ℝ) (H : Matrix (m × n) (m × n) ℝ)
    (U : Fin q → Matrix m m ℝ) (V : Fin q → Matrix n n ℝ) :
    (storeFactors N s K ‖terms U V‖ ‖H - terms U V‖ U V).matrix =
      regularize N s K H (terms U V) := by
  simp only [Compact.matrix, storeFactors, scalarMargin, regularize, shift, margin, terms,
    Matrix.kronecker, Matrix.smul_kronecker, Finset.smul_sum]

def fit (G : Fin N → Matrix m m ℝ) (A : Fin N → Matrix n n ℝ)
    (h : Budget m n q) (s K : ℝ) : Compact m n q :=
  let H := empirical G A
  storeFactors N s K ‖raw H h‖ ‖H - raw H h‖ (leftFactor H h) (rightFactor H h)

theorem fit_spec (G : Fin N → Matrix m m ℝ) (A : Fin N → Matrix n n ℝ)
    (h : Budget m n q) (s K : ℝ) : (fit G A h s K).matrix =
      regularize N s K (empirical G A) (raw (empirical G A) h) :=
  stored_spec N s K _ _ _

theorem fit_posDef {G : Fin N → Matrix m m ℝ} {A : Fin N → Matrix n n ℝ}
    (h : Budget m n q) {s K : ℝ} (hs : 0 < s) (hk : 1 < K)
    (hg : ∀ i, (G i).PosSemidef) (ha : ∀ i, (A i).PosSemidef) :
    (fit G A h s K).matrix.PosDef := by
  rw [fit_spec]
  exact regularize_posDef N hs hk (empirical_psd hg ha) (raw_hermitian hg ha h)

theorem fit_shift_pos (G : Fin N → Matrix m m ℝ) (A : Fin N → Matrix n n ℝ)
    (h : Budget m n q) {s : ℝ} (hs : 0 < s) (K : ℝ) : 0 < (fit G A h s K).gamma :=
  shift_pos hs K N (empirical G A) (raw (empirical G A) h)

theorem fit_eigenvalues {G : Fin N → Matrix m m ℝ} {A : Fin N → Matrix n n ℝ}
    (h : Budget m n q) {s K : ℝ} (hs : 0 < s) (hk : 1 < K)
    (hg : ∀ i, (G i).PosSemidef) (ha : ∀ i, (A i).PosSemidef) (i : m × n) :
    (fit_posDef h hs hk hg ha).isHermitian.eigenvalues i ∈
      Set.Icc (margin N s K (empirical G A) (raw (empirical G A) h))
        (K * margin N s K (empirical G A) (raw (empirical G A) h)) := by
  have aux (M : Matrix (m × n) (m × n) ℝ)
      (heq : M = regularize N s K (empirical G A) (raw (empirical G A) h))
      (hm : M.IsHermitian) : hm.eigenvalues i ∈
      Set.Icc (margin N s K (empirical G A) (raw (empirical G A) h))
        (K * margin N s K (empirical G A) (raw (empirical G A) h)) := by
    subst M
    exact eigenvalue_window N s hk (empirical_psd hg ha) (raw_hermitian hg ha h) i
  exact aux _ (fit_spec G A h s K) (fit_posDef h hs hk hg ha).isHermitian

theorem fit_condition_bound {G : Fin N → Matrix m m ℝ} {A : Fin N → Matrix n n ℝ}
    (h : Budget m n q) {s K : ℝ} (hs : 0 < s) (hk : 1 < K)
    (hg : ∀ i, (G i).PosSemidef) (ha : ∀ i, (A i).PosSemidef) (i j : m × n) :
    (fit_posDef h hs hk hg ha).isHermitian.eigenvalues i /
      (fit_posDef h hs hk hg ha).isHermitian.eigenvalues j ≤ K := by
  have hi := fit_eigenvalues h hs hk hg ha i
  have hj := fit_eigenvalues h hs hk hg ha j
  exact (div_le_iff₀ (lt_of_lt_of_le (margin_pos hs K N _ _) hj.1)).mpr
    (hi.2.trans (mul_le_mul_of_nonneg_left hj.1 (by linarith)))

omit [DecidableEq n] in
/-- Whenever the empirical moment fits in q terms, its raw truncation is exact. -/
theorem exact_if_rank_le (H : Matrix (m × n) (m × n) ℝ) (h : Budget m n q)
    (hr : (rearrange H).rank ≤ q) : raw H h = H := by
  have he := kronecker_optimal H H h hr
  rw [sub_self, norm_zero] at he
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm he (norm_nonneg _)))).symm

end Curvature
