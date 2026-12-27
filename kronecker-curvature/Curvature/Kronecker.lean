module

public import Curvature.Truncation
public import Curvature.Regularization

/-!
Recover exactly q stored pairs from the rearranged truncation. For empirical
moments of real PSD factors we also prove that the truncation is symmetric.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Frobenius Kronecker
namespace Curvature

variable {m n : Type} [Fintype m] [Fintype n] {q N : ℕ}

/-- We require a positive budget strictly smaller than either rearranged dimension. -/
structure Budget (m n : Type) [Fintype m] [Fintype n] (q : ℕ) : Prop where
  pos : 0 < q
  small : q < min (Fintype.card m ^ 2) (Fintype.card n ^ 2)

theorem Budget.left (h : Budget m n q) : q < Fintype.card (m × m) := by
  simpa only [Fintype.card_prod, sq] using (lt_min_iff.mp h.small).1

variable [DecidableEq m]

def leftFactor (H : Matrix (m × n) (m × n) ℝ) (h : Budget m n q) (a : Fin q) :
    Matrix m m ℝ := Matrix.of fun i j => leftCols (rearrange H) h.left (i,j) a

def rightFactor (H : Matrix (m × n) (m × n) ℝ) (h : Budget m n q) (a : Fin q) :
    Matrix n n ℝ := Matrix.of fun k l => rightRows (rearrange H) h.left a (k,l)

/-- A q-term unregularized approximation, without an identity shift. -/
def raw (H : Matrix (m × n) (m × n) ℝ) (h : Budget m n q) :=
  terms (leftFactor H h) (rightFactor H h)

theorem raw_rearrange (H : Matrix (m × n) (m × n) ℝ) (h : Budget m n q) :
    rearrange (raw H h) = truncate (rearrange H) h.left := by
  rw [raw, rearrange_terms]
  rfl

theorem raw_rank (H : Matrix (m × n) (m × n) ℝ) (h : Budget m n q) :
    (rearrange (raw H h)).rank ≤ q := rank_rearrange_terms _ _

/-- Unrestricted best q-term Kronecker approximation, including nonsymmetric competitors. -/
theorem kronecker_optimal (H B : Matrix (m × n) (m × n) ℝ) (h : Budget m n q)
    (hB : (rearrange B).rank ≤ q) : ‖H - raw H h‖ ≤ ‖H - B‖ := by
  rw [← rearrange_norm (H - raw H h), ← rearrange_norm (H - B), map_sub, map_sub, raw_rearrange]
  exact truncation_optimal _ _ _ hB

theorem optimal_over_terms (H : Matrix (m × n) (m × n) ℝ) (h : Budget m n q)
    {p : ℕ} (hp : p ≤ q) (U : Fin p → Matrix m m ℝ) (V : Fin p → Matrix n n ℝ) :
    ‖H - raw H h‖ ≤ ‖H - terms U V‖ :=
  kronecker_optimal _ _ h ((rank_rearrange_terms U V).trans hp)

/-- With a *fixed* baseline S the optimization target is H - S. -/
theorem anchored_optimal (H S B : Matrix (m × n) (m × n) ℝ) (h : Budget m n q)
    (hB : (rearrange B).rank ≤ q) : ‖H - (S + raw (H - S) h)‖ ≤ ‖H - (S + B)‖ := by
  rw [← sub_sub, ← sub_sub]
  exact kronecker_optimal (H - S) B h hB

theorem raw_energy (H : Matrix (m × n) (m × n) ℝ) (h : Budget m n q) :
    ‖raw H h‖ ^ 2 = ∑ i ∈ headSet h.left, energies (rearrange H) i := by
  rw [← rearrange_norm, raw_rearrange, retained_energy]

theorem raw_residual (H : Matrix (m × n) (m × n) ℝ) (h : Budget m n q) :
    ‖H - raw H h‖ ^ 2 = ∑ i ∈ Finset.univ \ headSet h.left, energies (rearrange H) i := by
  rw [← rearrange_norm, map_sub, raw_rearrange, discarded_energy]

omit [Fintype m] [Fintype n] [DecidableEq m] in
theorem empirical_column_swap {G : Fin N → Matrix m m ℝ} {A : Fin N → Matrix n n ℝ}
    (ha : ∀ i, (A i).PosSemidef) (k l : n) (z : m × m) :
    rearrange (empirical G A) z (l,k) = rearrange (empirical G A) z (k,l) := by
  have hv (i : Fin N) : A i l k = A i k l := by
    simpa using congrArg (fun X : Matrix n n ℝ => X k l) (ha i).isHermitian.eq
  simp only [rearrange_apply, empirical, terms, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.kronecker, Matrix.kronecker_apply, hv]

/-- The right rows are linear combinations of the symmetric A samples. -/
theorem right_symmetric {G : Fin N → Matrix m m ℝ} {A : Fin N → Matrix n n ℝ}
    (ha : ∀ i, (A i).PosSemidef) (h : Budget m n q) (a : Fin q) :
    (rightFactor (empirical G A) h a)ᵀ = rightFactor (empirical G A) h a := by
  ext k l
  have he := empirical_column_swap (G := G) ha k l
  simp only [Matrix.transpose_apply, rightFactor, Matrix.of_apply, rightRows, Matrix.mul_apply, he]

omit [Fintype m] [Fintype n] [DecidableEq m] in
theorem symm_terms (U : Fin q → Matrix m m ℝ) (V : Fin q → Matrix n n ℝ)
    (hv : ∀ i, (V i)ᵀ = V i) :
    terms (fun i => (1/2 : ℝ) • (U i + (U i)ᵀ)) V =
      (1/2 : ℝ) • (terms U V + (terms U V)ᵀ) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  have he (a : Fin q) : V a l k = V a k l :=
    congrArg (fun X : Matrix n n ℝ => X k l) (hv a)
  simp only [terms, Matrix.smul_apply, Matrix.sum_apply, Matrix.kronecker,
    Matrix.kronecker_apply, Matrix.add_apply, Matrix.transpose_apply, he, smul_eq_mul,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem midpoint_identity {ι κ : Type} [Fintype ι] [Fintype κ] (H B C : Matrix ι κ ℝ) :
    ‖H - B‖ ^ 2 + ‖H - C‖ ^ 2 =
      2 * ‖H - (1/2 : ℝ) • (B + C)‖ ^ 2 + (1/2 : ℝ) * ‖B - C‖ ^ 2 := by
  simp only [norm_sq_entries, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [DecidableEq m] in
/-- Averaging with the transpose is still a q-term competitor because the
right factors are symmetric. Strict convexity then forces equality. -/
theorem symmetric_optimal {H : Matrix (m × n) (m × n) ℝ} (hh : Hᵀ = H)
    (U : Fin q → Matrix m m ℝ) (V : Fin q → Matrix n n ℝ)
    (hv : ∀ i, (V i)ᵀ = V i)
    (ho : ∀ U' : Fin q → Matrix m m ℝ, ‖H - terms U V‖ ≤ ‖H - terms U' V‖) :
    (terms U V).IsHermitian := by
  let B := terms U V
  have he : ‖H - Bᵀ‖ = ‖H - B‖ := by
    rw [← Matrix.frobenius_norm_transpose (H - B), transpose_sub, hh]
  have hb : ‖H - B‖ ≤ ‖H - (1/2 : ℝ) • (B + Bᵀ)‖ := by
    have hm := symm_terms U V hv
    rw [← show _ = (1/2 : ℝ) • (B + Bᵀ) from hm]
    exact ho _
  have hm := midpoint_identity H B Bᵀ
  rw [he] at hm
  have heq : ‖B - Bᵀ‖ ^ 2 = 0 := by
    nlinarith only [hm, sq_nonneg ‖B - Bᵀ‖, (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hb]
  have hs : Bᵀ = B := (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp heq))).symm
  exact Matrix.isHermitian_iff_isSymm.mpr hs

theorem raw_hermitian {G : Fin N → Matrix m m ℝ} {A : Fin N → Matrix n n ℝ}
    (hg : ∀ i, (G i).PosSemidef) (ha : ∀ i, (A i).PosSemidef) (h : Budget m n q) :
    (raw (empirical G A) h).IsHermitian := by
  apply symmetric_optimal (empirical_psd hg ha).isHermitian.isSymm _ _ (right_symmetric ha h)
  exact fun U' => optimal_over_terms _ h le_rfl U' _

end Curvature
