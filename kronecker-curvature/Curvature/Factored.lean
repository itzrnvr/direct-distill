module

public import Curvature.SmallCore

/-!
Mean plus centered features, an exact thin-QR reduction, and a small-core
constructor that has no large operator as an argument. The QR equations
are the only input certificates for the compression step.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Frobenius
namespace Curvature

variable {m n α β : Type} {N q : ℕ}

/-- The first column is the mean. The other columns are scaled deviations. -/
def features (G : Fin N → Matrix m m ℝ) : Matrix (m × m) (Option (Fin N)) ℝ :=
  Matrix.of fun p j => match j with
  | none => flat (average G) p
  | some i => flat (G i - average G) p / Real.sqrt (N : ℝ)

theorem feature_product (G : Fin N → Matrix m m ℝ) (A : Fin N → Matrix n n ℝ) (hN : 0 < N) :
    rearrange (empirical G A) = features G * (features A)ᵀ := by
  have hm : empirical G A = separate G A + centered G A := by
    rw [centered_eq hN]
    abel
  rw [hm, map_add]
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_option]
  simp only [Matrix.transpose_apply, features, Matrix.of_apply, flat, rearrange_apply,
    separate, centered, empirical, terms, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply, Matrix.kronecker, Matrix.kronecker_apply, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [div_mul_div_comm, ← sq, Real.sq_sqrt (by positivity : 0 ≤ (N : ℝ)), div_eq_inv_mul]

variable [Fintype α] [Fintype β] [DecidableEq α]

/-- L and R lift columns of the core back to the two factor spaces. -/
def coreLeft (L : Matrix (m × m) α ℝ) (C : Matrix α β ℝ) (hq : q < Fintype.card α)
    (a : Fin q) : Matrix m m ℝ :=
  Matrix.of fun i j => (L * leftCols C hq) (i,j) a

def coreRight (R : Matrix (n × n) β ℝ) (C : Matrix α β ℝ) (hq : q < Fintype.card α)
    (a : Fin q) : Matrix n n ℝ :=
  Matrix.of fun k l => (rightRows C hq * Rᵀ) a (k,l)

def coreRaw (L : Matrix (m × m) α ℝ) (R : Matrix (n × n) β ℝ)
    (C : Matrix α β ℝ) (hq : q < Fintype.card α) :=
  terms (coreLeft L C hq) (coreRight R C hq)

def coreFit (N : ℕ) (s K : ℝ) (L : Matrix (m × m) α ℝ) (R : Matrix (n × n) β ℝ)
    (C : Matrix α β ℝ) (hq : q < Fintype.card α) : Compact m n q :=
  storeFactors N s K ‖truncate C hq‖ ‖C - truncate C hq‖
    (coreLeft L C hq) (coreRight R C hq)

theorem core_rearrange (L : Matrix (m × m) α ℝ) (R : Matrix (n × n) β ℝ)
    (C : Matrix α β ℝ) (hq : q < Fintype.card α) :
    rearrange (coreRaw L R C hq) = L * truncate C hq * Rᵀ := by
  rw [coreRaw, rearrange_terms]
  change L * leftCols C hq * (rightRows C hq * Rᵀ) = _
  simp only [truncate, Matrix.mul_assoc]

variable [Fintype m] [Fintype n] [DecidableEq β]
variable {L : Matrix (m × m) α ℝ} {R : Matrix (n × n) β ℝ} {C : Matrix α β ℝ}
variable {H : Matrix (m × n) (m × n) ℝ}

theorem core_kronecker_optimal (hl : Lᵀ * L = 1) (hr : Rᵀ * R = 1)
    (hc : rearrange H = L * C * Rᵀ) (hq : q < Fintype.card α)
    (B : Matrix (m × n) (m × n) ℝ) (hb : (rearrange B).rank ≤ q) :
    ‖H - coreRaw L R C hq‖ ≤ ‖H - B‖ := by
  rw [← rearrange_norm (H - coreRaw L R C hq), ← rearrange_norm (H - B),
    map_sub, map_sub, core_rearrange, hc]
  exact small_core_optimal hl hr C hq _ hb

theorem core_norms (hl : Lᵀ * L = 1) (hr : Rᵀ * R = 1)
    (hc : rearrange H = L * C * Rᵀ) (hq : q < Fintype.card α) :
    ‖coreRaw L R C hq‖ = ‖truncate C hq‖ ∧ ‖H - coreRaw L R C hq‖ = ‖C - truncate C hq‖ := by
  constructor
  · rw [← rearrange_norm, core_rearrange, lift_norm hl hr]
  · rw [← rearrange_norm, map_sub, core_rearrange, hc, lift_error hl hr]

theorem core_hermitian {G : Fin N → Matrix m m ℝ} {A : Fin N → Matrix n n ℝ}
    (hg : ∀ i, (G i).PosSemidef) (ha : ∀ i, (A i).PosSemidef)
    (hl : Lᵀ * L = 1) (hr : Rᵀ * R = 1)
    (hc : rearrange (empirical G A) = L * C * Rᵀ) (hq : q < Fintype.card α) :
    (coreRaw L R C hq).IsHermitian := by
  have he : rightRows C hq * Rᵀ =
      ((leftCols C hq)ᵀ * Lᵀ) * rearrange (empirical G A) := by
    rw [hc, rightRows]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (leftCols C hq)ᵀ Lᵀ L, hl, Matrix.mul_one]
  have hv (a : Fin q) : (coreRight R C hq a)ᵀ = coreRight R C hq a := by
    ext k l
    have hcol := empirical_column_swap (G := G) ha k l
    change (rightRows C hq * Rᵀ) a (l,k) = (rightRows C hq * Rᵀ) a (k,l)
    rw [he]
    simp only [Matrix.mul_apply, hcol]
  apply symmetric_optimal (empirical_psd hg ha).isHermitian.isSymm _ _ hv
  intro U
  exact core_kronecker_optimal hl hr hc hq _ (rank_rearrange_terms U _)

variable [DecidableEq m] [DecidableEq n]

theorem core_spec (N : ℕ) (s K : ℝ) (hl : Lᵀ * L = 1) (hr : Rᵀ * R = 1)
    (hc : rearrange H = L * C * Rᵀ) (hq : q < Fintype.card α) :
    (coreFit N s K L R C hq).matrix = regularize N s K H (coreRaw L R C hq) := by
  obtain ⟨hk, ht⟩ := core_norms hl hr hc hq
  rw [coreFit, ← hk, ← ht]
  exact stored_spec N s K H _ _

/-- Factor-only path. No large input or assumed positivity of the truncation. -/
theorem qr_estimate_posDef {G : Fin N → Matrix m m ℝ} {A : Fin N → Matrix n n ℝ}
    {F : Matrix α (Option (Fin N)) ℝ} {J : Matrix β (Option (Fin N)) ℝ}
    (hN : 0 < N) (hg : ∀ i, (G i).PosSemidef) (ha : ∀ i, (A i).PosSemidef)
    (hl : Lᵀ * L = 1) (hr : Rᵀ * R = 1)
    (hx : features G = L * F) (hy : features A = R * J)
    (hq : q < Fintype.card α) {s K : ℝ} (hs : 0 < s) (hk : 1 < K) :
    (coreFit N s K L R (F * Jᵀ) hq).matrix.PosDef := by
  have hc := (feature_product G A hN).trans (qr_core hx hy)
  rw [core_spec N s K hl hr hc hq]
  exact regularize_posDef N hs hk (empirical_psd hg ha) (core_hermitian hg ha hl hr hc hq)

end Curvature
