module

public import Curvature.Factored

/-!
Existence of thin factors for every sample count. Padding an orthonormal
basis up to q+1 columns deals with q ≥ N, including a single observation.
The spectral argument here proves existence only. Evaluating the estimator
can use any thin QR satisfying these equations.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Frobenius
namespace Curvature

variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] {k q N : ℕ}

theorem orthonormal_leftCols (X : Matrix ι σ ℝ) (hk : k < Fintype.card ι) :
    (leftCols X hk)ᵀ * leftCols X hk = 1 := by
  ext i j
  have he := congrArg (fun Z : Matrix ι ι ℝ => Z (firstIndices hk i) (firstIndices hk j))
    (ortho_left (rotation X))
  simpa only [Matrix.mul_apply, transpose_apply, Matrix.one_apply,
    (firstIndices hk).injective.eq_iff, leftCols, Matrix.of_apply] using he

omit [Fintype σ] in
/-- A permutation suffices when all of the ambient coordinates are needed. -/
theorem full_rows (X : Matrix ι σ ℝ) (hk : k = Fintype.card ι) :
    ∃ (L : Matrix ι (Fin k) ℝ) (F : Matrix (Fin k) σ ℝ), Lᵀ * L = 1 ∧ X = L * F := by
  let e : Fin k ≃ ι := Fintype.equivOfCardEq ((Fintype.card_fin k).trans hk)
  let L : Matrix ι (Fin k) ℝ := Matrix.of fun i j => if i = e j then 1 else 0
  let F : Matrix (Fin k) σ ℝ := Matrix.of fun i j => X (e i) j
  refine ⟨L, F, ?_, ?_⟩
  · ext i j
    simp [L, Matrix.mul_apply, Matrix.one_apply, Function.swap, eq_comm]
  · ext i j
    simp only [L, F, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (e.symm i)]
    · simp
    · intro b _ hb
      have hne : i ≠ e b := fun he => hb (e.symm_apply_eq.mpr he).symm
      simp [hne]
    · simp

theorem thin_exists (X : Matrix ι σ ℝ) (hk : k ≤ Fintype.card ι)
    (hX : X.rank ≤ k) :
    ∃ (L : Matrix ι (Fin k) ℝ) (F : Matrix (Fin k) σ ℝ), Lᵀ * L = 1 ∧ X = L * F := by
  rcases hk.eq_or_lt with he | hlt
  · exact full_rows X he
  · refine ⟨leftCols X hlt, rightRows X hlt, orthonormal_leftCols X hlt, ?_⟩
    have ht := truncation_optimal X X hlt hX
    rw [sub_self, norm_zero] at ht
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ht (norm_nonneg _)))

variable {m n : Type} [Fintype m] [Fintype n]

/-- Each side of the core is bounded by max(N+1,q+1), independent of mn. -/
def side (m : Type) [Fintype m] (N q : ℕ) : ℕ :=
  min (Fintype.card (m × m)) (max (N+1) (q+1))

theorem side_bound (m : Type) [Fintype m] (N q : ℕ) :
    side m N q ≤ max (N+1) (q+1) := min_le_right _ _

theorem Budget.room (h : Budget m n q) (N : ℕ) :
    q < Fintype.card (Fin (side m N q)) := by
  rw [Fintype.card_fin]
  exact lt_min h.left (lt_of_lt_of_le (Nat.lt_succ_self q) (le_max_right _ _))

variable [DecidableEq m] [DecidableEq n]

theorem feature_qr (G : Fin N → Matrix m m ℝ) (q : ℕ) :
    ∃ (L : Matrix (m × m) (Fin (side m N q)) ℝ)
      (F : Matrix (Fin (side m N q)) (Option (Fin N)) ℝ),
      Lᵀ * L = 1 ∧ features G = L * F := by
  apply thin_exists _ (min_le_left _ _)
  apply le_min
  · exact Matrix.rank_le_card_height _
  · have he := Matrix.rank_le_card_width (features G)
    rw [Fintype.card_option, Fintype.card_fin] at he
    exact he.trans (le_max_left _ _)

/-- The small-core route works for all positive sample counts. Both
factorizations exist, and every such factorization is valid. -/
theorem factor_estimator_exists {G : Fin N → Matrix m m ℝ} {A : Fin N → Matrix n n ℝ}
    (hN : 0 < N) (h : Budget m n q) (hg : ∀ i, (G i).PosSemidef)
    (ha : ∀ i, (A i).PosSemidef) {s K : ℝ} (hs : 0 < s) (hk : 1 < K) :
    ∃ (L : Matrix (m × m) (Fin (side m N q)) ℝ)
      (R : Matrix (n × n) (Fin (side n N q)) ℝ)
      (F : Matrix (Fin (side m N q)) (Option (Fin N)) ℝ)
      (J : Matrix (Fin (side n N q)) (Option (Fin N)) ℝ),
      Lᵀ * L = 1 ∧ Rᵀ * R = 1 ∧ features G = L * F ∧ features A = R * J ∧
      (coreFit N s K L R (F * Jᵀ) (h.room N)).matrix.PosDef ∧
      (∀ B, (rearrange B).rank ≤ q →
        ‖empirical G A - coreRaw L R (F * Jᵀ) (h.room N)‖ ≤ ‖empirical G A - B‖) := by
  obtain ⟨L, F, hl, hx⟩ := feature_qr G q
  obtain ⟨R, J, hr, hy⟩ := feature_qr A q
  exact ⟨L, R, F, J, hl, hr, hx, hy,
    qr_estimate_posDef hN hg ha hl hr hx hy (h.room N) hs hk,
    core_kronecker_optimal hl hr ((feature_product G A hN).trans (qr_core hx hy)) (h.room N)⟩

end Curvature
