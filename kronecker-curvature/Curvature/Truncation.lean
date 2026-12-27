module

public import Curvature.Spectral

/-!
Eckart–Young for the Frobenius norm, including ties and zero singular values.
Mathlib's eigenvalues₀ are ordered. Its eigenvalues are reindexed, so we
explicitly use the same reindexing on the selected columns.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Frobenius
namespace Curvature

variable {ι κ : Type} {q : ℕ} [Fintype ι]

def eigIndex (ι : Type) [Fintype ι] : Fin (Fintype.card ι) ≃ ι :=
  Fintype.equivOfCardEq (Fintype.card_fin _)

def firstIndices (hq : q < Fintype.card ι) : Fin q ↪ ι :=
  (Fin.castLEEmb hq.le).trans (eigIndex ι).toEmbedding

def headSet (hq : q < Fintype.card ι) : Finset ι :=
  Finset.univ.map (firstIndices hq)

theorem card_headSet (hq : q < Fintype.card ι) : (headSet hq).card = q := by
  simp [headSet]

theorem mem_headSet (hq : q < Fintype.card ι) (i : ι) :
    i ∈ headSet hq ↔ ((eigIndex ι).symm i).val < q := by
  rw [headSet, Finset.mem_map]
  constructor
  · rintro ⟨j, _, rfl⟩
    change ((eigIndex ι).symm ((eigIndex ι) (Fin.castLE hq.le j))).val < q
    rw [Equiv.symm_apply_apply]
    exact j.isLt
  · intro hi
    refine ⟨⟨_, hi⟩, Finset.mem_univ _, ?_⟩
    exact (eigIndex ι).apply_symm_apply i

variable [DecidableEq ι] [Fintype κ]

/-- Squared left singular values in the eigenvector indexing. -/
def energies (A : Matrix ι κ ℝ) := (gram_psd A).isHermitian.eigenvalues

def rotation (A : Matrix ι κ ℝ) := (gram_psd A).isHermitian.eigenvectorUnitary

def headProjector (A : Matrix ι κ ℝ) (hq : q < Fintype.card ι) :=
  select (rotation A) (headSet hq)

def leftCols (A : Matrix ι κ ℝ) (hq : q < Fintype.card ι) : Matrix ι (Fin q) ℝ :=
  Matrix.of fun i j => (rotation A).val i (firstIndices hq j)

def rightRows (A : Matrix ι κ ℝ) (hq : q < Fintype.card ι) : Matrix (Fin q) κ ℝ :=
  (leftCols A hq)ᵀ * A

def truncate (A : Matrix ι κ ℝ) (hq : q < Fintype.card ι) : Matrix ι κ ℝ :=
  leftCols A hq * rightRows A hq

theorem head_trace (A : Matrix ι κ ℝ) (hq : q < Fintype.card ι) :
    (headProjector A hq).trace = (q : ℝ) := by
  rw [headProjector, select_trace, card_headSet]

theorem head_leading (A : Matrix ι κ ℝ) (hq : q < Fintype.card ι) :
    ∃ b : ℝ, 0 ≤ b ∧ Leading (A * Aᵀ) (headProjector A hq) b b := by
  let h := (gram_psd A).isHermitian
  let j : Fin (Fintype.card ι) := ⟨q, hq⟩
  let z := (eigIndex ι) j
  refine ⟨h.eigenvalues z, (gram_psd A).eigenvalues_nonneg z, ?_⟩
  have he : h.eigenvalues z = h.eigenvalues₀ j := by
    change h.eigenvalues₀ ((eigIndex ι).symm ((eigIndex ι) j)) = _
    rw [Equiv.symm_apply_apply]
  rw [he]
  rw (occs := .pos [1]) [spectral_eq h]
  refine select_leading h.eigenvectorUnitary h.eigenvalues (headSet hq) _ _ le_rfl ?_ ?_
  · intro i hi
    exact h.eigenvalues₀_antitone (show (eigIndex ι).symm i ≤ j from
      ((mem_headSet hq i).mp hi).le)
  · intro i hi
    exact h.eigenvalues₀_antitone (show j ≤ (eigIndex ι).symm i from
      (le_of_not_gt (mt (mem_headSet hq i).mpr hi)))

theorem head_product (A : Matrix ι κ ℝ) (hq : q < Fintype.card ι) :
    headProjector A hq = leftCols A hq * (leftCols A hq)ᵀ := by
  ext i k
  rw [headProjector, select, spectralForm]
  conv_lhs => rw [Matrix.mul_apply]
  conv_rhs => rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,
    Matrix.transpose_apply, mask, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_ite_mem, Finset.univ_inter, headSet, Finset.sum_map,
    leftCols, Matrix.of_apply]

theorem truncate_eq (A : Matrix ι κ ℝ) (hq : q < Fintype.card ι) :
    truncate A hq = headProjector A hq * A := by
  rw [truncate, rightRows, head_product, Matrix.mul_assoc]

theorem truncate_rank (A : Matrix ι κ ℝ) (hq : q < Fintype.card ι) :
    (truncate A hq).rank ≤ q := by
  apply (Matrix.rank_mul_le_left (leftCols A hq) (rightRows A hq)).trans
  simpa using Matrix.rank_le_card_width (leftCols A hq)

/-- Exact global optimality over every matrix of rank at most q. -/
theorem truncation_optimal (A B : Matrix ι κ ℝ) (hq : q < Fintype.card ι)
    (hB : B.rank ≤ q) : ‖A - truncate A hq‖ ≤ ‖A - B‖ := by
  obtain ⟨b, hb, hp⟩ := head_leading A hq
  obtain ⟨Q, hQ, ht, hfix⟩ := range_projector B
  rw [truncate_eq]
  apply projected_optimal hp hb hQ _ hfix
  rw [head_trace]
  exact ht.trans (by exact_mod_cast hB)

theorem retained_energy (A : Matrix ι κ ℝ) (hq : q < Fintype.card ι) :
    ‖truncate A hq‖ ^ 2 = ∑ i ∈ headSet hq, energies A i := by
  have hp : Projector (headProjector A hq) := select_projector (rotation A) (headSet hq)
  rw [truncate_eq, projected_energy hp, spectral_eq (gram_psd A).isHermitian]
  change (spectralForm (rotation A) (energies A) *
    spectralForm (rotation A) (mask (headSet hq))).trace = _
  rw [spectral_mul, spectral_trace]
  simp [mask, mul_ite, Finset.sum_ite_mem]

theorem discarded_energy (A : Matrix ι κ ℝ) (hq : q < Fintype.card ι) :
    ‖A - truncate A hq‖ ^ 2 = ∑ i ∈ Finset.univ \ headSet hq, energies A i := by
  have he := retained_energy A hq
  have hp : Projector (headProjector A hq) := select_projector (rotation A) (headSet hq)
  rw [truncate_eq, projected_energy hp] at he
  rw [truncate_eq, projection_error hp, he, norm_sq_trace, spectral_eq (gram_psd A).isHermitian,
    spectral_trace]
  change (∑ i, energies A i) - _ = _
  exact (eq_sub_of_add_eq (Finset.sum_sdiff (Finset.subset_univ (headSet hq)))).symm

end Curvature
