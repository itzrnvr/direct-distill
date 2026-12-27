module

public import Curvature.Estimator

/-!
Where a nonzero signal really suffices. For the same target, adding one
Kronecker term to a product can strictly decrease the error. Generalization
to a different target and regularization require a margin.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Frobenius
namespace Curvature

variable {m n : Type} [DecidableEq m] [DecidableEq n]

def pointMatrix (i : m) (j : n) (c : ℝ) : Matrix m n ℝ :=
  Matrix.of fun a b => if a = i then (if b = j then c else 0) else 0

theorem point_product (i j : m) (k l : n) (c : ℝ) :
    Matrix.kronecker (pointMatrix i j c) (pointMatrix k l 1) =
      pointMatrix (i,k) (j,l) c := by
  ext ⟨a,b⟩ ⟨d,e⟩
  by_cases h₁ : a = i <;> by_cases h₂ : d = j <;>
    by_cases h₃ : b = k <;> by_cases h₄ : e = l <;>
    simp [pointMatrix, h₁, h₂, h₃, h₄]

variable [Fintype m] [Fintype n] {q N : ℕ}

theorem frobInner_point (H : Matrix m n ℝ) (i : m) (j : n) (c : ℝ) :
    frobInner H (pointMatrix i j c) = H i j * c := by
  simp [frobInner_eq_sum, pointMatrix, mul_ite]

theorem point_norm_sq (i : m) (j : n) (c : ℝ) : ‖pointMatrix i j c‖ ^ 2 = c ^ 2 := by
  rw [← frobInner_self, frobInner_point]
  simp [pointMatrix, sq]

/-- If one product misses any entry, one more product can repair that
entry without disturbing any other entry. This is only a comparison
competitor. The actual estimator still uses the spectral truncation. -/
theorem raw_strict (H : Matrix (m × n) (m × n) ℝ) (U : Matrix m m ℝ) (V : Matrix n n ℝ)
    (h : Budget m n q) (hq : 2 ≤ q) (hne : H ≠ Matrix.kronecker U V) :
    ‖H - raw H h‖ < ‖H - Matrix.kronecker U V‖ := by
  let S := Matrix.kronecker U V
  have hn : ∃ i j, (H - S) i j ≠ 0 := by
    by_contra! hz
    apply hne
    change H = S
    apply sub_eq_zero.mp
    ext i j
    exact hz i j
  obtain ⟨⟨i,k⟩, ⟨j,l⟩, hδ⟩ := hn
  let δ := (H - S) (i,k) (j,l)
  have hopt := optimal_over_terms H h hq ![U, pointMatrix i j δ] ![V, pointMatrix k l 1]
  have he : terms ![U, pointMatrix i j δ] ![V, pointMatrix k l 1] =
      S + pointMatrix (i,k) (j,l) δ := by
    simp only [terms, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, point_product]
    rfl
  rw [he] at hopt
  apply lt_of_le_of_lt hopt
  change ‖H - (S + pointMatrix (i,k) (j,l) δ)‖ < ‖H - S‖
  rw [strict_iff, add_sub_cancel_left, point_norm_sq, frobInner_point]
  change δ ^ 2 < 2 * (δ * δ)
  nlinarith [sq_pos_of_ne_zero (show δ ≠ 0 from hδ)]

theorem raw_strict_centered (G : Fin N → Matrix m m ℝ) (A : Fin N → Matrix n n ℝ)
    (hN : 0 < N) (h : Budget m n q) (hq : 2 ≤ q)
    (hc : rearrange (centered G A) ≠ 0) :
    ‖empirical G A - raw (empirical G A) h‖ < ‖empirical G A - separate G A‖ := by
  apply raw_strict _ (average G) (average A) h hq
  intro he
  apply hc
  rw [centered_eq hN, show empirical G A = separate G A from he, sub_self, map_zero]

/-- A direct error budget. Two sampling errors and the actual regularization
change must fit inside the improvement obtained on the observed target. -/
theorem strict_with_margin {ι κ : Type} [Fintype ι] [Fintype κ] (T H B E S : Matrix ι κ ℝ)
    {ε : ℝ} (hsample : ‖T - H‖ ≤ ε)
    (hgain : ‖H - B‖ + ‖E - B‖ + 2 * ε < ‖H - S‖) :
    ‖T - E‖ < ‖T - S‖ := by
  have he : ‖T - E‖ ≤ ‖T - H‖ + ‖H - E‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (T - H) (H - E)
  have hb : ‖H - E‖ ≤ ‖H - B‖ + ‖E - B‖ := by
    rw [norm_sub_rev E B]
    simpa only [sub_add_sub_cancel] using norm_add_le (H - B) (B - E)
  have ht : ‖H - S‖ ≤ ‖T - H‖ + ‖T - S‖ := by
    rw [norm_sub_rev T H]
    simpa only [sub_add_sub_cancel] using norm_add_le (H - T) (T - S)
  linarith only [hsample, hgain, he, hb, ht]

end Curvature
