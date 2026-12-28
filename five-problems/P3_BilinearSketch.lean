import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Problem 3: Gram tail bounds and closed-form bilinear sketches for gated sums
-/

set_option autoImplicit false
open Finset Matrix

namespace BilinearSketch

/-! ## 0. Norms -/
section Norms
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Euclidean norm of a coordinate vector. -/
noncomputable def nrm (v : ι → ℝ) : ℝ := √(∑ i, v i ^ 2)

/-- Squared Frobenius norm. -/
def frobSq (A : Matrix ι κ ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

/-- Frobenius norm. -/
noncomputable def frob (A : Matrix ι κ ℝ) : ℝ := √(frobSq A)

lemma nrm_nonneg (v : ι → ℝ) : 0 ≤ nrm v := Real.sqrt_nonneg _
lemma nrm_sq (v : ι → ℝ) : nrm v ^ 2 = ∑ i, v i ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
lemma nrm_eq (v : ι → ℝ) : nrm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ := by
  rw [EuclideanSpace.norm_eq]; simp [nrm]
lemma nrm_add_le (v w : ι → ℝ) : nrm (v + w) ≤ nrm v + nrm w := by
  simp only [nrm_eq]; exact norm_add_le (WithLp.toLp 2 v : EuclideanSpace ℝ ι) (WithLp.toLp 2 w)
lemma nrm_smul (c : ℝ) (v : ι → ℝ) : nrm (c • v) = |c| * nrm v := by
  simp only [nrm_eq]; exact norm_smul c (WithLp.toLp 2 v : EuclideanSpace ℝ ι)
lemma nrm_zero : nrm (0 : ι → ℝ) = 0 := by simp [nrm]
lemma nrm_sum_le {α : Type*} (s : Finset α) (f : α → ι → ℝ) : nrm (∑ a ∈ s, f a) ≤ ∑ a ∈ s, nrm (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nrm_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]; exact (nrm_add_le _ _).trans (by linarith)
lemma abs_dot_le (v w : ι → ℝ) : |v ⬝ᵥ w| ≤ nrm v * nrm w := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (nrm_nonneg _) (nrm_nonneg _))
  rw [mul_pow, nrm_sq, nrm_sq]; exact sum_mul_sq_le_sq_mul_sq _ _ _

lemma frobSq_nonneg (A : Matrix ι κ ℝ) : 0 ≤ frobSq A := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
lemma frobSq_rows (A : Matrix ι κ ℝ) : frobSq A = ∑ i, nrm (A i) ^ 2 := by simp only [frobSq, nrm_sq]
lemma row_le_frob (A : Matrix ι κ ℝ) (i : ι) : nrm (A i) ≤ frob A := by
  refine Real.sqrt_le_sqrt ?_
  exact single_le_sum (f := fun i => ∑ j, A i j ^ 2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
end Norms

/-- Orthogonal projection matrices. -/
structure IsProj {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Prop where
  symm : Pᵀ = P
  idem : P * P = P

/-! ## A. The Gram tail bound -/
section Tail
variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operator norm `ℓ² → ℓ²` of a matrix (Mathlib's norm of the associated continuous linear map). -/
noncomputable def opNorm (D : Matrix (Fin d) ι ℝ) : ℝ := ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin D)‖

lemma opNorm_nonneg (D : Matrix (Fin d) ι ℝ) : 0 ≤ opNorm D := norm_nonneg _

lemma nrm_mulVec_le (D : Matrix (Fin d) ι ℝ) (a : ι → ℝ) : nrm (D *ᵥ a) ≤ opNorm D * nrm a := by
  have := (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin D)).le_opNorm (WithLp.toLp 2 a)
  rw [nrm_eq, nrm_eq]; exact this

lemma opNorm_le {D : Matrix (Fin d) ι ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ a, nrm (D *ᵥ a) ≤ C * nrm a) :
    opNorm D ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
  have := h v.ofLp
  rw [nrm_eq, nrm_eq] at this; exact this

omit [DecidableEq ι] in
/-- Exact Gram identity `‖D a‖² = aᵀ (Dᵀ D) a`. -/
theorem gram_identity (D : Matrix (Fin d) ι ℝ) (a : ι → ℝ) : nrm (D *ᵥ a) ^ 2 = a ⬝ᵥ ((Dᵀ * D) *ᵥ a) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, nrm_sq]
  exact sum_congr rfl fun i _ => pow_two _

/-- `‖D a‖² ≤ ‖D‖²_op ∑ a_j²`. -/
theorem gram_bound (D : Matrix (Fin d) ι ℝ) (a : ι → ℝ) : nrm (D *ᵥ a) ^ 2 ≤ opNorm D ^ 2 * ∑ j, a j ^ 2 := by
  rw [← nrm_sq a, ← mul_pow]; exact pow_le_pow_left₀ (nrm_nonneg _) (nrm_mulVec_le D a) 2

omit [DecidableEq ι] in
/-- The triangle bound `(∑ |a_j| ‖d_j‖)²` is also valid. -/
theorem triangle_bound (D : Matrix (Fin d) ι ℝ) (a : ι → ℝ) : nrm (D *ᵥ a) ^ 2 ≤ (∑ j, |a j| * nrm (Dᵀ j)) ^ 2 := by
  refine pow_le_pow_left₀ (nrm_nonneg _) ?_ 2
  have : D *ᵥ a = ∑ j, a j • Dᵀ j := by
    ext i; simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, transpose_apply, smul_eq_mul]
    exact sum_congr rfl fun j _ => mul_comm _ _
  rw [this]
  exact (nrm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun j _ => nrm_smul _ _))

lemma nrm_col_le (D : Matrix (Fin d) ι ℝ) (j : ι) : nrm (Dᵀ j) ≤ opNorm D := by
  have h := nrm_mulVec_le D (Pi.single j 1)
  have e1 : D *ᵥ Pi.single j 1 = Dᵀ j := by ext i; simp
  have e2 : nrm (Pi.single j (1:ℝ) : ι → ℝ) = 1 := by simp [nrm, Pi.single_apply]
  rwa [e1, e2, mul_one] at h

/-- **A.2, spread coefficients.** If the dropped coefficients share one magnitude, the spectral bound is
strictly smaller iff `‖D‖_op < c √s`, and the two bounds agree iff `‖D‖_op = c √s`. -/
theorem spectral_lt_triangle_iff (D : Matrix (Fin d) ι ℝ) [Nonempty ι] {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hD : ∀ j, nrm (Dᵀ j) = c) {a : ι → ℝ} (ha : ∀ j, |a j| = α) :
    (opNorm D ^ 2 * ∑ j, a j ^ 2 < (∑ j, |a j| * nrm (Dᵀ j)) ^ 2 ↔ opNorm D < c * √(Fintype.card ι)) ∧
      (opNorm D ^ 2 * ∑ j, a j ^ 2 = (∑ j, |a j| * nrm (Dᵀ j)) ^ 2 ↔ opNorm D = c * √(Fintype.card ι)) := by
  have hs : (0:ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have e1 : ∑ j, a j ^ 2 = Fintype.card ι * α ^ 2 := by
    have : ∀ j, a j ^ 2 = α ^ 2 := fun j => by rw [← sq_abs, ha]
    simp [this]
  have e2 : (∑ j, |a j| * nrm (Dᵀ j)) ^ 2 = (c * √(Fintype.card ι)) ^ 2 * (Fintype.card ι * α ^ 2) := by
    simp only [ha, hD, sum_const, card_univ, nsmul_eq_mul]
    rw [mul_pow c, Real.sq_sqrt hs.le]; ring
  have hp : 0 < (Fintype.card ι : ℝ) * α ^ 2 := by positivity
  have hq : 0 ≤ c * √(Fintype.card ι) := by positivity
  rw [e1, e2]
  exact ⟨by rw [mul_lt_mul_iff_left₀ hp, sq_lt_sq₀ (opNorm_nonneg D) hq],
    by rw [mul_left_inj' hp.ne', sq_eq_sq₀ (opNorm_nonneg D) hq]⟩

/-- **A.2, exact condition for every coefficient vector at once**: the spectral bound never exceeds the
triangle bound iff `‖D‖_op ≤ c`, i.e. iff the columns are orthogonal in effect. -/
theorem spectral_le_triangle_forall_iff (D : Matrix (Fin d) ι ℝ) {c : ℝ} (hc : 0 < c) [Nonempty ι]
    (hD : ∀ j, nrm (Dᵀ j) = c) :
    (∀ a : ι → ℝ, opNorm D ^ 2 * ∑ j, a j ^ 2 ≤ (∑ j, |a j| * nrm (Dᵀ j)) ^ 2) ↔ opNorm D ≤ c := by
  constructor
  · intro h
    obtain ⟨j⟩ := ‹Nonempty ι›
    have := h (Pi.single j 1)
    simp only [hD, Pi.single_apply, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sum_ite_eq', mem_univ, ite_true, mul_one, apply_ite abs, abs_one, abs_zero, ite_mul, one_mul, zero_mul] at this
    exact (sq_le_sq₀ (opNorm_nonneg D) hc.le).1 this
  · intro h a
    simp only [hD, ← sum_mul]
    have h1 : ∑ j, a j ^ 2 ≤ (∑ j, |a j|) ^ 2 := by
      have := sum_sq_le_sq_sum_of_nonneg (s := univ) (f := fun j => |a j|) fun _ _ => abs_nonneg _
      simpa only [sq_abs] using this
    rw [mul_pow, mul_comm]
    exact mul_le_mul h1 (pow_le_pow_left₀ (opNorm_nonneg D) h 2) (sq_nonneg _) (sq_nonneg _)

/-- **The brief's A.2 is false as stated.** Orthonormal columns satisfy `‖D‖_op < c √s`, yet for a coefficient
vector with one nonzero entry the two bounds coincide. -/
theorem stated_tightness_false : ∃ (D : Matrix (Fin 2) (Fin 2) ℝ) (a : Fin 2 → ℝ), a ≠ 0 ∧
    (∀ j, nrm (Dᵀ j) = 1) ∧ opNorm D < 1 * √(Fintype.card (Fin 2)) ∧
    ¬ opNorm D ^ 2 * ∑ j, a j ^ 2 < (∑ j, |a j| * nrm (Dᵀ j)) ^ 2 := by
  have hD : ∀ j, nrm ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ j) = 1 := fun j => by
    rw [transpose_one, nrm, Real.sqrt_eq_one]; fin_cases j <;> simp [Matrix.one_apply]
  have h1 : opNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    refine le_antisymm (opNorm_le zero_le_one fun a => by rw [one_mulVec, one_mul]) ?_
    rw [← hD 0]; exact nrm_col_le _ 0
  refine ⟨1, ![1, 0], fun h => by simpa using congrFun h 0, hD, ?_, ?_⟩
  · rw [h1, one_mul, Fintype.card_fin]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · simp only [hD, h1, Fin.sum_univ_two]; norm_num

/-- Tight frames: `D Dᵀ = t I` gives `‖D‖²_op = t`. For `s` columns of norm `c` in `ℝᵈ`, `t = c² s / d`. -/
theorem opNorm_tight [NeZero d] {D : Matrix (Fin d) ι ℝ} {t : ℝ} (ht : 0 < t) (hD : D * Dᵀ = t • 1) :
    opNorm D ^ 2 = t := by
  have hT : ∀ y : Fin d → ℝ, nrm (Dᵀ *ᵥ y) = √t * nrm y := fun y => by
    have h : nrm (Dᵀ *ᵥ y) ^ 2 = t * nrm y ^ 2 := by
      rw [nrm_sq, nrm_sq]
      have : ∑ i, (Dᵀ *ᵥ y) i ^ 2 = y ⬝ᵥ ((D * Dᵀ) *ᵥ y) := by
        rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]; exact sum_congr rfl fun i _ => pow_two _
      rw [this, hD, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
      congr 1; exact sum_congr rfl fun i _ => (pow_two _).symm
    rw [← Real.sqrt_sq (nrm_nonneg (Dᵀ *ᵥ y)), h, Real.sqrt_mul ht.le, Real.sqrt_sq (nrm_nonneg y)]
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  have hle : opNorm D ≤ √t := opNorm_le hst.le fun a => by
    rcases (nrm_nonneg (D *ᵥ a)).eq_or_lt with h0 | h0
    · rw [← h0]; exact mul_nonneg hst.le (nrm_nonneg a)
    · have h1 : nrm (D *ᵥ a) ^ 2 ≤ nrm a * (√t * nrm (D *ᵥ a)) := by
        rw [gram_identity, ← mulVec_mulVec, ← hT]
        exact (le_abs_self _).trans (abs_dot_le _ _)
      nlinarith
  have hge : √t ≤ opNorm D := by
    have h1 := nrm_mulVec_le D (Dᵀ *ᵥ Pi.single 0 1)
    have e2 : nrm (Pi.single 0 (1:ℝ) : Fin d → ℝ) = 1 := by simp [nrm, Pi.single_apply]
    rw [mulVec_mulVec, hD, smul_mulVec, one_mulVec, nrm_smul, abs_of_pos ht, hT, e2, mul_one, mul_one] at h1
    have h2 := Real.mul_self_sqrt ht.le
    nlinarith
  rw [le_antisymm hle hge, Real.sq_sqrt ht.le]

/-- **Exact tightening factor.** For `s` columns of norm `c` forming a tight frame in `ℝᵈ` and coefficients of
one magnitude, the squared triangle bound is exactly `d` times the squared spectral bound. -/
theorem tight_frame_factor [NeZero d] [Nonempty ι] {D : Matrix (Fin d) ι ℝ} {c α : ℝ} (hc : 0 < c)
    (hD : ∀ j, nrm (Dᵀ j) = c) (hF : D * Dᵀ = (c ^ 2 * Fintype.card ι / d) • 1) {a : ι → ℝ} (ha : ∀ j, |a j| = α) :
    (∑ j, |a j| * nrm (Dᵀ j)) ^ 2 = d * (opNorm D ^ 2 * ∑ j, a j ^ 2) := by
  have hs : (0:ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hd : (0:ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have e1 : ∀ j, a j ^ 2 = α ^ 2 := fun j => by rw [← sq_abs, ha]
  rw [opNorm_tight (by positivity) hF]
  simp only [ha, hD, e1, sum_const, card_univ, nsmul_eq_mul]
  field_simp

end Tail

section Sum
variable {n d m : ℕ}

/-- Scalar coefficient `σ⟨g_j,x⟩ ⟨u_j,x⟩`. -/
def coef (σ : ℝ → ℝ) (g u : Fin m → Fin n → ℝ) (x : Fin n → ℝ) (j : Fin m) : ℝ := σ (g j ⬝ᵥ x) * (u j ⬝ᵥ x)

/-- The gated sum restricted to `S`. -/
def FS (σ : ℝ → ℝ) (g u : Fin m → Fin n → ℝ) (dd : Fin m → Fin d → ℝ) (S : Finset (Fin m)) (x : Fin n → ℝ) :
    Fin d → ℝ := ∑ j ∈ S, coef σ g u x j • dd j

/-- The matrix whose columns are the dropped directions. -/
def dropped (dd : Fin m → Fin d → ℝ) (S : Finset (Fin m)) : Matrix (Fin d) (Sᶜ : Finset (Fin m)) ℝ :=
  Matrix.of fun i j => dd j i

lemma residual_eq (σ : ℝ → ℝ) (g u : Fin m → Fin n → ℝ) (dd : Fin m → Fin d → ℝ) (S : Finset (Fin m))
    (x : Fin n → ℝ) : FS σ g u dd univ x - FS σ g u dd S x =
      dropped dd S *ᵥ fun j => coef σ g u x j := by
  have h : FS σ g u dd univ x - FS σ g u dd S x = ∑ j ∈ Sᶜ, coef σ g u x j • dd j := by
    rw [FS, FS, ← sum_add_sum_compl S]; abel
  rw [h]; ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, dropped, of_apply]
  rw [← sum_coe_sort Sᶜ fun j => coef σ g u x j * dd j i]
  exact sum_congr rfl fun j _ => mul_comm _ _

/-- **A.1** Gram identity, spectral bound and growth bound for the dropped tail. -/
theorem tail_bound {σ : ℝ → ℝ} {L : ℝ} (hσ : ∀ t, |σ t| ≤ L * |t|) (g u : Fin m → Fin n → ℝ)
    (dd : Fin m → Fin d → ℝ) (S : Finset (Fin m)) (x : Fin n → ℝ) :
    let a : (Sᶜ : Finset (Fin m)) → ℝ := fun j => coef σ g u x j
    nrm (FS σ g u dd univ x - FS σ g u dd S x) ^ 2 = a ⬝ᵥ (((dropped dd S)ᵀ * dropped dd S) *ᵥ a) ∧
      nrm (FS σ g u dd univ x - FS σ g u dd S x) ^ 2 ≤ opNorm (dropped dd S) ^ 2 * ∑ j ∈ Sᶜ, coef σ g u x j ^ 2 ∧
      opNorm (dropped dd S) ^ 2 * ∑ j ∈ Sᶜ, coef σ g u x j ^ 2 ≤
        L ^ 2 * opNorm (dropped dd S) ^ 2 * ∑ j ∈ Sᶜ, (g j ⬝ᵥ x) ^ 2 * (u j ⬝ᵥ x) ^ 2 := by
  intro a
  rw [residual_eq]
  refine ⟨gram_identity _ _, ?_, ?_⟩
  · rw [← sum_coe_sort Sᶜ fun j => coef σ g u x j ^ 2]; exact gram_bound _ _
  · rw [mul_comm (L ^ 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    have h1 : σ (g j ⬝ᵥ x) ^ 2 ≤ L ^ 2 * (g j ⬝ᵥ x) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hσ (g j ⬝ᵥ x)) 2
      rwa [mul_pow, sq_abs, sq_abs] at this
    rw [coef, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

/-- `t / (1 + e^(-t))` has growth constant 1. -/
theorem silu_growth (t : ℝ) : |t / (1 + Real.exp (-t))| ≤ 1 * |t| := by
  have h := Real.exp_pos (-t)
  rw [abs_div, abs_of_pos (by linarith : 0 < 1 + Real.exp (-t)), one_mul]
  exact div_le_self (abs_nonneg t) (by linarith)

end Sum

/-! ## B. The bilinear sketch -/
section Sketch
variable {n : ℕ}

/-- `Q = (c/2)(g uᵀ + u gᵀ)`. -/
noncomputable def Qm (c : ℝ) (g u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (c / 2) • (vecMulVec g u + vecMulVec u g)

/-- Quadratic form `xᵀ Q x`. -/
def quad (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ := x ⬝ᵥ (Q *ᵥ x)

lemma Qm_apply (c : ℝ) (g u : Fin n → ℝ) (i j : Fin n) : Qm c g u i j = c / 2 * (g i * u j + u i * g j) := by
  simp [Qm, vecMulVec_apply]

lemma Qm_symm (c : ℝ) (g u : Fin n → ℝ) : (Qm c g u)ᵀ = Qm c g u := by
  ext i j; rw [transpose_apply, Qm_apply, Qm_apply]; ring

lemma quad_eq (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : quad Q x = ∑ i, ∑ j, Q i j * (x i * x j) := by
  simp only [quad, dotProduct, mulVec, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- `xᵀ Q_j x = ⟨g,x⟩⟨u,x⟩ c`: the signed magnitude envelope. -/
theorem quad_Qm (c : ℝ) (g u x : Fin n → ℝ) : quad (Qm c g u) x = (g ⬝ᵥ x) * (u ⬝ᵥ x) * c := by
  have h1 : ∑ i, ∑ j, g i * u j * (x i * x j) = (g ⬝ᵥ x) * (u ⬝ᵥ x) := by
    simp only [dotProduct, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, ∑ j, u i * g j * (x i * x j) = (g ⬝ᵥ x) * (u ⬝ᵥ x) := by
    rw [sum_comm, ← h1]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have : quad (Qm c g u) x = c / 2 * (∑ i, ∑ j, g i * u j * (x i * x j) + ∑ i, ∑ j, u i * g j * (x i * x j)) := by
    rw [quad_eq, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun j _ => by rw [Qm_apply]; ring
  rw [this, h1, h2]; ring

/-- The compressed sketch `(Uᵀx)ᵀ (Uᵀ Q U) (Uᵀx)`. -/
def sketch {r : ℕ} (Ur : Matrix (Fin n) (Fin r) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  (Urᵀ *ᵥ x) ⬝ᵥ ((Urᵀ * Q * Ur) *ᵥ (Urᵀ *ᵥ x))

lemma sketch_eq {r : ℕ} (Ur : Matrix (Fin n) (Fin r) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    sketch Ur Q x = quad ((Ur * Urᵀ) * Q * (Ur * Urᵀ)) x := by
  rw [sketch, quad, mulVec_mulVec]
  conv_lhs => rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec]
  simp only [Matrix.mul_assoc]

/-- The code of one term needs only `2 r` numbers: `Uᵀg` (scaled by `c`) and `Uᵀu`. -/
theorem sketch_factored {r : ℕ} (Ur : Matrix (Fin n) (Fin r) ℝ) (c : ℝ) (g u x : Fin n → ℝ) :
    sketch Ur (Qm c g u) x = ((c • (Urᵀ *ᵥ g)) ⬝ᵥ (Urᵀ *ᵥ x)) * ((Urᵀ *ᵥ u) ⬝ᵥ (Urᵀ *ᵥ x)) := by
  have h : Urᵀ * Qm c g u * Ur = (c / 2) • (vecMulVec (Urᵀ *ᵥ g) (Urᵀ *ᵥ u) + vecMulVec (Urᵀ *ᵥ u) (Urᵀ *ᵥ g)) := by
    rw [Qm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, mul_vecMulVec, mul_vecMulVec,
      vecMulVec_mul, vecMulVec_mul, ← mulVec_transpose, ← mulVec_transpose]
  rw [sketch, h, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, smul_dotProduct]
  have e : ∀ p q y : Fin r → ℝ, y ⬝ᵥ (vecMulVec p q *ᵥ y) = (p ⬝ᵥ y) * (q ⬝ᵥ y) := fun p q y => by
    simp only [dotProduct, mulVec, vecMulVec_apply]
    rw [sum_mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [e, e]; simp only [smul_eq_mul]; ring

/-! ### Second moments of the sketch error -/

/-- A finite weighted ensemble that is isotropic and has the fourth moments of a standard Gaussian. -/
structure GaussMoments {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (X : Ω → Fin n → ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ w ω
  mass : ∑ ω, w ω = 1
  mean : ∀ i, ∑ ω, w ω * X ω i = 0
  cov : ∀ i j, ∑ ω, w ω * (X ω i * X ω j) = if i = j then 1 else 0
  fourth : ∀ i j k l, ∑ ω, w ω * (X ω i * X ω j * (X ω k * X ω l)) =
    (if i = j ∧ k = l then 1 else 0) + (if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0)

/-- `E[(xᵀ R x)²] = 2 ‖R‖_F² + (tr R)²` for symmetric `R`. -/
theorem second_moment {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} {X : Ω → Fin n → ℝ} (h : GaussMoments w X)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : Rᵀ = R) :
    ∑ ω, w ω * quad R (X ω) ^ 2 = 2 * frobSq R + trace R ^ 2 := by
  have hR' : ∀ i j, R j i = R i j := fun i j => by conv_lhs => rw [← hR, transpose_apply]
  have e1 : ∀ ω, w ω * quad R (X ω) ^ 2 = ∑ i, ∑ j, ∑ k, ∑ l, R i j * R k l *
      (w ω * (X ω i * X ω j * (X ω k * X ω l))) := fun ω => by
    rw [quad_eq, pow_two, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
  have e2 : ∑ ω, w ω * quad R (X ω) ^ 2 = ∑ i, ∑ j, ∑ k, ∑ l, R i j * R k l *
      ((if i = j ∧ k = l then 1 else 0) + (if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0)) := by
    simp only [e1]
    rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun l _ => ?_
    rw [← mul_sum, h.fourth]
  rw [e2]
  simp only [mul_add, sum_add_distrib]
  have a1 : ∑ i, ∑ j, ∑ k, ∑ l, R i j * R k l * (if i = j ∧ k = l then (1:ℝ) else 0) = trace R ^ 2 := by
    simp only [ite_and, mul_ite, mul_one, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]
    rw [pow_two, trace, sum_mul_sum]; rfl
  have a2 : ∑ i, ∑ j, ∑ k, ∑ l, R i j * R k l * (if i = k ∧ j = l then (1:ℝ) else 0) = frobSq R := by
    simp only [ite_and, mul_ite, mul_one, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => (pow_two _).symm
  have a3 : ∑ i, ∑ j, ∑ k, ∑ l, R i j * R k l * (if i = l ∧ j = k then (1:ℝ) else 0) = frobSq R := by
    have : ∀ i j k l : Fin n, R i j * R k l * (if i = l ∧ j = k then (1:ℝ) else 0) =
        if j = k then (if i = l then R i j * R k l else 0) else 0 := fun i j k l => by
      by_cases h1 : i = l <;> by_cases h2 : j = k <;> simp [h1, h2]
    simp only [this, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hR' i j, pow_two]
  rw [a1, a2, a3]; ring

lemma frobSq_transpose (A : Matrix (Fin n) (Fin n) ℝ) : frobSq Aᵀ = frobSq A := by
  unfold frobSq; rw [sum_comm]; rfl

lemma frobSq_trace (A : Matrix (Fin n) (Fin n) ℝ) : frobSq A = trace (A * Aᵀ) := by
  simp [frobSq, trace, Matrix.mul_apply, pow_two]

lemma IsProj.split {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsProj P) (A : Matrix (Fin n) (Fin n) ℝ) :
    frobSq A = frobSq (A * P) + frobSq (A - A * P) := by
  simp only [frobSq_trace, transpose_mul, transpose_sub, hP.symm]
  have e1 : A * P * (P * Aᵀ) = A * P * Aᵀ := by rw [← Matrix.mul_assoc, Matrix.mul_assoc A P P, hP.idem]
  have e2 : (A - A * P) * (Aᵀ - P * Aᵀ) = A * Aᵀ - A * P * Aᵀ := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, e1, ← Matrix.mul_assoc A P Aᵀ]; abel
  rw [e1, e2, trace_sub]; ring

lemma IsProj.symm_residual {P Q : Matrix (Fin n) (Fin n) ℝ} (hP : IsProj P) (hQ : Qᵀ = Q) :
    (Q - P * Q * P)ᵀ = Q - P * Q * P := by
  rw [transpose_sub, transpose_mul, transpose_mul, hP.symm, hQ, Matrix.mul_assoc]

lemma IsProj.compl {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsProj P) : IsProj (1 - P) :=
  ⟨by rw [transpose_sub, transpose_one, hP.symm],
    by rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP.idem]; simp⟩

/-- **Two-sided control of one term** by `T = tr((1-P) Q²)`: the Frobenius residual lies in `[T, 2T]`, and
`2‖R‖² + (tr R)²` lies in `[2‖R‖², 3‖R‖²]` and in `[2T, 4T]`. -/
theorem term_sandwich {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsProj P) (c : ℝ) (g u : Fin n → ℝ) :
    let Q := Qm c g u
    let R := Q - P * Q * P
    let T := trace ((1 - P) * (Q * Q))
    (T ≤ frobSq R ∧ frobSq R ≤ 2 * T) ∧ trace R ^ 2 ≤ frobSq R ∧ 2 * frobSq R + trace R ^ 2 ≤ 4 * T ∧ 0 ≤ T := by
  intro Q R T
  set K := 1 - P with hK
  have hKp : IsProj K := hP.compl
  have hQ : Qᵀ = Q := Qm_symm c g u
  have hT : T = frobSq (K * Q) := by
    rw [frobSq_trace, transpose_mul, hQ, hKp.symm, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hKp.idem, Matrix.mul_assoc]
  have hKQP : frobSq (K * Q) = frobSq (K * Q * P) + frobSq (K * Q * K) := by
    rw [hP.split (K * Q)]
    congr 2; rw [hK, Matrix.mul_sub, Matrix.mul_one]
  have hR : frobSq R = frobSq (K * Q * P) + T := by
    have e1 : R * P = K * Q * P := by
      simp only [R, hK, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hP.idem]
    have e2 : R - R * P = (K * Q)ᵀ := by
      rw [e1, transpose_mul, hQ, hKp.symm, hK]
      simp only [R, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
    rw [hP.split R, e2, frobSq_transpose, e1, hT]
  have htr : trace R = trace (K * Q * K) := by
    have h1 : trace (P * Q * P) = trace (P * Q) := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hP.idem]
    have h2 : trace (K * Q * K) = trace (K * Q) := by rw [trace_mul_comm, ← Matrix.mul_assoc, hKp.idem]
    rw [h2, trace_sub, h1, hK, Matrix.sub_mul, Matrix.one_mul, trace_sub]
  have hrank : trace (K * Q * K) ^ 2 ≤ frobSq (K * Q * K) := by
    set p := K *ᵥ g
    set q := K *ᵥ u
    have hM : K * Q * K = Qm c p q := by
      simp only [Q, Qm]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, mul_vecMulVec, mul_vecMulVec,
        vecMulVec_mul, vecMulVec_mul, ← mulVec_transpose, ← mulVec_transpose, hKp.symm]
    have h1 : trace (Qm c p q) = c * (p ⬝ᵥ q) := by
      simp only [trace, diag_apply, Qm_apply, dotProduct, mul_sum]; exact sum_congr rfl fun i _ => by ring
    have h2 : frobSq (Qm c p q) = c ^ 2 / 2 * (nrm p ^ 2 * nrm q ^ 2 + (p ⬝ᵥ q) ^ 2) := by
      have s1 : ∑ i, ∑ j, p i ^ 2 * q j ^ 2 = nrm p ^ 2 * nrm q ^ 2 := by rw [nrm_sq, nrm_sq, sum_mul_sum]
      have s2 : ∑ i, ∑ j, q i ^ 2 * p j ^ 2 = nrm p ^ 2 * nrm q ^ 2 := by
        rw [mul_comm, nrm_sq, nrm_sq, sum_mul_sum]
      have s3 : ∑ i, ∑ j, p i * q i * (p j * q j) = (p ⬝ᵥ q) ^ 2 := by rw [pow_two, dotProduct, sum_mul_sum]
      have : frobSq (Qm c p q) = ∑ i, ∑ j, (c ^ 2 / 4 * (p i ^ 2 * q j ^ 2) + c ^ 2 / 4 * (q i ^ 2 * p j ^ 2) +
          c ^ 2 / 2 * (p i * q i * (p j * q j))) :=
        sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [Qm_apply]; ring
      have pull : ∀ (k : ℝ) (f : Fin n → Fin n → ℝ), ∑ i, ∑ j, k * f i j = k * ∑ i, ∑ j, f i j := fun k f => by
        simp only [mul_sum]
      rw [this]; simp only [sum_add_distrib]; rw [pull, pull, pull, s1, s2, s3]; ring
    have h3 : (p ⬝ᵥ q) ^ 2 ≤ nrm p ^ 2 * nrm q ^ 2 := by
      rw [nrm_sq, nrm_sq]; exact sum_mul_sq_le_sq_mul_sq _ _ _
    rw [hM, h1, h2]; nlinarith [sq_nonneg c]
  have n1 := frobSq_nonneg (K * Q * P)
  have n2 := frobSq_nonneg (K * Q * K)
  rw [← hT] at hKQP
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_, by linarith⟩
  · rw [htr]; linarith
  · rw [htr]; linarith

/-! ### The optimal subspace -/

/-- `P = U Uᵀ` for orthonormal columns. -/
lemma isProj_of_orth {r : ℕ} {Ur : Matrix (Fin n) (Fin r) ℝ} (h : Urᵀ * Ur = 1) :
    IsProj (Ur * Urᵀ) ∧ trace (Ur * Urᵀ) = r := by
  refine ⟨⟨by simp [transpose_mul], ?_⟩, by rw [trace_mul_comm, h]; simp⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Urᵀ, h, Matrix.one_mul]

/-- A decreasing symmetric eigendecomposition `K = V diag(l) Vᵀ`. -/
structure SortedEigen (K V : Matrix (Fin n) (Fin n) ℝ) (l : Fin n → ℝ) : Prop where
  orth : Vᵀ * V = 1
  anti : Antitone l
  nonneg : ∀ i, 0 ≤ l i
  eq : K = V * diagonal l * Vᵀ

lemma orth_submatrix {Q : Matrix (Fin n) (Fin n) ℝ} (f : Fin n ≃ Fin n) (hQ : Qᵀ * Q = 1) :
    Qᵀ.submatrix f id * Q.submatrix id f = 1 := by
  have : Qᵀ.submatrix f id * Q.submatrix id f = (Qᵀ * Q).submatrix f f := by
    ext i j; simp [Matrix.mul_apply]
  rw [this, hQ]; simp

lemma exists_sortedEigen {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) : ∃ V l, SortedEigen K V l := by
  have h := hK.1
  set c : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm with hc
  set e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _) with he
  set Q := (h.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hQ
  have hQ1 : Qᵀ * Q = 1 := by
    have := Unitary.coe_star_mul_self h.eigenvectorUnitary
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  have hQ2 : K = Q * diagonal h.eigenvalues * Qᵀ := by
    have := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, Function.comp_def] using this
  refine ⟨Q.submatrix id (c.trans e), fun j => h.eigenvalues (e (c j)), ?_, ?_, fun i => hK.eigenvalues_nonneg _, ?_⟩
  · rw [transpose_submatrix]; exact orth_submatrix _ hQ1
  · intro i j hij
    have : ∀ s, h.eigenvalues (e s) = h.eigenvalues₀ s := fun s => by simp [IsHermitian.eigenvalues, he]
    simp only [this]
    exact h.eigenvalues₀_antitone (by simpa [hc] using hij)
  · conv_lhs => rw [hQ2]
    ext i j
    simp only [Matrix.mul_apply, submatrix_apply, transpose_apply, id, diagonal_apply]
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    exact (Equiv.sum_comp (c.trans e) fun k => Q i k * h.eigenvalues k * Q j k).symm

/-- **Ky Fan**: no rank-`r` projection captures more than the `r` largest eigenvalues. -/
lemma kyFan {K V Q : Matrix (Fin n) (Fin n) ℝ} {l : Fin n → ℝ} (h : SortedEigen K V l) (hQ : IsProj Q) {r : ℕ}
    (hr : trace Q ≤ r) (hrn : r ≤ n) : trace (Q * K) ≤ ∑ s ∈ univ.filter (fun s : Fin n => (s : ℕ) < r), l s := by
  have hV' : V * Vᵀ = 1 := mul_eq_one_comm.1 h.orth
  set R := Vᵀ * Q * V with hR
  have hRs : Rᵀ = R := by simp [hR, transpose_mul, hQ.symm, Matrix.mul_assoc]
  have hRi : R * R = R := by
    calc Vᵀ * Q * V * (Vᵀ * Q * V) = Vᵀ * Q * (V * Vᵀ) * Q * V := by simp only [Matrix.mul_assoc]
      _ = Vᵀ * (Q * Q) * V := by rw [hV']; simp only [Matrix.mul_assoc, Matrix.one_mul]
      _ = R := by rw [hQ.idem]
  have hq : ∀ i, R i i = ∑ k, R i k ^ 2 := fun i => by
    conv_lhs => rw [← hRi, Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    have : R k i = R i k := by conv_lhs => rw [← hRs, transpose_apply]
    rw [this, pow_two]
  have hq0 : ∀ i, 0 ≤ R i i := fun i => by rw [hq]; exact sum_nonneg fun _ _ => sq_nonneg _
  have hq1 : ∀ i, R i i ≤ 1 := fun i => by
    have : R i i ^ 2 ≤ R i i := by
      conv_rhs => rw [hq]
      exact single_le_sum (f := fun k => R i k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    nlinarith [hq0 i]
  have htr : ∑ i, R i i ≤ r := by
    have : trace R = trace Q := by rw [hR, trace_mul_comm, ← Matrix.mul_assoc, hV', Matrix.one_mul]
    simpa [trace] using this.le.trans hr
  have hval : trace (Q * K) = ∑ i, R i i * l i := by
    have : trace (Q * K) = trace (R * diagonal l) := by
      rw [h.eq, ← Matrix.mul_assoc, trace_mul_comm, hR]; simp only [Matrix.mul_assoc]
    rw [this]; simp [trace, mul_diagonal]
  rw [hval]
  set S := univ.filter fun s : Fin n => (s : ℕ) < r
  have hcard : (S.card : ℝ) = r := by rw [Fin.card_filter_val_lt, min_eq_right hrn]
  rcases Sᶜ.eq_empty_or_nonempty with he | hne
  · rw [← sum_add_sum_compl S, he, sum_empty, add_zero]
    exact sum_le_sum fun i _ => by nlinarith [hq1 i, h.nonneg i]
  · obtain ⟨j, hj, hjmax⟩ := exists_max_image Sᶜ l hne
    have hj' : r ≤ (j : ℕ) := by simpa [S] using hj
    have h1 : ∑ i ∈ Sᶜ, R i i * l i ≤ (∑ i ∈ Sᶜ, R i i) * l j := by
      rw [sum_mul]; exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hjmax i hi) (hq0 i)
    have h2 : (∑ i ∈ S, (1 - R i i)) * l j ≤ ∑ i ∈ S, (1 - R i i) * l i := by
      rw [sum_mul]
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h.anti ?_) (by linarith [hq1 i])
      have : (i : ℕ) < r := by simpa [S] using hi
      exact Fin.le_def.2 (by omega)
    have h3 : ∑ i ∈ S, (1 - R i i) = r - ∑ i ∈ S, R i i := by rw [sum_sub_distrib]; simp [hcard]
    have h4 : ∑ i ∈ S, (1 - R i i) * l i = ∑ i ∈ S, l i - ∑ i ∈ S, R i i * l i := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    have h5 := sum_add_sum_compl S fun i => R i i
    have h6 := mul_le_mul_of_nonneg_right (by linarith : ∑ i ∈ Sᶜ, R i i ≤ r - ∑ i ∈ S, R i i) (h.nonneg j)
    rw [h3, h4] at h2
    rw [← sum_add_sum_compl S]; linarith

/-- **Closed-form sketch basis**: the first `r` columns of one eigendecomposition. -/
def topCols (V : Matrix (Fin n) (Fin n) ℝ) {r : ℕ} (hr : r ≤ n) : Matrix (Fin n) (Fin r) ℝ :=
  V.submatrix id (Fin.castLE hr)

lemma topCols_orth {V : Matrix (Fin n) (Fin n) ℝ} (hV : Vᵀ * V = 1) {r : ℕ} (hr : r ≤ n) :
    (topCols V hr)ᵀ * topCols V hr = 1 := by
  have : (topCols V hr)ᵀ * topCols V hr = (Vᵀ * V).submatrix (Fin.castLE hr) (Fin.castLE hr) := by
    ext i j; simp [topCols, Matrix.mul_apply]
  rw [this, hV]; ext i j; simp [Matrix.one_apply, (Fin.castLE_injective hr).eq_iff]

lemma topCols_trace {K V : Matrix (Fin n) (Fin n) ℝ} {l : Fin n → ℝ} (h : SortedEigen K V l) {r : ℕ} (hr : r ≤ n) :
    trace (topCols V hr * (topCols V hr)ᵀ * K) = ∑ s ∈ univ.filter (fun s : Fin n => (s : ℕ) < r), l s := by
  have hKV : K * V = V * diagonal l := by
    conv_lhs => rw [h.eq, Matrix.mul_assoc, h.orth, Matrix.mul_one]
  have hK : K * topCols V hr = topCols V hr * diagonal fun s => l (Fin.castLE hr s) := by
    ext i s
    have := congrFun (congrFun hKV i) (Fin.castLE hr s)
    rw [mul_diagonal] at this ⊢
    simpa [topCols, Matrix.mul_apply] using this
  rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hK, ← Matrix.mul_assoc, topCols_orth h.orth,
    Matrix.one_mul, trace_diagonal]
  refine sum_bij (fun s _ => Fin.castLE hr s) (fun s _ => by simp) (fun a _ b _ hab => Fin.castLE_injective hr hab)
    (fun s hs => ⟨⟨s, by simpa using hs⟩, mem_univ _, rfl⟩) fun _ _ => rfl

variable {m : ℕ}

/-- `M = ∑ Q_j²`. -/
noncomputable def Mm (c : Fin m → ℝ) (g u : Fin m → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ j, Qm (c j) (g j) (u j) * Qm (c j) (g j) (u j)

lemma Mm_psd (c : Fin m → ℝ) (g u : Fin m → Fin n → ℝ) : (Mm c g u).PosSemidef := by
  refine posSemidef_sum _ fun j _ => ?_
  have := posSemidef_conjTranspose_mul_self (Qm (c j) (g j) (u j))
  rwa [conjTranspose_eq_transpose_of_trivial, Qm_symm] at this

/-- Ensemble squared sketch error. -/
noncomputable def sketchErr {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (X : Ω → Fin n → ℝ) {r : ℕ}
    (Ur : Matrix (Fin n) (Fin r) ℝ) (c : Fin m → ℝ) (g u : Fin m → Fin n → ℝ) : ℝ :=
  ∑ j, ∑ ω, w ω * (quad (Qm (c j) (g j) (u j)) (X ω) - sketch Ur (Qm (c j) (g j) (u j)) (X ω)) ^ 2

/-- Frobenius residual `∑ ‖Q_j - P Q_j P‖_F²`. -/
noncomputable def frobErr {r : ℕ} (Ur : Matrix (Fin n) (Fin r) ℝ) (c : Fin m → ℝ) (g u : Fin m → Fin n → ℝ) : ℝ :=
  ∑ j, frobSq (Qm (c j) (g j) (u j) - Ur * Urᵀ * Qm (c j) (g j) (u j) * (Ur * Urᵀ))

/-- Trace objective `tr((1 - P) M)`. -/
noncomputable def traceObj {r : ℕ} (Ur : Matrix (Fin n) (Fin r) ℝ) (c : Fin m → ℝ) (g u : Fin m → Fin n → ℝ) : ℝ :=
  trace ((1 - Ur * Urᵀ) * Mm c g u)

/-- **B.2 Sandwich.** With Gaussian fourth moments, `2 F ≤ err ≤ 3 F`, `T ≤ F ≤ 2 T` and `2 T ≤ err ≤ 4 T`,
where `F` is the Frobenius residual and `T` the trace objective. -/
theorem sketch_sandwich {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} {X : Ω → Fin n → ℝ} (h : GaussMoments w X) {r : ℕ}
    {Ur : Matrix (Fin n) (Fin r) ℝ} (hU : Urᵀ * Ur = 1) (c : Fin m → ℝ) (g u : Fin m → Fin n → ℝ) :
    (2 * frobErr Ur c g u ≤ sketchErr w X Ur c g u ∧ sketchErr w X Ur c g u ≤ 3 * frobErr Ur c g u) ∧
      (traceObj Ur c g u ≤ frobErr Ur c g u ∧ frobErr Ur c g u ≤ 2 * traceObj Ur c g u) ∧
      (2 * traceObj Ur c g u ≤ sketchErr w X Ur c g u ∧ sketchErr w X Ur c g u ≤ 4 * traceObj Ur c g u) := by
  have hP := (isProj_of_orth hU).1
  have hT : traceObj Ur c g u = ∑ j, trace ((1 - Ur * Urᵀ) * (Qm (c j) (g j) (u j) * Qm (c j) (g j) (u j))) := by
    rw [traceObj, Mm, Matrix.mul_sum, trace_sum]
  have hE : sketchErr w X Ur c g u = ∑ j,
      (2 * frobSq (Qm (c j) (g j) (u j) - Ur * Urᵀ * Qm (c j) (g j) (u j) * (Ur * Urᵀ)) +
        trace (Qm (c j) (g j) (u j) - Ur * Urᵀ * Qm (c j) (g j) (u j) * (Ur * Urᵀ)) ^ 2) := by
    refine sum_congr rfl fun j _ => ?_
    rw [← second_moment h (hP.symm_residual (Qm_symm _ _ _))]
    refine sum_congr rfl fun ω _ => ?_
    rw [sketch_eq]; congr 2
    rw [quad, quad, quad, sub_mulVec, dotProduct_sub]
  have hs := fun j => term_sandwich hP (c j) (g j) (u j)
  rw [hE, hT, frobErr]
  simp only [mul_sum]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> refine sum_le_sum fun j _ => ?_ <;>
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hs j <;>
    nlinarith [sq_nonneg (trace (Qm (c j) (g j) (u j) - Ur * Urᵀ * Qm (c j) (g j) (u j) * (Ur * Urᵀ)))]

/-- **B.2 Optimal subspace.** The top `r` eigenvectors of `M` minimise the trace objective exactly, over all
orthonormal `U`, and their ensemble error is within a factor 2 of the best possible. -/
theorem topCols_optimal {c : Fin m → ℝ} {g u : Fin m → Fin n → ℝ} {V : Matrix (Fin n) (Fin n) ℝ} {l : Fin n → ℝ}
    (hE : SortedEigen (Mm c g u) V l) {r : ℕ} (hr : r ≤ n) {Ur : Matrix (Fin n) (Fin r) ℝ} (hU : Urᵀ * Ur = 1) :
    traceObj (topCols V hr) c g u = ∑ s ∈ univ.filter (fun s : Fin n => r ≤ (s : ℕ)), l s ∧
      traceObj (topCols V hr) c g u ≤ traceObj Ur c g u ∧
      ∀ {Ω : Type} [Fintype Ω] {w : Ω → ℝ} {X : Ω → Fin n → ℝ}, GaussMoments w X →
        sketchErr w X (topCols V hr) c g u ≤ 2 * sketchErr w X Ur c g u := by
  have htr : trace (Mm c g u) = ∑ s, l s := by
    rw [hE.eq, trace_mul_comm, ← Matrix.mul_assoc, hE.orth, Matrix.one_mul, trace_diagonal]
  have hsplit := sum_filter_add_sum_filter_not univ (fun s : Fin n => (s : ℕ) < r) l
  simp only [not_lt] at hsplit
  have h1 : traceObj (topCols V hr) c g u = ∑ s ∈ univ.filter (fun s : Fin n => r ≤ (s : ℕ)), l s := by
    rw [traceObj, Matrix.sub_mul, Matrix.one_mul, trace_sub, topCols_trace hE hr, htr]; linarith
  have h2 : traceObj (topCols V hr) c g u ≤ traceObj Ur c g u := by
    obtain ⟨hP, ht⟩ := isProj_of_orth hU
    have := kyFan hE hP ht.le hr
    rw [h1, traceObj, Matrix.sub_mul, Matrix.one_mul, trace_sub, htr]; linarith
  refine ⟨h1, h2, fun hG => ?_⟩
  have a := (sketch_sandwich hG (topCols_orth hE.orth hr) c g u).2.2.2
  have b := (sketch_sandwich hG hU c g u).2.2.1
  linarith

/-- The decomposition used by the sketch always exists. -/
theorem exists_basis (c : Fin m → ℝ) (g u : Fin m → Fin n → ℝ) : ∃ V l, SortedEigen (Mm c g u) V l :=
  exists_sortedEigen (Mm_psd c g u)

/-! ### Selection from the sketch alone -/

/-- `S` holds `k` indices of largest `|v|`. -/
def IsTopK (v : Fin m → ℝ) (k : ℕ) (S : Finset (Fin m)) : Prop := S.card = k ∧ ∀ i ∈ S, ∀ j ∉ S, |v j| ≤ |v i|

/-- **No oracle**: a selector exists that is a function of the sketch values only. -/
theorem exists_selector {k : ℕ} (hk : k ≤ m) : ∃ sel : (Fin m → ℝ) → Finset (Fin m), ∀ v, IsTopK v k (sel v) := by
  have : ∀ v : Fin m → ℝ, ∃ S, IsTopK v k S := fun v => by
    induction k with
    | zero => exact ⟨∅, rfl, by simp⟩
    | succ k ih =>
      obtain ⟨S, hS, hmax⟩ := ih (by omega)
      have hne : Sᶜ.Nonempty := by rw [← card_pos, card_compl, hS, Fintype.card_fin]; omega
      obtain ⟨i, hi, him⟩ := exists_max_image Sᶜ (fun j => |v j|) hne
      have hi' : i ∉ S := mem_compl.1 hi
      refine ⟨insert i S, by rw [card_insert_of_notMem hi', hS], fun a ha j hj => ?_⟩
      have hj' : j ∉ S := fun h => hj (mem_insert_of_mem h)
      rcases mem_insert.1 ha with rfl | ha
      · exact him j (mem_compl.2 hj')
      · exact hmax a ha j hj'
  exact ⟨fun v => (this v).choose, fun v => (this v).choose_spec⟩

end Sketch

/-- **B.3 Exact read-reduction condition.** Reading the basis (`r n`), one code of size `s` per term, and the
full rows of `k` kept terms costs less than dense evaluation iff `r n + m s < (m - k)(2n + d)`. The factored
code has `s = 2r`; the brief's count `r(n + m)` is the case `s = r`. -/
theorem reads_iff {n d m r k s : ℕ} (hk : k ≤ m) :
    r * n + m * s + k * (2 * n + d) < m * (2 * n + d) ↔ r * n + m * s < (m - k) * (2 * n + d) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left, Nat.add_mul k t (2 * n + d)]; omega

/-! ### Isotropy alone is not enough, and the Gaussian-moment hypothesis is satisfiable -/

noncomputable def Xi : Fin 4 → Fin 3 → ℝ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

/-- **The brief's B.2 is false for a general isotropic input.** Here the input is isotropic and the ensemble
sketch error is 0, while the Frobenius residual is 2, so no positive lower constant exists. -/
theorem isotropy_insufficient :
    (∀ i, ∑ ω, (1/4 : ℝ) * Xi ω i = 0) ∧ (∀ i j, ∑ ω, (1/4 : ℝ) * (Xi ω i * Xi ω j) = if i = j then 1 else 0) ∧
    ∃ (Ur : Matrix (Fin 3) (Fin 1) ℝ) (c : Fin 1 → ℝ) (g u : Fin 1 → Fin 3 → ℝ), Urᵀ * Ur = 1 ∧
      sketchErr (fun _ => 1/4) Xi Ur c g u = 0 ∧ frobErr Ur c g u = 2 := by
  refine ⟨fun i => ?_, fun i j => ?_, !![0; 0; 1], fun _ => 1, fun _ => ![1, 1, 0], fun _ => ![1, -1, 0], ?_, ?_, ?_⟩
  · fin_cases i <;> norm_num [Xi, Fin.sum_univ_four]
  · fin_cases i <;> fin_cases j <;> norm_num [Xi, Fin.sum_univ_four]
  · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp only [sketchErr, Fin.sum_univ_one, quad_Qm, sketch_factored, Fin.sum_univ_four]
    norm_num [Xi, dotProduct, mulVec, Fin.sum_univ_three]
  · simp only [frobErr, Fin.sum_univ_one, frobSq, Fin.sum_univ_three, Matrix.sub_apply, Matrix.mul_apply, Qm_apply,
      transpose_apply]
    norm_num

section Product
/-- Three-point law with the moments `1, 0, 1, 0, 3` of a standard Gaussian. -/
noncomputable def w3 : Fin 3 → ℝ := ![1/6, 2/3, 1/6]
noncomputable def pt : Fin 3 → ℝ := ![-√3, 0, √3]

lemma sqrt3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma mom : (∑ t, w3 t * pt t ^ 0 = 1) ∧ (∑ t, w3 t * pt t ^ 1 = 0) ∧ (∑ t, w3 t * pt t ^ 2 = 1) ∧
    (∑ t, w3 t * pt t ^ 3 = 0) ∧ ∑ t, w3 t * pt t ^ 4 = 3 := by
  have h3 : √3 ^ 3 = 3 * √3 := by rw [pow_succ, sqrt3]
  have h4 : √3 ^ 4 = 9 := by rw [show √3 ^ 4 = (√3 ^ 2) ^ 2 by ring, sqrt3]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [w3, pt, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · norm_num
  · ring
  · rw [neg_sq, sqrt3]; norm_num
  · rw [Odd.neg_pow (by decide), h3]; ring
  · rw [Even.neg_pow (by decide), h4]; norm_num

/-- Product weights on `Fin n → Fin 3`. -/
noncomputable def wp {n : ℕ} (ω : Fin n → Fin 3) : ℝ := ∏ a, w3 (ω a)

lemma prod_mom {n : ℕ} (e : Fin n → ℕ) :
    ∑ ω : Fin n → Fin 3, wp ω * ∏ a, pt (ω a) ^ e a = ∏ a, ∑ t, w3 t * pt t ^ e a := by
  rw [Fintype.prod_sum]; exact sum_congr rfl fun ω _ => by rw [wp, ← prod_mul_distrib]

lemma pick {n : ℕ} (ω : Fin n → Fin 3) (i : Fin n) : pt (ω i) = ∏ a, pt (ω a) ^ (if a = i then 1 else 0) := by
  simp [pow_ite, prod_ite_eq']

/-- **Non-vacuity**: for every dimension there is an explicit finite ensemble with the required moments. -/
theorem gauss_exists (n : ℕ) : GaussMoments (wp (n := n)) (fun ω i => pt (ω i)) := by
  obtain ⟨m0, m1, m2, m3, m4⟩ := mom
  refine ⟨fun ω => prod_nonneg fun a _ => ?_, ?_, fun i => ?_, fun i j => ?_, fun i j k l => ?_⟩
  · generalize ω a = t; fin_cases t <;> norm_num [w3]
  · have := prod_mom (n := n) fun _ => 0
    rw [prod_congr rfl fun a _ => m0, prod_const_one] at this
    simpa using this
  · have := prod_mom fun a => if a = i then 1 else 0
    simp only [← pick] at this
    rw [this]; exact prod_eq_zero (mem_univ i) (by simp only [ite_true]; exact m1)
  · have := prod_mom fun a => (if a = i then 1 else 0) + (if a = j then 1 else 0)
    simp only [pow_add, prod_mul_distrib, ← pick] at this
    rw [this]
    split_ifs with hij
    · subst hij
      refine prod_eq_one fun a _ => ?_
      by_cases h : a = i <;> simp only [h, ite_true, ite_false, ← pow_add]
      · exact m2
      · exact m0
    · refine prod_eq_zero (mem_univ i) ?_
      simp only [ite_true, hij, ite_false, ← pow_add]; exact m1
  · have key := prod_mom fun a => ((if a = i then 1 else 0) + (if a = j then 1 else 0)) +
      ((if a = k then 1 else 0) + (if a = l then 1 else 0))
    have e1 : ∀ ω : Fin n → Fin 3, ∏ a, pt (ω a) ^ (((if a = i then 1 else 0) + (if a = j then 1 else 0)) +
        ((if a = k then 1 else 0) + (if a = l then 1 else 0))) = pt (ω i) * pt (ω j) * (pt (ω k) * pt (ω l)) :=
      fun ω => by simp only [pow_add, prod_mul_distrib, ← pick]
    simp only [e1] at key
    rw [key]
    by_cases hij : i = j
    · subst hij
      by_cases hkl : k = l
      · subst hkl
        by_cases hik : i = k
        · subst hik
          rw [prod_eq_single i (fun a _ h => by simp only [h, ite_false]; exact m0) (by simp)]
          simp only [ite_true, and_self]; rw [m4]; norm_num
        · have h1 : ¬ (i = k ∧ i = k) := fun h => hik h.1
          simp only [and_self, ite_true, hik, ite_false, add_zero]
          refine prod_eq_one fun a _ => ?_
          by_cases h : a = i
          · subst h; simp only [ite_true, hik, ite_false]; exact m2
          · by_cases h' : a = k
            · subst h'; simp only [ite_true, h, ite_false]; exact m2
            · simp only [h, h', ite_false]; exact m0
      · have r1 : ¬ (i = k ∧ i = l) := fun h => hkl (h.1.symm.trans h.2)
        have r2 : ¬ (i = l ∧ i = k) := fun h => hkl (h.2.symm.trans h.1)
        simp only [hkl, and_false, r1, r2, ite_false, add_zero]
        by_cases hik : k = i
        · subst hik
          refine prod_eq_zero (mem_univ l) ?_
          simp only [Ne.symm hkl, ite_true, ite_false]; exact m1
        · refine prod_eq_zero (mem_univ k) ?_
          simp only [hkl, hik, ite_true, ite_false]; exact m1
    · by_cases hik : i = k
      · subst hik
        by_cases hjl : j = l
        · subst hjl
          simp only [hij, false_and, and_self, ite_true, ite_false, zero_add, add_zero]
          refine prod_eq_one fun a _ => ?_
          by_cases h : a = i
          · subst h; simp only [ite_true, hij, ite_false]; exact m2
          · by_cases h' : a = j
            · subst h'; simp only [ite_true, h, ite_false]; exact m2
            · simp only [h, h', ite_false]; exact m0
        · have r : ¬ (i = l ∧ j = i) := fun h => hij h.2.symm
          simp only [hij, false_and, hjl, and_false, r, ite_false, add_zero]
          refine prod_eq_zero (mem_univ j) ?_
          simp only [Ne.symm hij, hjl, ite_true, ite_false]; exact m1
      · by_cases hil : i = l
        · subst hil
          by_cases hjk : j = k
          · subst hjk
            simp only [hij, false_and, ite_false, and_self, ite_true, zero_add]
            refine prod_eq_one fun a _ => ?_
            by_cases h : a = i
            · subst h; simp only [ite_true, hij, ite_false]; exact m2
            · by_cases h' : a = j
              · subst h'; simp only [ite_true, h, ite_false]; exact m2
              · simp only [h, h', ite_false]; exact m0
          · simp only [hij, hik, false_and, hjk, and_false, ite_false, add_zero]
            refine prod_eq_zero (mem_univ j) ?_
            simp only [Ne.symm hij, hjk, ite_true, ite_false]; exact m1
        · simp only [hij, hik, hil, false_and, ite_false, add_zero]
          refine prod_eq_zero (mem_univ i) ?_
          simp only [hij, hik, hil, ite_true, ite_false]; exact m1

end Product

/-! ## C. Witnesses -/

noncomputable def Df : Matrix (Fin 2) (Fin 4) ℝ := !![1, 0, 1, 0; 0, 1, 0, 1]

/-- **Witness 1.** Four unit columns forming a tight frame in the plane, unit coefficients: the spectral bound
is 8, exactly the true value, and the triangle bound is 16, larger by the exact factor 2. -/
theorem witness_gram : (∀ j, nrm (Dfᵀ j) = 1) ∧ opNorm Df ^ 2 = 2 ∧
    nrm (Df *ᵥ fun _ => 1) ^ 2 = 8 ∧ opNorm Df ^ 2 * ∑ _j : Fin 4, (1:ℝ) ^ 2 = 8 ∧
    (∑ j : Fin 4, |(1:ℝ)| * nrm (Dfᵀ j)) ^ 2 = 16 := by
  have h1 : ∀ j, nrm (Dfᵀ j) = 1 := fun j => by
    rw [nrm, Real.sqrt_eq_one]; fin_cases j <;> norm_num [Df, Fin.sum_univ_two]
  have h2 : opNorm Df ^ 2 = 2 := opNorm_tight (by norm_num) (by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Df, Matrix.mul_apply, Fin.sum_univ_four])
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · rw [nrm_sq]; norm_num [Df, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
  · rw [h2]; norm_num
  · simp only [h1]; norm_num

def g2 : Fin 2 → Fin 2 → ℝ := ![![3, 0], ![0, 1]]
def u2 : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
noncomputable def d2 : Fin 2 → Fin 2 → ℝ := ![![1/10, 0], ![0, 10]]
noncomputable def c2 (j : Fin 2) : ℝ := nrm (d2 j)
def e1 : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
def e2 : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

lemma c2_val : c2 0 = 1/10 ∧ c2 1 = 10 := by
  constructor <;> rw [c2, nrm, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)] <;>
    norm_num [d2, Fin.sum_univ_two]

/-- **Witness 2.** The leading right singular vector of `G` is `e₁`, orthogonal to the dominant term's `u`;
its sketch ranks the wrong term first. The leading eigenvector of `M` is `e₂`; its sketch ranks the right
term first with a residual of `9/100` instead of `100`. -/
theorem witness_joint :
    (∀ v : Fin 2 → ℝ, v ⬝ᵥ v = 1 → (∑ j, (g2 j ⬝ᵥ v) ^ 2) ≤ ∑ j, (g2 j ⬝ᵥ ![1, 0]) ^ 2) ∧
    u2 1 ⬝ᵥ ![1, 0] = 0 ∧
    (∀ v : Fin 2 → ℝ, v ⬝ᵥ v = 1 → quad (Mm c2 g2 u2) v ≤ quad (Mm c2 g2 u2) ![0, 1]) ∧
    (let x : Fin 2 → ℝ := ![1, 1]
     let q := fun j => quad (Qm (c2 j) (g2 j) (u2 j)) x
     |q 0| < |q 1| ∧
     |sketch e1 (Qm (c2 1) (g2 1) (u2 1)) x| < |sketch e1 (Qm (c2 0) (g2 0) (u2 0)) x| ∧
     |sketch e2 (Qm (c2 0) (g2 0) (u2 0)) x| < |sketch e2 (Qm (c2 1) (g2 1) (u2 1)) x|) ∧
    frobErr e2 c2 g2 u2 = 9/100 ∧ frobErr e1 c2 g2 u2 = 100 := by
  obtain ⟨h0, h1⟩ := c2_val
  have hM : ∀ v : Fin 2 → ℝ, quad (Mm c2 g2 u2) v = 9/100 * v 0 ^ 2 + 100 * v 1 ^ 2 := fun v => by
    rw [quad_eq]
    simp only [Mm, Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply, Qm_apply, h0, h1, g2, u2]
    norm_num; ring
  refine ⟨fun v hv => ?_, by norm_num [u2, dotProduct, Fin.sum_univ_two], fun v hv => ?_, ?_, ?_, ?_⟩
  · simp only [dotProduct, Fin.sum_univ_two, g2] at hv ⊢; norm_num; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  · rw [hM, hM]; simp only [dotProduct, Fin.sum_univ_two] at hv; norm_num
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  · simp only [quad_Qm, sketch_factored, h0, h1]
    refine ⟨?_, ?_, ?_⟩ <;>
      norm_num [g2, u2, e1, e2, dotProduct, mulVec, Fin.sum_univ_two, abs_of_pos]
  · simp only [frobErr, frobSq, Fin.sum_univ_two, Matrix.sub_apply, Matrix.mul_apply, Qm_apply, transpose_apply,
      h0, h1, g2, u2, e2, Fin.sum_univ_one]; norm_num
  · simp only [frobErr, frobSq, Fin.sum_univ_two, Matrix.sub_apply, Matrix.mul_apply, Qm_apply, transpose_apply,
      h0, h1, g2, u2, e1, Fin.sum_univ_one]; norm_num

noncomputable def g3 : Fin 4 → Fin 2 → ℝ := ![![0, 1], ![1/10, 0], ![1/10, 0], ![1/10, 0]]
noncomputable def d3 : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![1, 0], ![0, 1], ![1, 0]]

/-- **Witness 3.** `(n, d, m, r, k) = (2, 2, 4, 1, 1)` with codes of size `2r`: 16 reads instead of 24, and for
every input in the unit ball every top-1 choice made from the sketch alone has error at most `3/100`. -/
theorem witness_reads :
    (1 * 2 + 4 * (2 * 1) + 1 * (2 * 2 + 2) = 16 ∧ 4 * (2 * 2 + 2) = 24) ∧
    (∀ v : Fin 2 → ℝ, v ⬝ᵥ v = 1 → quad (Mm (fun j => nrm (d3 j)) g3 g3) v ≤
      quad (Mm (fun j => nrm (d3 j)) g3 g3) ![0, 1]) ∧
    ∀ x : Fin 2 → ℝ, nrm x ≤ 1 → ∀ S, IsTopK (fun j => sketch e2 (Qm (nrm (d3 j)) (g3 j) (g3 j)) x) 1 S →
      nrm (FS (fun t => max 0 t) g3 g3 d3 univ x - FS (fun t => max 0 t) g3 g3 d3 S x) ≤ 3/100 := by
  have hd : ∀ j, nrm (d3 j) = 1 := fun j => by
    rw [nrm, Real.sqrt_eq_one]; fin_cases j <;> norm_num [d3, Fin.sum_univ_two]
  refine ⟨by norm_num, fun v hv => ?_, fun x hx S hS => ?_⟩
  · have hM : ∀ v : Fin 2 → ℝ, quad (Mm (fun j => nrm (d3 j)) g3 g3) v = 3/10000 * v 0 ^ 2 + v 1 ^ 2 := fun v => by
      rw [quad_eq]
      simp only [Mm, Fin.sum_univ_two, Fin.sum_univ_four, Matrix.add_apply, Matrix.mul_apply, Qm_apply, hd, g3]
      norm_num; ring
    rw [hM, hM]; simp only [dotProduct, Fin.sum_univ_two] at hv; norm_num
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  · have hx2 : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (nrm_nonneg x) hx 2
      rwa [nrm_sq, Fin.sum_univ_two, one_pow] at this
    have hq0 : sketch e2 (Qm (nrm (d3 0)) (g3 0) (g3 0)) x = x 1 ^ 2 := by
      rw [sketch_factored, hd]; simp [g3, e2, dotProduct, mulVec, Fin.sum_univ_two, pow_two]
    have hq : ∀ j : Fin 4, j ≠ 0 → sketch e2 (Qm (nrm (d3 j)) (g3 j) (g3 j)) x = 0 := fun j hj => by
      rw [sketch_factored, hd]
      fin_cases j
      · exact absurd rfl hj
      all_goals simp [g3, e2, dotProduct, mulVec, Fin.sum_univ_two]
    have hterm : ∀ j ∈ Sᶜ, nrm (coef (fun t => max 0 t) g3 g3 x j • d3 j) ≤ if j = 0 then 0 else 1/100 := by
      intro j hj
      rw [nrm_smul, hd, mul_one]
      by_cases h0 : j = 0
      · subst h0
        obtain ⟨i, hi⟩ := card_eq_one.1 hS.1
        have hi0 : i ≠ 0 := fun h => mem_compl.1 hj (by rw [hi, h]; exact mem_singleton_self _)
        have h1 := hS.2 i (by rw [hi]; exact mem_singleton_self _) 0 (mem_compl.1 hj)
        simp only at h1
        rw [hq0, hq i hi0, abs_zero, abs_of_nonneg (sq_nonneg _)] at h1
        have h2 : x 1 = 0 := by nlinarith [sq_nonneg (x 1)]
        simp [coef, g3, dotProduct, Fin.sum_univ_two, h2]
      · have hc : coef (fun t => max 0 t) g3 g3 x j = max 0 (x 0 / 10) * (x 0 / 10) := by
          fin_cases j
          · exact absurd rfl h0
          all_goals simp [coef, g3, dotProduct, Fin.sum_univ_two]; ring_nf
        rw [hc]; simp only [h0, ite_false]
        rcases le_total 0 (x 0) with h | h
        · rw [max_eq_right (by linarith), abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg (x 1)]
        · rw [max_eq_left (by linarith)]; norm_num
    have hres : FS (fun t => max 0 t) g3 g3 d3 univ x - FS (fun t => max 0 t) g3 g3 d3 S x =
        ∑ j ∈ Sᶜ, coef (fun t => max 0 t) g3 g3 x j • d3 j := by
      rw [FS, FS, ← sum_add_sum_compl S]; abel
    rw [hres]
    refine (nrm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
    calc ∑ j ∈ Sᶜ, (if j = 0 then (0:ℝ) else 1/100) ≤ ∑ j : Fin 4, (if j = 0 then (0:ℝ) else 1/100) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => by split_ifs <;> norm_num
      _ = 3/100 := by simp only [Fin.sum_univ_four]; norm_num [Fin.ext_iff]

/-- Everything in Problem 3. -/
theorem problem3_main :
    -- A.1
    (∀ (n d m : ℕ) (σ : ℝ → ℝ) (L : ℝ), (∀ t, |σ t| ≤ L * |t|) → ∀ (g u : Fin m → Fin n → ℝ)
      (dd : Fin m → Fin d → ℝ) (S : Finset (Fin m)) (x : Fin n → ℝ),
      nrm (FS σ g u dd univ x - FS σ g u dd S x) ^ 2 = (fun j : (Sᶜ : Finset (Fin m)) => coef σ g u x j) ⬝ᵥ
        (((dropped dd S)ᵀ * dropped dd S) *ᵥ fun j => coef σ g u x j) ∧
      nrm (FS σ g u dd univ x - FS σ g u dd S x) ^ 2 ≤ opNorm (dropped dd S) ^ 2 * ∑ j ∈ Sᶜ, coef σ g u x j ^ 2 ∧
      opNorm (dropped dd S) ^ 2 * ∑ j ∈ Sᶜ, coef σ g u x j ^ 2 ≤
        L ^ 2 * opNorm (dropped dd S) ^ 2 * ∑ j ∈ Sᶜ, (g j ⬝ᵥ x) ^ 2 * (u j ⬝ᵥ x) ^ 2) ∧
    -- A.2, corrected
    (∀ (d s : ℕ) [NeZero s] (D : Matrix (Fin d) (Fin s) ℝ) (c α : ℝ), 0 < c → 0 < α → (∀ j, nrm (Dᵀ j) = c) →
      (∀ a : Fin s → ℝ, (∀ j, |a j| = α) →
        (opNorm D ^ 2 * ∑ j, a j ^ 2 < (∑ j, |a j| * nrm (Dᵀ j)) ^ 2 ↔ opNorm D < c * √(Fintype.card (Fin s))) ∧
        (opNorm D ^ 2 * ∑ j, a j ^ 2 = (∑ j, |a j| * nrm (Dᵀ j)) ^ 2 ↔ opNorm D = c * √(Fintype.card (Fin s)))) ∧
      ((∀ a : Fin s → ℝ, opNorm D ^ 2 * ∑ j, a j ^ 2 ≤ (∑ j, |a j| * nrm (Dᵀ j)) ^ 2) ↔ opNorm D ≤ c)) ∧
    -- B.2
    (∀ (n m r : ℕ) (hr : r ≤ n) (c : Fin m → ℝ) (g u : Fin m → Fin n → ℝ), ∃ V l, SortedEigen (Mm c g u) V l ∧
      ∀ Ur : Matrix (Fin n) (Fin r) ℝ, Urᵀ * Ur = 1 →
        traceObj (topCols V hr) c g u ≤ traceObj Ur c g u ∧
        ∀ (Ω : Type) [Fintype Ω] (w : Ω → ℝ) (X : Ω → Fin n → ℝ), GaussMoments w X →
          (2 * frobErr Ur c g u ≤ sketchErr w X Ur c g u ∧ sketchErr w X Ur c g u ≤ 3 * frobErr Ur c g u) ∧
          (traceObj Ur c g u ≤ frobErr Ur c g u ∧ frobErr Ur c g u ≤ 2 * traceObj Ur c g u) ∧
          sketchErr w X (topCols V hr) c g u ≤ 2 * sketchErr w X Ur c g u) ∧
    (∀ n : ℕ, GaussMoments (wp (n := n)) (fun ω i => pt (ω i))) ∧
    -- B.3
    (∀ n d m r k s : ℕ, k ≤ m →
      (r * n + m * s + k * (2 * n + d) < m * (2 * n + d) ↔ r * n + m * s < (m - k) * (2 * n + d))) ∧
    -- C
    (opNorm Df ^ 2 * ∑ _j : Fin 4, (1:ℝ) ^ 2 = 8 ∧ (∑ j : Fin 4, |(1:ℝ)| * nrm (Dfᵀ j)) ^ 2 = 16) ∧
    type_of% witness_joint ∧ type_of% witness_reads ∧
    -- the two false claims, refuted; and selection from the sketch alone
    type_of% stated_tightness_false ∧ type_of% isotropy_insufficient ∧
    (∀ m k : ℕ, k ≤ m → ∃ sel : (Fin m → ℝ) → Finset (Fin m), ∀ v, IsTopK v k (sel v)) := by
  refine ⟨fun n d m σ L hσ g u dd S x => tail_bound hσ g u dd S x,
    fun d s _ D c α hc hα hD => ⟨fun a ha => spectral_lt_triangle_iff D hc hα hD ha,
      spectral_le_triangle_forall_iff D hc hD⟩,
    fun n m r hr c g u => ?_, gauss_exists, fun n d m r k s hk => reads_iff hk,
    ⟨witness_gram.2.2.2.1, witness_gram.2.2.2.2⟩,
    witness_joint, witness_reads, stated_tightness_false, isotropy_insufficient, fun _ _ hk => exists_selector hk⟩
  obtain ⟨V, l, h⟩ := exists_basis c g u
  refine ⟨V, l, h, fun Ur hU => ⟨(topCols_optimal h hr hU).2.1, fun Ω _ w X hG => ?_⟩⟩
  have hs := sketch_sandwich hG hU c g u
  exact ⟨hs.1, hs.2.1, (topCols_optimal h hr hU).2.2 hG⟩

end BilinearSketch

#print axioms BilinearSketch.problem3_main
#print axioms BilinearSketch.tight_frame_factor
#print axioms BilinearSketch.stated_tightness_false
#print axioms BilinearSketch.isotropy_insufficient
#print axioms BilinearSketch.witness_joint
#print axioms BilinearSketch.witness_reads
#print axioms BilinearSketch.exists_selector
