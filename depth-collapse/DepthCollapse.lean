import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-!
# Closed-form 2-to-1 collapse of composed ridge maps

`σ t = t / (1 + t²)`, `F = F₂ ∘ F₁`, `F₁ x = B₁ σ(A₁ x)`, `F₂ y = B₂ σ(A₂ y)`.
The probability measure `μ` on the ball of radius `R` enters only through its expectation
functional, described by the structure `Mean`; weighted finite ensembles and integrals against
probability measures are instances.
-/

open Matrix

namespace DepthCollapse

variable {n p k r : ℕ} {R : ℝ}

/-! ## 1. The nonlinearity and the maps -/

/-- Rational saturation. -/
noncomputable def σ (t : ℝ) : ℝ := t / (1 + t ^ 2)

/-- Coordinatewise `σ`. -/
noncomputable def sg (v : Fin k → ℝ) : Fin k → ℝ := fun i => σ (v i)

/-- Coordinatewise cube. -/
def cube (v : Fin k → ℝ) : Fin k → ℝ := fun i => v i ^ 3

/-- A single stage `x ↦ B σ(A x)` of inner width `k`. -/
noncomputable def stage (A : Matrix (Fin k) (Fin n) ℝ) (B : Matrix (Fin r) (Fin k) ℝ)
    (x : Fin n → ℝ) : Fin r → ℝ := B *ᵥ sg (A *ᵥ x)

/-- The two-stage composition `F₂ ∘ F₁`. -/
noncomputable def comp2 (A₁ : Matrix (Fin p) (Fin n) ℝ) (B₁ : Matrix (Fin n) (Fin p) ℝ)
    (A₂ : Matrix (Fin p) (Fin n) ℝ) (B₂ : Matrix (Fin n) (Fin p) ℝ) : (Fin n → ℝ) → Fin n → ℝ :=
  stage A₂ B₂ ∘ stage A₁ B₁

lemma abs_σ_sub (s t : ℝ) : |σ s - σ t| ≤ |s - t| := by
  have hs : (0:ℝ) < 1 + s ^ 2 := by positivity
  have ht : (0:ℝ) < 1 + t ^ 2 := by positivity
  have h : σ s - σ t = (s - t) * ((1 - s * t) / ((1 + s ^ 2) * (1 + t ^ 2))) := by
    unfold σ; field_simp; ring
  rw [h, abs_mul]
  have h1 : |(1 - s * t) / ((1 + s ^ 2) * (1 + t ^ 2))| ≤ 1 := by
    rw [abs_le]
    constructor
    · rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (s - t), sq_nonneg (s + t), sq_nonneg (s * t), sq_nonneg s, sq_nonneg t]
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (s - t), sq_nonneg (s + t), sq_nonneg (s * t), sq_nonneg s, sq_nonneg t]
  calc _ ≤ |s - t| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = _ := mul_one _

lemma σ_zero : σ 0 = 0 := by simp [σ]

lemma abs_sub_σ (t : ℝ) : |t - σ t| ≤ |t| ^ 3 := by
  have ht : (0:ℝ) < 1 + t ^ 2 := by positivity
  have h : t - σ t = t ^ 3 / (1 + t ^ 2) := by unfold σ; field_simp; ring
  rw [h, abs_div, abs_pow, abs_of_pos ht, div_le_iff₀ ht]
  nlinarith [pow_nonneg (abs_nonneg t) 3, sq_nonneg t,
    mul_nonneg (pow_nonneg (abs_nonneg t) 3) (sq_nonneg t)]

/-! ## 2. Euclidean norm and spectral norm -/

/-- Euclidean norm. -/
noncomputable def nrm (v : Fin k → ℝ) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin k))‖

/-- Spectral norm (`ℓ² → ℓ²` operator norm). -/
noncomputable def opn (A : Matrix (Fin r) (Fin k) ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖

lemma nrm_nonneg (v : Fin k → ℝ) : 0 ≤ nrm v := norm_nonneg _
lemma opn_nonneg (A : Matrix (Fin r) (Fin k) ℝ) : 0 ≤ opn A := norm_nonneg _

lemma nrm_sq (v : Fin k → ℝ) : nrm v ^ 2 = v ⬝ᵥ v := by
  unfold nrm; rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]

lemma dot_self_nonneg (v : Fin k → ℝ) : 0 ≤ v ⬝ᵥ v := by rw [← nrm_sq]; positivity

lemma nrm_eq (v : Fin k → ℝ) : nrm v = Real.sqrt (v ⬝ᵥ v) := by
  rw [← nrm_sq, Real.sqrt_sq (nrm_nonneg v)]

lemma nrm_add (v w : Fin k → ℝ) : nrm (v + w) ≤ nrm v + nrm w := by
  unfold nrm; rw [WithLp.toLp_add]; exact norm_add_le _ _

lemma nrm_mulVec (A : Matrix (Fin r) (Fin k) ℝ) (v : Fin k → ℝ) :
    nrm (A *ᵥ v) ≤ opn A * nrm v := by
  have h := (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)).le_opNorm (WithLp.toLp 2 v)
  exact h

lemma nrm_le_of_abs {v w : Fin k → ℝ} (h : ∀ i, |v i| ≤ |w i|) : nrm v ≤ nrm w := by
  rw [nrm_eq, nrm_eq]
  apply Real.sqrt_le_sqrt
  unfold dotProduct
  exact Finset.sum_le_sum fun i _ => by
    have := sq_le_sq.mpr (h i); nlinarith

lemma abs_le_nrm (v : Fin k → ℝ) (i : Fin k) : |v i| ≤ nrm v := by
  rw [nrm_eq]
  apply Real.abs_le_sqrt
  have : v i * v i ≤ v ⬝ᵥ v :=
    Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  nlinarith

lemma nrm_le_cube {δ : ℝ} (hδ : 0 ≤ δ) {v w : Fin k → ℝ} (h : ∀ i, |w i| ≤ δ * |v i| ^ 3) :
    nrm w ≤ δ * nrm v ^ 3 := by
  have hv := nrm_nonneg v
  have hc : 0 ≤ δ * nrm v ^ 2 := mul_nonneg hδ (sq_nonneg _)
  have key : ∀ i, |w i| ≤ |((δ * nrm v ^ 2) • v) i| := fun i => by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
    calc |w i| ≤ δ * |v i| ^ 3 := h i
      _ = δ * |v i| ^ 2 * |v i| := by ring
      _ ≤ δ * nrm v ^ 2 * |v i| := by
        have := abs_le_nrm v i
        gcongr
  calc nrm w ≤ nrm ((δ * nrm v ^ 2) • v) := nrm_le_of_abs key
    _ = δ * nrm v ^ 2 * nrm v := by
      have : nrm ((δ * nrm v ^ 2) • v) = ‖δ * nrm v ^ 2‖ * nrm v :=
        norm_smul (δ * nrm v ^ 2) (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin k))
      rw [this, Real.norm_of_nonneg hc]
    _ = _ := by ring

lemma nrm_sg (v : Fin k → ℝ) : nrm (sg v) ≤ nrm v :=
  nrm_le_of_abs fun i => by simpa [σ_zero, sg] using abs_σ_sub (v i) 0

lemma nrm_sg_sub (v : Fin k → ℝ) : nrm (sg v - v) ≤ nrm v ^ 3 := by
  simpa using nrm_le_cube (δ := 1) zero_le_one (v := v) (w := sg v - v) fun i => by
    rw [Pi.sub_apply, abs_sub_comm, one_mul]; exact abs_sub_σ (v i)

lemma nrm_cube (v : Fin k → ℝ) : nrm (cube v) ≤ nrm v ^ 3 := by
  simpa using nrm_le_cube (δ := 1) zero_le_one (v := v) (w := cube v) fun i => by
    simp [cube, abs_pow]

lemma dot_mulVec_t (A : Matrix (Fin r) (Fin k) ℝ) (v : Fin r → ℝ) (w : Fin k → ℝ) :
    v ⬝ᵥ (A *ᵥ w) = (Aᵀ *ᵥ v) ⬝ᵥ w := by
  rw [dotProduct_mulVec, mulVec_transpose]

lemma quad_cs {a b c : ℝ} (h : ∀ t : ℝ, 0 ≤ a - 2 * t * b + t ^ 2 * c) : b ^ 2 ≤ a * c := by
  have h' : ∀ t : ℝ, 0 ≤ c * (t * t) + (-2 * b) * t + a := fun t => by
    have := h t; nlinarith
  have := discrim_le_zero h'
  unfold discrim at this; nlinarith

lemma dot_expand (v w : Fin k → ℝ) (t : ℝ) :
    (v - t • w) ⬝ᵥ (v - t • w) = v ⬝ᵥ v - 2 * t * (v ⬝ᵥ w) + t ^ 2 * (w ⬝ᵥ w) := by
  simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma dot_le (v w : Fin k → ℝ) : v ⬝ᵥ w ≤ nrm v * nrm w := by
  have h : (v ⬝ᵥ w) ^ 2 ≤ (v ⬝ᵥ v) * (w ⬝ᵥ w) := quad_cs fun t => by
    rw [← dot_expand]; exact dot_self_nonneg _
  rw [← nrm_sq, ← nrm_sq, ← mul_pow] at h
  exact le_of_sq_le_sq' h (mul_nonneg (nrm_nonneg v) (nrm_nonneg w))
where
  le_of_sq_le_sq' {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := abs_le_of_sq_le_sq' h hb |>.2

/-- If `Vᵀ` is a contraction, so is `V`. -/
lemma contr_of_transpose {V : Matrix (Fin r) (Fin k) ℝ} (h : ∀ a, nrm (Vᵀ *ᵥ a) ≤ nrm a)
    (y : Fin k → ℝ) : nrm (V *ᵥ y) ≤ nrm y := by
  have h1 : nrm (V *ᵥ y) ^ 2 ≤ nrm (V *ᵥ y) * nrm y := by
    rw [nrm_sq, dot_mulVec_t]
    exact (dot_le _ _).trans (mul_le_mul_of_nonneg_right (h _) (nrm_nonneg y))
  rcases (nrm_nonneg (V *ᵥ y)).eq_or_lt with h0 | h0
  · rw [← h0]; exact nrm_nonneg y
  · nlinarith

/-! Continuity helpers, stated pointwise so that they match the integrands syntactically. -/

lemma cap {f : (Fin n → ℝ) → Fin k → ℝ} (hf : Continuous f) (i : Fin k) :
    Continuous fun x => f x i := (continuous_apply i).comp hf

lemma cmul {u v : (Fin n → ℝ) → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Continuous fun x => u x * v x := hu.mul hv

lemma cscal (c : ℝ) {u : (Fin n → ℝ) → ℝ} (hu : Continuous u) :
    Continuous fun x => c * u x := continuous_const.mul hu

lemma cadd {u v : (Fin n → ℝ) → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Continuous fun x => u x + v x := hu.add hv

lemma csum {ι : Type*} (s : Finset ι) {f : ι → (Fin n → ℝ) → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : Fin n → ℝ => (0:ℝ))
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact cadd (hf a) ih

lemma vadd {f g : (Fin n → ℝ) → Fin k → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => f x + g x := hf.add hg

lemma vsub {f g : (Fin n → ℝ) → Fin k → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => f x - g x := hf.sub hg

/-! ## 3. The measure, seen through its expectation functional -/

/-- Expectation functional of a probability measure carried by the ball `‖x‖ ≤ R`. -/
structure Mean (n : ℕ) (R : ℝ) where
  E : ((Fin n → ℝ) → ℝ) → ℝ
  hR : 0 ≤ R
  add : ∀ {f g : (Fin n → ℝ) → ℝ}, Continuous f → Continuous g →
    E (fun x => f x + g x) = E f + E g
  smul : ∀ (c : ℝ) {f : (Fin n → ℝ) → ℝ}, Continuous f → E (fun x => c * f x) = c * E f
  one : E (fun _ => 1) = 1
  mono : ∀ {f g : (Fin n → ℝ) → ℝ}, Continuous f → Continuous g →
    (∀ x, nrm x ≤ R → f x ≤ g x) → E f ≤ E g

/-- Weighted finite ensemble `Σ wᵢ δ_{xᵢ}`. -/
noncomputable def Mean.ensemble {N : ℕ} (w : Fin N → ℝ) (X : Fin N → Fin n → ℝ) (hR : 0 ≤ R)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hX : ∀ i, nrm (X i) ≤ R) : Mean n R where
  E f := ∑ i, w i * f (X i)
  hR := hR
  add _ _ := by simp [mul_add, Finset.sum_add_distrib]
  smul c _ _ := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  one := by simpa using hw1
  mono _ _ h := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _ (hX i)) (hw i)

namespace Mean

variable (m : Mean n R)

lemma const (c : ℝ) : m.E (fun _ => c) = c := by
  have := m.smul c (f := fun _ => 1) continuous_const
  simpa [m.one] using this

lemma nonneg {f : (Fin n → ℝ) → ℝ} (hf : Continuous f) (h : ∀ x, nrm x ≤ R → 0 ≤ f x) :
    0 ≤ m.E f := by
  have := m.mono continuous_const hf h
  rwa [m.const] at this

lemma sum {ι : Type*} (s : Finset ι) {f : ι → (Fin n → ℝ) → ℝ} (hf : ∀ i, Continuous (f i)) :
    m.E (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, m.E (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using m.const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [m.add (hf a) (csum s hf), ih]

end Mean

lemma cont_dot {f g : (Fin n → ℝ) → Fin k → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => f x ⬝ᵥ g x := by
  unfold dotProduct
  exact csum _ fun i => cmul (cap hf i) (cap hg i)

lemma cont_mulVec (A : Matrix (Fin r) (Fin k) ℝ) {f : (Fin n → ℝ) → Fin k → ℝ}
    (hf : Continuous f) : Continuous fun x => A *ᵥ f x :=
  continuous_pi fun i => cont_dot (f := fun _ => A i) continuous_const hf

lemma cont_σ : Continuous σ := by
  have h : ∀ t : ℝ, 1 + t ^ 2 ≠ 0 := fun t => by positivity
  exact continuous_id.div (continuous_const.add (continuous_id.pow 2)) h

lemma cont_sg {f : (Fin n → ℝ) → Fin k → ℝ} (hf : Continuous f) : Continuous fun x => sg (f x) :=
  continuous_pi fun i => cont_σ.comp ((continuous_apply i).comp hf)

lemma cont_cube {f : (Fin n → ℝ) → Fin k → ℝ} (hf : Continuous f) :
    Continuous fun x => cube (f x) :=
  continuous_pi fun i => ((continuous_apply i).comp hf).pow 3

lemma cont_stage (A : Matrix (Fin k) (Fin n) ℝ) (B : Matrix (Fin r) (Fin k) ℝ) :
    Continuous (stage A B) := cont_mulVec B (cont_sg (cont_mulVec A continuous_id))

lemma cont_comp2 (A₁ : Matrix (Fin p) (Fin n) ℝ) (B₁ : Matrix (Fin n) (Fin p) ℝ)
    (A₂ : Matrix (Fin p) (Fin n) ℝ) (B₂ : Matrix (Fin n) (Fin p) ℝ) :
    Continuous (comp2 A₁ B₁ A₂ B₂) := (cont_stage A₂ B₂).comp (cont_stage A₁ B₁)

/-- `L²(μ)` norm of a vector-valued function. -/
noncomputable def l2 (m : Mean n R) (f : (Fin n → ℝ) → Fin k → ℝ) : ℝ :=
  Real.sqrt (m.E fun x => f x ⬝ᵥ f x)

section L2
variable (m : Mean n R) {f g h : (Fin n → ℝ) → Fin k → ℝ}

lemma l2_nonneg (f : (Fin n → ℝ) → Fin k → ℝ) : 0 ≤ l2 m f := Real.sqrt_nonneg _

lemma E_dot_nonneg (hf : Continuous f) : 0 ≤ m.E fun x => f x ⬝ᵥ f x :=
  m.nonneg (cont_dot hf hf) fun _ _ => dot_self_nonneg _

lemma l2_sq (hf : Continuous f) : l2 m f ^ 2 = m.E fun x => f x ⬝ᵥ f x :=
  Real.sq_sqrt (E_dot_nonneg m hf)

lemma E_expand (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    (m.E fun x => (f x - t • g x) ⬝ᵥ (f x - t • g x)) =
      (m.E fun x => f x ⬝ᵥ f x) - 2 * t * (m.E fun x => f x ⬝ᵥ g x)
        + t ^ 2 * (m.E fun x => g x ⬝ᵥ g x) := by
  have e : (fun x => (f x - t • g x) ⬝ᵥ (f x - t • g x)) =
      fun x => (f x ⬝ᵥ f x + (-2 * t) * (f x ⬝ᵥ g x)) + t ^ 2 * (g x ⬝ᵥ g x) := by
    funext x; rw [dot_expand]; ring
  have c1 := cont_dot hf hf
  have c2 := cont_dot hf hg
  have c3 := cont_dot hg hg
  rw [e, m.add (cadd c1 (cscal _ c2)) (cscal _ c3), m.add c1 (cscal _ c2), m.smul _ c2,
    m.smul _ c3]
  ring

lemma E_cs (hf : Continuous f) (hg : Continuous g) :
    (m.E fun x => f x ⬝ᵥ g x) ^ 2 ≤ (m.E fun x => f x ⬝ᵥ f x) * (m.E fun x => g x ⬝ᵥ g x) :=
  quad_cs fun t => by
    rw [← E_expand m hf hg]
    exact E_dot_nonneg m (hf.sub (hg.const_smul t))

/-- Scalar Cauchy–Schwarz. -/
lemma E_cs' {u v : (Fin n → ℝ) → ℝ} (hu : Continuous u) (hv : Continuous v) :
    (m.E fun x => u x * v x) ^ 2 ≤ (m.E fun x => u x * u x) * (m.E fun x => v x * v x) := by
  have := E_cs m (f := fun x (_ : Fin 1) => u x) (g := fun x (_ : Fin 1) => v x)
    (continuous_pi fun _ => hu) (continuous_pi fun _ => hv)
  simpa [dotProduct] using this

lemma l2_add (hf : Continuous f) (hg : Continuous g) :
    l2 m (fun x => f x + g x) ≤ l2 m f + l2 m g := by
  have h0 := add_nonneg (l2_nonneg m f) (l2_nonneg m g)
  refine Real.sqrt_le_iff.mpr ⟨h0, ?_⟩
  have h1 := E_expand m hf hg (-1)
  simp only [neg_smul, one_smul, sub_neg_eq_add] at h1
  have h2 : (m.E fun x => f x ⬝ᵥ g x) ≤ l2 m f * l2 m g := by
    have := E_cs m hf hg
    rw [← l2_sq m hf, ← l2_sq m hg, ← mul_pow] at this
    exact (abs_le_of_sq_le_sq' this (mul_nonneg (l2_nonneg m f) (l2_nonneg m g))).2
  rw [h1, ← l2_sq m hf, ← l2_sq m hg]
  nlinarith

lemma l2_mono {g : (Fin n → ℝ) → Fin r → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, nrm x ≤ R → nrm (f x) ≤ nrm (g x)) : l2 m f ≤ l2 m g := by
  apply Real.sqrt_le_sqrt
  refine m.mono (cont_dot hf hf) (cont_dot hg hg) fun x hx => ?_
  rw [← nrm_sq, ← nrm_sq]
  exact pow_le_pow_left₀ (nrm_nonneg _) (h x hx) 2

lemma l2_bound (hf : Continuous f) {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, nrm x ≤ R → nrm (f x) ≤ C) :
    l2 m f ≤ C := by
  refine Real.sqrt_le_iff.mpr ⟨hC, ?_⟩
  rw [← m.const (C ^ 2)]
  refine m.mono (cont_dot hf hf) continuous_const fun x hx => ?_
  rw [← nrm_sq]
  exact pow_le_pow_left₀ (nrm_nonneg _) (h x hx) 2

end L2

/-! ## 4. Second moments and sorted spectral data -/

/-- Second-moment matrix `𝔼[f fᵀ]`. -/
noncomputable def cov (m : Mean n R) (f : (Fin n → ℝ) → Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun a b => m.E fun x => f x a * f x b

lemma cov_symm (m : Mean n R) (f : (Fin n → ℝ) → Fin k → ℝ) : (cov m f).IsSymm := by
  ext a b; simp [cov, mul_comm]

lemma E_mulVec_mul (m : Mean n R) (A : Matrix (Fin r) (Fin k) ℝ) {f : (Fin n → ℝ) → Fin k → ℝ}
    {g : (Fin n → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g) (a : Fin r) :
    (m.E fun x => (A *ᵥ f x) a * g x) = ∑ j, A a j * m.E fun x => f x j * g x := by
  have e : (fun x => (A *ᵥ f x) a * g x) = fun x => ∑ j, A a j * (f x j * g x) := by
    funext x; simp only [mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  have c : ∀ j, Continuous fun x => f x j * g x := fun j => cmul (cap hf j) hg
  rw [e, m.sum _ fun j => cscal _ (c j)]
  exact Finset.sum_congr rfl fun j _ => m.smul _ (c j)

lemma cov_mulVec (m : Mean n R) (A : Matrix (Fin r) (Fin k) ℝ) {f : (Fin n → ℝ) → Fin k → ℝ}
    (hf : Continuous f) : cov m (fun x => A *ᵥ f x) = A * cov m f * Aᵀ := by
  ext a b
  have cb : Continuous fun x => (A *ᵥ f x) b := (continuous_apply b).comp (cont_mulVec A hf)
  simp only [cov, of_apply]
  rw [E_mulVec_mul m A hf cb, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have e : (fun x => f x j * (A *ᵥ f x) b) = fun x => (A *ᵥ f x) b * f x j := by
    funext x; ring
  rw [e, E_mulVec_mul m A hf (cap hf j), Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [of_apply, transpose_apply]
  rw [mul_comm]
  congr 2
  funext x; ring

lemma rows_orth {N : ℕ} (v : Fin r → EuclideanSpace ℝ (Fin N))
    (h : ∀ i j, inner ℝ (v i) (v j) = if i = j then (1:ℝ) else 0) :
    (Matrix.of fun i a => v i a) * (Matrix.of fun i a => v i a)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, ← h i j, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [mul_comm]

/-- Sorted spectral data of a symmetric matrix: the rows of `U` are orthonormal eigenvectors. -/
structure EigSys (K : Matrix (Fin n) (Fin n) ℝ) where
  U : Matrix (Fin n) (Fin n) ℝ
  lam : Fin n → ℝ
  orth : U * Uᵀ = 1
  eig : U * K = diagonal lam * U
  anti : Antitone lam

/-- Spectral data supplied by the spectral theorem. -/
noncomputable def eigSys (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.IsSymm) : EigSys K := by
  have hH : K.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hK
  have hS := isSymmetric_toEuclideanLin_iff.mpr hH
  let b := hS.eigenvectorBasis finrank_euclideanSpace_fin
  refine
    { U := Matrix.of fun i a => b i a
      lam := hS.eigenvalues finrank_euclideanSpace_fin
      orth := ?_
      eig := ?_
      anti := hS.eigenvalues_antitone _ }
  · exact rows_orth (fun i => b i) b.inner_eq_ite
  · ext i a
    have h := hS.apply_eigenvectorBasis finrank_euclideanSpace_fin i
    have h' := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v a) h
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    simp only [of_apply]
    calc ∑ c, b i c * K c a = ∑ c, K a c * b i c :=
          Finset.sum_congr rfl fun c _ => by rw [← hK.apply c a, mul_comm]
      _ = _ := h'

namespace EigSys

variable {K : Matrix (Fin n) (Fin n) ℝ} (S : EigSys K)

lemma orth' : S.Uᵀ * S.U = 1 := mul_eq_one_comm.mp S.orth

lemma conj : S.U * K * S.Uᵀ = diagonal S.lam := by
  rw [S.eig, Matrix.mul_assoc, S.orth, Matrix.mul_one]

lemma eq_conj : K = S.Uᵀ * diagonal S.lam * S.U := by
  rw [Matrix.mul_assoc, ← S.eig, ← Matrix.mul_assoc, S.orth', Matrix.one_mul]

/-- `𝔼 ⟨uᵢ, f⟩² = λᵢ`. -/
lemma E_proj (m : Mean n R) {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} (S : EigSys K)
    {f : (Fin n → ℝ) → Fin N → ℝ} (hf : Continuous f) (hK : K = cov m f) (i : Fin N) :
    (m.E fun x => (S.U *ᵥ f x) i * (S.U *ᵥ f x) i) = S.lam i := by
  have h := cov_mulVec m S.U hf
  rw [← hK, S.conj] at h
  have := congrFun (congrFun h i) i
  simpa [cov] using this

lemma lam_nonneg (m : Mean n R) {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} (S : EigSys K)
    {f : (Fin n → ℝ) → Fin N → ℝ} (hf : Continuous f) (hK : K = cov m f) (i : Fin N) :
    0 ≤ S.lam i := by
  rw [← S.E_proj m hf hK i]
  have c := (continuous_apply i).comp (cont_mulVec S.U hf)
  exact m.nonneg (c.mul c) fun _ _ => mul_self_nonneg _

/-- Energy in the discarded eigen-directions `i ≥ k`. -/
noncomputable def tail (k : ℕ) : ℝ := Real.sqrt (∑ i : Fin n, if k ≤ i.1 then S.lam i else 0)

/-- The first `k` eigenvectors as rows (zero rows if `k > n`). -/
noncomputable def top (k : ℕ) : Matrix (Fin k) (Fin n) ℝ :=
  Matrix.of fun j a => if h : j.1 < n then S.U ⟨j.1, h⟩ a else 0

/-- Pseudo-inverse from spectral data (with `0⁻¹ = 0`). -/
noncomputable def pinv : Matrix (Fin n) (Fin n) ℝ :=
  S.Uᵀ * diagonal (fun i => (S.lam i)⁻¹) * S.U

end EigSys

lemma sum_pad (f : Fin n → ℝ) (k : ℕ) :
    (∑ j : Fin k, if h : j.1 < n then f ⟨j.1, h⟩ else 0) =
      ∑ i : Fin n, if i.1 < k then f i else 0 := by
  let g : ℕ → ℝ := fun i => if h : i < n then f ⟨i, h⟩ else 0
  have h1 : (∑ j : Fin k, if h : j.1 < n then f ⟨j.1, h⟩ else 0) = ∑ i ∈ Finset.range k, g i :=
    (Finset.sum_range fun i => g i).symm
  have h2 : (∑ i : Fin n, if i.1 < k then f i else 0) =
      ∑ i ∈ Finset.range n, if i < k then g i else 0 := by
    rw [Finset.sum_range fun i => if i < k then g i else 0]
    exact Finset.sum_congr rfl fun i _ => by simp [g]
  have h3 : ∀ i, (if i < k then g i else 0) = if i < n then (if i < k then g i else 0) else 0 := by
    intro i; by_cases hi : i < n <;> simp [g, hi]
  rw [h1, h2, ← Finset.sum_filter, ← Finset.sum_filter_of_ne (p := fun i => i < n)]
  · exact Finset.sum_congr (by ext i; simp [and_comm]) fun _ _ => rfl
  · intro i _ hi; by_contra hn; exact hi (by simp [g, hn])

namespace EigSys

variable {K : Matrix (Fin n) (Fin n) ℝ} (S : EigSys K)

lemma top_mul_transpose (k : ℕ) :
    S.top k * (S.top k)ᵀ = diagonal fun j : Fin k => if j.1 < n then (1:ℝ) else 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hi : i.1 < n <;> by_cases hj : j.1 < n
  · have h := congrFun (congrFun S.orth ⟨i.1, hi⟩) ⟨j.1, hj⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simp only [top, transpose_apply, of_apply, hi, hj, dite_true, ite_true] at h ⊢
    rw [h]
    simp [Fin.ext_iff]
  · have : i ≠ j := fun e => hj (e ▸ hi)
    simp [top, hj, this]
  · have : i ≠ j := fun e => hi (e ▸ hj)
    simp [top, hi, this]
  · simp [top, hi]

lemma nrm_topT (k : ℕ) (a : Fin k → ℝ) : nrm ((S.top k)ᵀ *ᵥ a) ≤ nrm a := by
  rw [nrm_eq, nrm_eq]
  apply Real.sqrt_le_sqrt
  rw [dot_mulVec_t, transpose_transpose, mulVec_mulVec, S.top_mul_transpose]
  unfold dotProduct
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mulVec_diagonal]
  split_ifs
  · simp
  · simpa using mul_self_nonneg (a j)

lemma nrm_top (k : ℕ) (y : Fin n → ℝ) : nrm (S.top k *ᵥ y) ≤ nrm y :=
  contr_of_transpose (S.nrm_topT k) y

/-- The discarded part of `y` has energy `Σ_{i ≥ k} ⟨uᵢ, y⟩²`. -/
lemma residual (k : ℕ) (y : Fin n → ℝ) :
    (y - (S.top k)ᵀ *ᵥ (S.top k *ᵥ y)) ⬝ᵥ (y - (S.top k)ᵀ *ᵥ (S.top k *ᵥ y)) =
      ∑ i : Fin n, if k ≤ i.1 then (S.U *ᵥ y) i * (S.U *ᵥ y) i else 0 := by
  set z : Fin n → ℝ := fun i => if k ≤ i.1 then (S.U *ᵥ y) i else 0 with hz
  have h : y - (S.top k)ᵀ *ᵥ (S.top k *ᵥ y) = S.Uᵀ *ᵥ z := by
    have hy : y = S.Uᵀ *ᵥ (S.U *ᵥ y) := by rw [mulVec_mulVec, S.orth', one_mulVec]
    have ht : (S.top k)ᵀ *ᵥ (S.top k *ᵥ y) =
        S.Uᵀ *ᵥ (fun i => if i.1 < k then (S.U *ᵥ y) i else 0) := by
      funext a
      have := sum_pad (fun i => S.U i a * (S.U *ᵥ y) i) k
      simp only [mulVec, dotProduct, transpose_apply] at this ⊢
      rw [show (∑ i : Fin n, S.U i a * (if i.1 < k then ∑ c, S.U i c * y c else 0)) =
        ∑ i : Fin n, if i.1 < k then S.U i a * ∑ c, S.U i c * y c else 0 from
          Finset.sum_congr rfl fun i _ => by split_ifs <;> simp, ← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j.1 < n <;> simp [top, hj]
    rw [ht]
    nth_rewrite 1 [hy]
    rw [← mulVec_sub]
    congr 1
    funext i
    simp only [hz, Pi.sub_apply]
    by_cases hi : i.1 < k
    · simp [hi, not_le.mpr hi]
    · simp [hi, not_lt.mp hi]
  rw [h, dot_mulVec_t, transpose_transpose, mulVec_mulVec, S.orth, one_mulVec]
  unfold dotProduct
  exact Finset.sum_congr rfl fun i _ => by simp only [hz]; split_ifs <;> simp

end EigSys

/-- `L²(μ)` size of the discarded part = spectral tail. -/
lemma l2_residual (m : Mean n R) {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} (S : EigSys K)
    {f : (Fin n → ℝ) → Fin N → ℝ} (hf : Continuous f) (hK : K = cov m f) (k : ℕ) :
    l2 m (fun x => f x - (S.top k)ᵀ *ᵥ (S.top k *ᵥ f x)) = S.tail k := by
  unfold l2 EigSys.tail
  congr 1
  simp only [S.residual]
  have c : ∀ i, Continuous fun x => (S.U *ᵥ f x) i * (S.U *ᵥ f x) i := fun i =>
    ((continuous_apply i).comp (cont_mulVec S.U hf)).mul
      ((continuous_apply i).comp (cont_mulVec S.U hf))
  rw [m.sum _ fun i => by
    by_cases h : k ≤ i.1
    · simpa [h] using c i
    · simpa [h] using continuous_const]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : k ≤ i.1
  · simpa [h] using S.E_proj m hf hK i
  · simpa [h] using m.const 0

/-! ## 5. The closed-form collapse operator -/

section Collapse
variable (m : Mean n R) (A₁ : Matrix (Fin p) (Fin n) ℝ) (B₁ : Matrix (Fin n) (Fin p) ℝ)
  (A₂ : Matrix (Fin p) (Fin n) ℝ) (B₂ : Matrix (Fin n) (Fin p) ℝ)

/-- Linear part `L = B₂ A₂ B₁ A₁` of the composition. -/
def lin : Matrix (Fin n) (Fin n) ℝ := B₂ * (A₂ * (B₁ * A₁))

/-- Cubic Taylor form: `F x = L x - cubic x + O(‖x‖⁵)`. -/
def cubic (x : Fin n → ℝ) : Fin n → ℝ :=
  B₂ *ᵥ (A₂ *ᵥ (B₁ *ᵥ cube (A₁ *ᵥ x)) + cube (A₂ *ᵥ (B₁ *ᵥ (A₁ *ᵥ x))))

/-- `K = L Σ_μ Lᵀ`, with `Σ_μ = 𝔼[x xᵀ]`. -/
noncomputable def covL : Matrix (Fin n) (Fin n) ℝ :=
  lin A₁ B₁ A₂ B₂ * cov m (fun x => x) * (lin A₁ B₁ A₂ B₂)ᵀ

lemma covL_eq : covL m A₁ B₁ A₂ B₂ = cov m (fun x => lin A₁ B₁ A₂ B₂ *ᵥ x) :=
  (cov_mulVec m _ continuous_id).symm

lemma covL_symm : (covL m A₁ B₁ A₂ B₂).IsSymm := by rw [covL_eq]; exact cov_symm m _

variable {A₁ B₁ A₂ B₂} (S : EigSys (covL m A₁ B₁ A₂ B₂)) (k : ℕ) (δ : ℝ)

/-- Moment-matched curvature of ridge `j`:
`𝔼[⟨uⱼ, cubic⟩ ⟨uⱼ, L x⟩³] / 𝔼[⟨uⱼ, L x⟩⁶]`. -/
noncomputable def curv (j : Fin k) : ℝ :=
  (m.E fun x => (S.top k *ᵥ cubic A₁ B₁ A₂ B₂ x) j *
      cube (S.top k *ᵥ (lin A₁ B₁ A₂ B₂ *ᵥ x)) j) /
    m.E fun x => cube (S.top k *ᵥ (lin A₁ B₁ A₂ B₂ *ᵥ x)) j *
      cube (S.top k *ᵥ (lin A₁ B₁ A₂ B₂ *ᵥ x)) j

/-- Ridge scale `αⱼ = √max(curvⱼ, δ)`. -/
noncomputable def scale (j : Fin k) : ℝ := Real.sqrt (max (curv m S k j) δ)

/-- `Ã = diag(α) U_kᵀ L`. -/
noncomputable def ridgeA : Matrix (Fin k) (Fin n) ℝ :=
  diagonal (scale m S k δ) * (S.top k * lin A₁ B₁ A₂ B₂)

/-- Moment-only readout `U_k diag(α)⁻¹`. -/
noncomputable def momB : Matrix (Fin n) (Fin k) ℝ :=
  (S.top k)ᵀ * diagonal fun j => (scale m S k δ j)⁻¹

end Collapse

/-- Least-squares readout `𝔼[F ψᵀ] 𝔼[ψ ψᵀ]⁺`. -/
noncomputable def lsqB (m : Mean n R) (F : (Fin n → ℝ) → Fin r → ℝ)
    (ψ : (Fin n → ℝ) → Fin k → ℝ) : Matrix (Fin r) (Fin k) ℝ :=
  (Matrix.of fun a j => m.E fun x => F x a * ψ x j) * (eigSys (cov m ψ) (cov_symm m ψ)).pinv

section Final
variable (m : Mean n R) (A₁ : Matrix (Fin p) (Fin n) ℝ) (B₁ : Matrix (Fin n) (Fin p) ℝ)
  (A₂ : Matrix (Fin p) (Fin n) ℝ) (B₂ : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) (δ : ℝ)

/-- Collapsed input matrix `Ã ∈ ℝ^{k×n}`. -/
noncomputable def collapseA : Matrix (Fin k) (Fin n) ℝ :=
  ridgeA m (eigSys (covL m A₁ B₁ A₂ B₂) (covL_symm m A₁ B₁ A₂ B₂)) k δ

/-- Collapsed output matrix `B̃ ∈ ℝ^{n×k}`. -/
noncomputable def collapseB : Matrix (Fin n) (Fin k) ℝ :=
  lsqB m (comp2 A₁ B₁ A₂ B₂) fun x => sg (collapseA m A₁ B₁ A₂ B₂ k δ *ᵥ x)

/-- The collapsed single-stage map `G x = B̃ σ(Ã x)`. -/
noncomputable def collapse : (Fin n → ℝ) → Fin n → ℝ :=
  stage (collapseA m A₁ B₁ A₂ B₂ k δ) (collapseB m A₁ B₁ A₂ B₂ k δ)

/-- `L²(μ)` distance to the two-stage map. -/
noncomputable def err (G : (Fin n → ℝ) → Fin n → ℝ) : ℝ :=
  l2 m fun x => comp2 A₁ B₁ A₂ B₂ x - G x

/-- Cubic constant `κ = b₂ (a₂ b₁ a₁³ + (a₂ b₁ a₁)³)`. -/
noncomputable def kap : ℝ :=
  opn B₂ * (opn A₂ * opn B₁ * opn A₁ ^ 3 + (opn A₂ * opn B₁ * opn A₁) ^ 3)

/-- `s = b₂ a₂ b₁ a₁`. -/
noncomputable def gain : ℝ := opn B₂ * (opn A₂ * opn B₁ * opn A₁)

end Final

/-! ## 6. Upper bound -/

section Upper
variable (m : Mean n R) {A₁ : Matrix (Fin p) (Fin n) ℝ} {B₁ : Matrix (Fin n) (Fin p) ℝ}
  {A₂ : Matrix (Fin p) (Fin n) ℝ} {B₂ : Matrix (Fin n) (Fin p) ℝ}

lemma nrm_chain (z : Fin p → ℝ) : nrm (A₂ *ᵥ (B₁ *ᵥ z)) ≤ opn A₂ * opn B₁ * nrm z := by
  have h1 := nrm_mulVec A₂ (B₁ *ᵥ z)
  have h2 := mul_le_mul_of_nonneg_left (nrm_mulVec B₁ z) (opn_nonneg A₂)
  linarith

lemma lin_mulVec (x : Fin n → ℝ) :
    lin A₁ B₁ A₂ B₂ *ᵥ x = B₂ *ᵥ (A₂ *ᵥ (B₁ *ᵥ (A₁ *ᵥ x))) := by
  simp only [lin, mulVec_mulVec]

lemma kap_nonneg : 0 ≤ kap A₁ B₁ A₂ B₂ := by
  have := opn_nonneg A₁; have := opn_nonneg B₁; have := opn_nonneg A₂; have := opn_nonneg B₂
  unfold kap; positivity

lemma gain_nonneg : 0 ≤ gain A₁ B₁ A₂ B₂ := by
  have := opn_nonneg A₁; have := opn_nonneg B₁; have := opn_nonneg A₂; have := opn_nonneg B₂
  unfold gain; positivity

/-- Shared estimate behind the linearisation error and the cubic form. -/
lemma cubic_est {x : Fin n → ℝ} {u v : Fin p → ℝ}
    (hu : nrm u ≤ nrm (A₁ *ᵥ x) ^ 3)
    (hv : nrm v ≤ (opn A₂ * opn B₁ * nrm (A₁ *ᵥ x)) ^ 3) :
    nrm (B₂ *ᵥ (A₂ *ᵥ (B₁ *ᵥ u) + v)) ≤ kap A₁ B₁ A₂ B₂ * nrm x ^ 3 := by
  have a1 := opn_nonneg A₁; have b1 := opn_nonneg B₁
  have a2 := opn_nonneg A₂; have b2 := opn_nonneg B₂
  have hx := nrm_nonneg x
  have h1 := nrm_mulVec A₁ x
  have h0 := nrm_nonneg (A₁ *ᵥ x)
  calc nrm (B₂ *ᵥ (A₂ *ᵥ (B₁ *ᵥ u) + v)) ≤ opn B₂ * nrm (A₂ *ᵥ (B₁ *ᵥ u) + v) := nrm_mulVec _ _
    _ ≤ opn B₂ * (opn A₂ * opn B₁ * (opn A₁ * nrm x) ^ 3
          + (opn A₂ * opn B₁ * (opn A₁ * nrm x)) ^ 3) := by
        refine mul_le_mul_of_nonneg_left ((nrm_add _ _).trans (add_le_add ?_ ?_)) b2
        · refine (nrm_chain u).trans (mul_le_mul_of_nonneg_left (hu.trans ?_) (by positivity))
          exact pow_le_pow_left₀ h0 h1 3
        · refine hv.trans (pow_le_pow_left₀ (by positivity) ?_ 3)
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = kap A₁ B₁ A₂ B₂ * nrm x ^ 3 := by unfold kap; ring

/-- Pointwise linearisation error of the composition. -/
lemma nrm_comp_sub_lin (x : Fin n → ℝ) :
    nrm (comp2 A₁ B₁ A₂ B₂ x - lin A₁ B₁ A₂ B₂ *ᵥ x) ≤ kap A₁ B₁ A₂ B₂ * nrm x ^ 3 := by
  set z := A₁ *ᵥ x
  set y := A₂ *ᵥ (B₁ *ᵥ sg z)
  have e : comp2 A₁ B₁ A₂ B₂ x - lin A₁ B₁ A₂ B₂ *ᵥ x =
      B₂ *ᵥ (A₂ *ᵥ (B₁ *ᵥ (sg z - z)) + (sg y - y)) := by
    rw [lin_mulVec]
    simp only [comp2, stage, Function.comp_apply, mulVec_add, mulVec_sub]
    abel
  rw [e]
  refine cubic_est (nrm_sg_sub z) ((nrm_sg_sub y).trans ?_)
  refine pow_le_pow_left₀ (nrm_nonneg _) ((nrm_chain _).trans ?_) 3
  exact mul_le_mul_of_nonneg_left (nrm_sg z) (mul_nonneg (opn_nonneg _) (opn_nonneg _))

lemma nrm_cubic (x : Fin n → ℝ) :
    nrm (cubic A₁ B₁ A₂ B₂ x) ≤ kap A₁ B₁ A₂ B₂ * nrm x ^ 3 := by
  refine cubic_est (nrm_cube _) ((nrm_cube _).trans ?_)
  exact pow_le_pow_left₀ (nrm_nonneg _) (nrm_chain _) 3

lemma nrm_lin (x : Fin n → ℝ) : nrm (lin A₁ B₁ A₂ B₂ *ᵥ x) ≤ gain A₁ B₁ A₂ B₂ * nrm x := by
  rw [lin_mulVec]
  have h1 := nrm_mulVec B₂ (A₂ *ᵥ (B₁ *ᵥ (A₁ *ᵥ x)))
  have h2 := mul_le_mul_of_nonneg_left (nrm_chain (A₂ := A₂) (B₁ := B₁) (A₁ *ᵥ x)) (opn_nonneg B₂)
  have h3 := mul_le_mul_of_nonneg_left (nrm_mulVec A₁ x)
    (mul_nonneg (opn_nonneg B₂) (mul_nonneg (opn_nonneg A₂) (opn_nonneg B₁)))
  unfold gain; nlinarith

lemma cont_lin : Continuous fun x => lin A₁ B₁ A₂ B₂ *ᵥ x := cont_mulVec _ continuous_id

lemma cont_cubic : Continuous (cubic A₁ B₁ A₂ B₂) := by
  have h1 := cont_mulVec A₁ (continuous_id (X := Fin n → ℝ))
  exact cont_mulVec _ ((cont_mulVec _ (cont_mulVec _ (cont_cube h1))).add
    (cont_cube (cont_mulVec _ (cont_mulVec _ h1))))

lemma cube_le {x R : ℝ} (hx : 0 ≤ x) (h : x ≤ R) : x ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ hx h 3

lemma l2_comp_sub_lin :
    l2 m (fun x => comp2 A₁ B₁ A₂ B₂ x - lin A₁ B₁ A₂ B₂ *ᵥ x) ≤ kap A₁ B₁ A₂ B₂ * R ^ 3 := by
  have hR := m.hR
  refine l2_bound m ((cont_comp2 _ _ _ _).sub cont_lin) (mul_nonneg kap_nonneg (by positivity)) ?_
  exact fun x hx => (nrm_comp_sub_lin x).trans
    (mul_le_mul_of_nonneg_left (cube_le (nrm_nonneg x) hx) kap_nonneg)

variable (S : EigSys (covL m A₁ B₁ A₂ B₂)) (k : ℕ) {δ : ℝ}

lemma scale_pos (hδ : 0 < δ) (j : Fin k) : 0 < scale m S k δ j :=
  Real.sqrt_pos.mpr (lt_max_of_lt_right hδ)

/-- The curvature-matched cubic remainder of the ridge expansion. -/
lemma l2_ridge_cubic (hδ : 0 < δ) :
    l2 m (fun x (j : Fin k) => max (curv m S k j) δ *
        cube (S.top k *ᵥ (lin A₁ B₁ A₂ B₂ *ᵥ x)) j) ≤
      kap A₁ B₁ A₂ B₂ * R ^ 3 + δ * (gain A₁ B₁ A₂ B₂ * R) ^ 3 := by
  have hR := m.hR
  set ℓ : (Fin n → ℝ) → Fin k → ℝ := fun x => S.top k *ᵥ (lin A₁ B₁ A₂ B₂ *ᵥ x) with hℓ
  set c : (Fin n → ℝ) → Fin k → ℝ := fun x => S.top k *ᵥ cubic A₁ B₁ A₂ B₂ x with hc
  have cℓ : Continuous ℓ := cont_mulVec _ cont_lin
  have cc : Continuous c := cont_mulVec _ cont_cubic
  have c3 : ∀ j, Continuous fun x => cube (ℓ x) j := cap (cont_cube cℓ)
  let τ := curv m S k
  let q : Fin k → ℝ := fun j => min |τ j| (max (τ j) δ)
  have hq0 : ∀ j, 0 ≤ q j := fun j => le_min (abs_nonneg _) (hδ.le.trans (le_max_right _ _))
  have hr0 : ∀ j, 0 ≤ max (τ j) δ - q j := fun j => sub_nonneg.mpr (min_le_right _ _)
  have hr1 : ∀ j, max (τ j) δ - q j ≤ δ := fun j => by
    simp only [q]
    rcases le_total |τ j| (max (τ j) δ) with h | h
    · rw [min_eq_left h]
      rcases le_total (τ j) δ with h' | h'
      · rw [max_eq_right h']; linarith [abs_nonneg (τ j)]
      · rw [max_eq_left h']; linarith [le_abs_self (τ j)]
    · rw [min_eq_right h]; linarith
  have split : (fun x (j : Fin k) => max (τ j) δ * cube (ℓ x) j) =
      fun x => (fun j => q j * cube (ℓ x) j) + fun j => (max (τ j) δ - q j) * cube (ℓ x) j := by
    funext x j; simp only [Pi.add_apply]; ring
  have k1 : Continuous fun x (j : Fin k) => q j * cube (ℓ x) j :=
    continuous_pi fun j => cscal _ (c3 j)
  have k2 : Continuous fun x (j : Fin k) => (max (τ j) δ - q j) * cube (ℓ x) j :=
    continuous_pi fun j => cscal _ (c3 j)
  change l2 m (fun x (j : Fin k) => max (τ j) δ * cube (ℓ x) j) ≤ _
  rw [split]
  refine (l2_add m k1 k2).trans (add_le_add ?_ ?_)
  · -- Cauchy–Schwarz in each direction, then Bessel
    have step : l2 m (fun x (j : Fin k) => q j * cube (ℓ x) j) ≤ l2 m c := by
      apply Real.sqrt_le_sqrt
      simp only [dotProduct]
      have cj : ∀ j, Continuous fun x => c x j := cap cc
      rw [m.sum _ fun j => cmul (cscal (q j) (c3 j)) (cscal (q j) (c3 j)),
        m.sum _ fun j => cmul (cj j) (cj j)]
      refine Finset.sum_le_sum fun j _ => ?_
      have e : (fun x => q j * cube (ℓ x) j * (q j * cube (ℓ x) j)) =
          fun x => q j ^ 2 * (cube (ℓ x) j * cube (ℓ x) j) := by funext x; ring
      rw [e, m.smul _ (cmul (c3 j) (c3 j))]
      set D := m.E fun x => cube (ℓ x) j * cube (ℓ x) j with hD
      set N := m.E fun x => c x j * cube (ℓ x) j with hN
      have hτ : τ j = N / D := rfl
      have hD0 : 0 ≤ D := m.nonneg ((c3 j).mul (c3 j)) fun _ _ => mul_self_nonneg _
      have hcs : N ^ 2 ≤ (m.E fun x => c x j * c x j) * D := E_cs' m (cj j) (c3 j)
      have hq2 : q j ^ 2 ≤ (N / D) ^ 2 := by
        rw [← hτ, ← sq_abs (τ j)]
        exact pow_le_pow_left₀ (hq0 j) (min_le_left _ _) 2
      rcases hD0.eq_or_lt with h0 | h0
      · rw [← h0, mul_zero]
        exact m.nonneg ((cj j).mul (cj j)) fun _ _ => mul_self_nonneg _
      · calc q j ^ 2 * D ≤ (N / D) ^ 2 * D := mul_le_mul_of_nonneg_right hq2 hD0
          _ = N ^ 2 / D := by field_simp
          _ ≤ _ := by rw [div_le_iff₀ h0]; exact hcs
    refine step.trans (l2_bound m cc (mul_nonneg kap_nonneg (by positivity)) fun x hx => ?_)
    exact (S.nrm_top k _).trans ((nrm_cubic x).trans
      (mul_le_mul_of_nonneg_left (cube_le (nrm_nonneg x) hx) kap_nonneg))
  · have hg := gain_nonneg (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
    refine l2_bound m k2 (by positivity) fun x hx => ?_
    have h1 : nrm (ℓ x) ≤ gain A₁ B₁ A₂ B₂ * R :=
      (S.nrm_top k _).trans ((nrm_lin x).trans (mul_le_mul_of_nonneg_left hx hg))
    refine (nrm_le_cube hδ.le (v := ℓ x) fun j => ?_).trans
      (mul_le_mul_of_nonneg_left (cube_le (nrm_nonneg _) h1) hδ.le)
    rw [abs_mul, abs_of_nonneg (hr0 j)]
    simp only [cube, abs_pow]
    exact mul_le_mul_of_nonneg_right (hr1 j) (by positivity)

/-- Upper bound already for the moment-only readout. -/
theorem momB_bound (hδ : 0 < δ) :
    err m A₁ B₁ A₂ B₂ (stage (ridgeA m S k δ) (momB m S k δ)) ≤
      S.tail k + 2 * kap A₁ B₁ A₂ B₂ * R ^ 3 + δ * (gain A₁ B₁ A₂ B₂ * R) ^ 3 := by
  set α := scale m S k δ with hα
  have hα0 : ∀ j, 0 < α j := scale_pos m S k hδ
  have hα2 : ∀ j, α j ^ 2 = max (curv m S k j) δ := fun j =>
    Real.sq_sqrt (hδ.le.trans (le_max_right _ _))
  set ℓ : (Fin n → ℝ) → Fin k → ℝ := fun x => S.top k *ᵥ (lin A₁ B₁ A₂ B₂ *ᵥ x) with hℓ
  have cℓ : Continuous ℓ := cont_mulVec _ cont_lin
  let d : (Fin n → ℝ) → Fin k → ℝ := fun x j => ℓ x j - (α j)⁻¹ * σ (α j * ℓ x j)
  have cd : Continuous d := continuous_pi fun j =>
    ((continuous_apply j).comp cℓ).sub (continuous_const.mul
      (cont_σ.comp (continuous_const.mul ((continuous_apply j).comp cℓ))))
  have e : (fun x => comp2 A₁ B₁ A₂ B₂ x - stage (ridgeA m S k δ) (momB m S k δ) x) =
      fun x => ((comp2 A₁ B₁ A₂ B₂ x - lin A₁ B₁ A₂ B₂ *ᵥ x) +
        (lin A₁ B₁ A₂ B₂ *ᵥ x - (S.top k)ᵀ *ᵥ (S.top k *ᵥ (lin A₁ B₁ A₂ B₂ *ᵥ x)))) +
        (S.top k)ᵀ *ᵥ d x := by
    funext x
    have h1 : stage (ridgeA m S k δ) (momB m S k δ) x =
        (S.top k)ᵀ *ᵥ (fun j => (α j)⁻¹ * σ (α j * ℓ x j)) := by
      unfold stage momB ridgeA
      rw [← mulVec_mulVec]
      congr 1
      funext j
      rw [mulVec_diagonal, ← mulVec_mulVec, ← mulVec_mulVec]
      simp only [sg, mulVec_diagonal]
      rfl
    have h2 : (S.top k)ᵀ *ᵥ d x = (S.top k)ᵀ *ᵥ ℓ x -
        (S.top k)ᵀ *ᵥ (fun j => (α j)⁻¹ * σ (α j * ℓ x j)) := by
      rw [← mulVec_sub]; rfl
    rw [h1, h2]
    abel
  have k1 := vsub (cont_comp2 A₁ B₁ A₂ B₂) (cont_lin (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂))
  have k2 := vsub (cont_lin (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂))
    (cont_mulVec (S.top k)ᵀ cℓ)
  have k3 := cont_mulVec (S.top k)ᵀ cd
  have k4 : Continuous fun x (j : Fin k) => max (curv m S k j) δ * cube (ℓ x) j :=
    continuous_pi fun j => continuous_const.mul ((continuous_apply j).comp (cont_cube cℓ))
  have t1 := l2_comp_sub_lin m (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
  have t2 := l2_residual m S (cont_lin (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂))
    (covL_eq m A₁ B₁ A₂ B₂) k
  have t3 : l2 m (fun x => (S.top k)ᵀ *ᵥ d x) ≤
      kap A₁ B₁ A₂ B₂ * R ^ 3 + δ * (gain A₁ B₁ A₂ B₂ * R) ^ 3 := by
    refine (l2_mono m k3 k4 fun x _ => (S.nrm_topT k (d x)).trans (nrm_le_of_abs fun j => ?_)).trans
      (l2_ridge_cubic m S k hδ)
    have hj := hα0 j
    have e1 : d x j = (α j)⁻¹ * (α j * ℓ x j - σ (α j * ℓ x j)) := by
      simp only [d]; field_simp
    have e2 : max (curv m S k j) δ * cube (ℓ x) j = (α j)⁻¹ * (α j * ℓ x j) ^ 3 := by
      rw [← hα2]; simp only [cube]; field_simp
    rw [e1, e2, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_pow]; exact abs_sub_σ _
  unfold err
  rw [e]
  have u1 := l2_add m (vadd k1 k2) k3
  have u2 := l2_add m k1 k2
  linarith

end Upper

/-! ## 7. Least-squares readout: exact normal equations and optimality -/

section LSQ
variable (m : Mean n R) {F : (Fin n → ℝ) → Fin r → ℝ} {ψ : (Fin n → ℝ) → Fin k → ℝ}

/-- Normal equations `B̃ 𝔼[ψψᵀ] = 𝔼[Fψᵀ]`, with no invertibility assumption. -/
lemma lsqB_normal (hF : Continuous F) (hψ : Continuous ψ) :
    lsqB m F ψ * cov m ψ = Matrix.of fun a j => m.E fun x => F x a * ψ x j := by
  set T := eigSys (cov m ψ) (cov_symm m ψ) with hT
  set C : Matrix (Fin r) (Fin k) ℝ := Matrix.of fun a j => m.E fun x => F x a * ψ x j with hC
  have hCU : ∀ a j, T.lam j = 0 → (C * T.Uᵀ) a j = 0 := by
    intro a j h0
    have cF : Continuous fun x => F x a := (continuous_apply a).comp hF
    have cU : Continuous fun x => (T.U *ᵥ ψ x) j := (continuous_apply j).comp (cont_mulVec T.U hψ)
    have h1 : (C * T.Uᵀ) a j = m.E fun x => (T.U *ᵥ ψ x) j * F x a := by
      rw [E_mulVec_mul m T.U hψ cF, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hC, of_apply, transpose_apply]
      rw [mul_comm]; congr 2; funext x; ring
    have h2 := E_cs' m cU cF
    rw [T.E_proj m hψ rfl j, h0, zero_mul, ← h1] at h2
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h2 (sq_nonneg _))
  have h3 : lsqB m F ψ * cov m ψ =
      C * T.Uᵀ * diagonal (fun j => (T.lam j)⁻¹ * T.lam j) * T.U := by
    have hG : cov m ψ = T.Uᵀ * diagonal T.lam * T.U := T.eq_conj
    have : lsqB m F ψ = C * (T.Uᵀ * diagonal (fun i => (T.lam i)⁻¹) * T.U) := rfl
    rw [this]
    refine (congrArg (fun G => C * (T.Uᵀ * diagonal (fun i => (T.lam i)⁻¹) * T.U) * G) hG).trans ?_
    calc C * (T.Uᵀ * diagonal (fun i => (T.lam i)⁻¹) * T.U) * (T.Uᵀ * diagonal T.lam * T.U)
        = C * T.Uᵀ * diagonal (fun i => (T.lam i)⁻¹) * (T.U * T.Uᵀ) * diagonal T.lam * T.U := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [T.orth, Matrix.mul_one, Matrix.mul_assoc (C * T.Uᵀ), diagonal_mul_diagonal]
  have h4 : C * T.Uᵀ * diagonal (fun j => (T.lam j)⁻¹ * T.lam j) = C * T.Uᵀ := by
    ext a j
    rw [Matrix.mul_diagonal]
    by_cases h0 : T.lam j = 0
    · rw [hCU a j h0, zero_mul]
    · rw [inv_mul_cancel₀ h0, mul_one]
  rw [h3, h4, Matrix.mul_assoc, T.orth', Matrix.mul_one]

/-- Pythagoras: replacing any readout `B` by the least-squares one removes exactly
`𝔼‖(B̃ - B)ψ‖²`. -/
theorem lsqB_pythagoras (hF : Continuous F) (hψ : Continuous ψ) (B : Matrix (Fin r) (Fin k) ℝ) :
    l2 m (fun x => F x - B *ᵥ ψ x) ^ 2 =
      l2 m (fun x => F x - lsqB m F ψ *ᵥ ψ x) ^ 2 +
        l2 m (fun x => (lsqB m F ψ - B) *ᵥ ψ x) ^ 2 := by
  set Z := lsqB m F ψ with hZ
  set D := Z - B with hD
  have c1 : Continuous fun x => F x - Z *ᵥ ψ x := hF.sub (cont_mulVec Z hψ)
  have c2 : Continuous fun x => D *ᵥ ψ x := cont_mulVec D hψ
  have orth : (m.E fun x => (F x - Z *ᵥ ψ x) ⬝ᵥ (D *ᵥ ψ x)) = 0 := by
    have h0 : ∀ a j, (m.E fun x => ψ x j * (F x - Z *ᵥ ψ x) a) = 0 := by
      intro a j
      have cj : Continuous fun x => ψ x j := (continuous_apply j).comp hψ
      have cF : Continuous fun x => F x a := (continuous_apply a).comp hF
      have cZ : Continuous fun x => (Z *ᵥ ψ x) a := (continuous_apply a).comp (cont_mulVec Z hψ)
      have e : (fun x => ψ x j * (F x - Z *ᵥ ψ x) a) =
          fun x => F x a * ψ x j + (-1) * ((Z *ᵥ ψ x) a * ψ x j) := by
        funext x; simp only [Pi.sub_apply]; ring
      rw [e, m.add (cmul cF cj) (cscal _ (cmul cZ cj)), m.smul _ (cmul cZ cj),
        E_mulVec_mul m Z hψ cj]
      have h := congrFun (congrFun (lsqB_normal m hF hψ) a) j
      rw [Matrix.mul_apply] at h
      simp only [cov, of_apply] at h
      rw [← h]; ring
    have cr : ∀ a, Continuous fun x => (F x - Z *ᵥ ψ x) a := fun a => (continuous_apply a).comp c1
    have e : (fun x => (F x - Z *ᵥ ψ x) ⬝ᵥ (D *ᵥ ψ x)) =
        fun x => ∑ a, (D *ᵥ ψ x) a * (F x - Z *ᵥ ψ x) a := by
      funext x; exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [e, m.sum _ fun a => cmul (cap c2 a) (cr a)]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [E_mulVec_mul m D hψ (cr a)]
    exact Finset.sum_eq_zero fun j _ => by rw [h0, mul_zero]
  have e : (fun x => F x - B *ᵥ ψ x) =
      fun x => (F x - Z *ᵥ ψ x) - (-1 : ℝ) • (D *ᵥ ψ x) := by
    funext x; rw [hD, sub_mulVec]; simp
  rw [l2_sq m (vsub hF (cont_mulVec B hψ)), l2_sq m c1, l2_sq m c2]
  have e' : (fun x => (F x - B *ᵥ ψ x) ⬝ᵥ (F x - B *ᵥ ψ x)) = fun x =>
      ((F x - Z *ᵥ ψ x) - (-1 : ℝ) • (D *ᵥ ψ x)) ⬝ᵥ ((F x - Z *ᵥ ψ x) - (-1 : ℝ) • (D *ᵥ ψ x)) := by
    funext x; rw [← congrFun e x]
  rw [e', E_expand m c1 c2, orth]
  ring

lemma lsqB_le (hF : Continuous F) (hψ : Continuous ψ) (B : Matrix (Fin r) (Fin k) ℝ) :
    l2 m (fun x => F x - lsqB m F ψ *ᵥ ψ x) ≤ l2 m (fun x => F x - B *ᵥ ψ x) := by
  have := lsqB_pythagoras m hF hψ B
  refine le_of_sq_le_sq ?_ (l2_nonneg m _)
  nlinarith [sq_nonneg (l2 m fun x => (lsqB m F ψ - B) *ᵥ ψ x)]
where
  le_of_sq_le_sq {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := (abs_le_of_sq_le_sq' h hb).2

end LSQ

/-! ## 8. Lower bound for every width-`k` map -/

/-- Orthonormal rows annihilating a `k`-column matrix; there are at least `N - k` of them. -/
lemma exists_annihilator {N : ℕ} (B : Matrix (Fin N) (Fin k) ℝ) :
    ∃ (r : ℕ) (Q : Matrix (Fin r) (Fin N) ℝ), N ≤ r + k ∧ Q * Qᵀ = 1 ∧ Q * B = 0 := by
  let T := Matrix.toEuclideanLin Bᵀ
  let W := LinearMap.ker T
  let b := stdOrthonormalBasis ℝ W
  refine ⟨Module.finrank ℝ W, Matrix.of fun i a => (b i : EuclideanSpace ℝ (Fin N)) a, ?_, ?_, ?_⟩
  · have h1 := LinearMap.finrank_range_add_finrank_ker T
    have h2 := Submodule.finrank_le (LinearMap.range T)
    rw [finrank_euclideanSpace_fin] at h1 h2
    change N ≤ Module.finrank ℝ (LinearMap.ker T) + k
    omega
  · exact rows_orth (fun i => (b i : EuclideanSpace ℝ (Fin N))) b.inner_eq_ite
  · ext i c
    have h : T (b i : EuclideanSpace ℝ (Fin N)) = 0 := LinearMap.mem_ker.mp (b i).2
    have h' := congrArg (fun v : EuclideanSpace ℝ (Fin k) => v c) h
    rw [Matrix.mul_apply]
    simp only [of_apply, Matrix.zero_apply]
    calc ∑ a, (b i : EuclideanSpace ℝ (Fin N)) a * B a c
        = ∑ a, Bᵀ c a * (b i : EuclideanSpace ℝ (Fin N)) a :=
          Finset.sum_congr rfl fun a _ => mul_comm _ _
      _ = 0 := h'

lemma sum_top_weights {N : ℕ} {lam w : Fin N → ℝ} (ha : Antitone lam) (h0 : ∀ i, 0 ≤ lam i)
    (w0 : ∀ i, 0 ≤ w i) (w1 : ∀ i, w i ≤ 1) (k : ℕ) (hw : (N : ℝ) ≤ ∑ i, w i + k) :
    (∑ i : Fin N, if k ≤ i.1 then lam i else 0) ≤ ∑ i, lam i * w i := by
  by_cases hk : k < N
  · set μ := lam ⟨k, hk⟩
    have hμ : 0 ≤ μ := h0 _
    have term : ∀ i : Fin N, μ * (w i - if k ≤ i.1 then 1 else 0) ≤
        lam i * w i - if k ≤ i.1 then lam i else 0 := by
      intro i
      by_cases hi : k ≤ i.1
      · have : lam i ≤ μ := ha (Fin.mk_le_of_le_val hi)
        simp only [hi, ite_true]
        nlinarith [w1 i]
      · have : μ ≤ lam i := ha (Fin.le_def.mpr (by simpa using (not_le.mp hi).le))
        simp only [hi, ite_false, sub_zero]
        exact mul_le_mul_of_nonneg_right this (w0 i)
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => term i
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hs
    have hc : (∑ i : Fin N, if k ≤ i.1 then (1:ℝ) else 0) = N - k := by
      have h1 : (∑ i : Fin N, if i.1 < k then (1:ℝ) else 0) = k := by
        rw [← sum_pad (fun _ => (1:ℝ)) k]
        have : ∀ j : Fin k, j.1 < N := fun j => j.2.trans hk
        simp [this]
      have h2 : (∑ i : Fin N, if k ≤ i.1 then (1:ℝ) else 0) +
          (∑ i : Fin N, if i.1 < k then (1:ℝ) else 0) = N := by
        rw [← Finset.sum_add_distrib]
        have : ∀ i : Fin N, ((if k ≤ i.1 then (1:ℝ) else 0) + if i.1 < k then 1 else 0) = 1 := by
          intro i; by_cases hi : k ≤ i.1
          · simp [hi, not_lt.mpr hi]
          · simp [hi, not_le.mp hi]
        simp [this]
      linarith
    rw [hc] at hs
    have : 0 ≤ μ * (∑ i, w i - (N - k)) := mul_nonneg hμ (by linarith)
    linarith
  · have : ∀ i : Fin N, ¬ k ≤ i.1 := fun i h => hk (h.trans_lt i.2)
    simp only [this, ite_false, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (h0 i) (w0 i)

/-- **Obstruction.** Any `B ψ(x)` with `k` columns misses `f` by at least the spectral tail of
`𝔼[f fᵀ]`, for every continuous feature map `ψ`. -/
theorem tail_le_l2 (m : Mean n R) {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} (S : EigSys K)
    {f : (Fin n → ℝ) → Fin N → ℝ} (hf : Continuous f) (hK : K = cov m f)
    {ψ : (Fin n → ℝ) → Fin k → ℝ} (hψ : Continuous ψ) (B : Matrix (Fin N) (Fin k) ℝ) :
    S.tail k ≤ l2 m fun x => f x - B *ᵥ ψ x := by
  obtain ⟨r, Q, hr, hQ, hQB⟩ := exists_annihilator B
  have hQT : ∀ a, nrm (Qᵀ *ᵥ a) ≤ nrm a := fun a => le_of_eq <| by
    rw [nrm_eq, nrm_eq, dot_mulVec_t, transpose_transpose, mulVec_mulVec, hQ, one_mulVec]
  have step1 : l2 m (fun x => Q *ᵥ f x) ≤ l2 m fun x => f x - B *ᵥ ψ x := by
    refine l2_mono m (cont_mulVec Q hf) (hf.sub (cont_mulVec B hψ)) fun x _ => ?_
    have : Q *ᵥ f x = Q *ᵥ (f x - B *ᵥ ψ x) := by
      rw [mulVec_sub, mulVec_mulVec, hQB, zero_mulVec, sub_zero]
    rw [this]; exact contr_of_transpose hQT _
  refine le_trans ?_ step1
  apply Real.sqrt_le_sqrt
  let P := Q * S.Uᵀ
  have hP : P * Pᵀ = 1 := by
    simp only [P, transpose_mul, transpose_transpose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc S.Uᵀ, S.orth', Matrix.one_mul, hQ]
  let w : Fin N → ℝ := fun i => ∑ a, P a i * P a i
  have hE : (m.E fun x => (Q *ᵥ f x) ⬝ᵥ (Q *ᵥ f x)) = ∑ i, S.lam i * w i := by
    have h1 := cov_mulVec m Q hf
    have c := cont_mulVec Q hf
    have h2 : (m.E fun x => (Q *ᵥ f x) ⬝ᵥ (Q *ᵥ f x)) = ∑ a, cov m (fun x => Q *ᵥ f x) a a := by
      simp only [dotProduct]
      rw [m.sum _ fun a => cmul (cap c a) (cap c a)]
      rfl
    have h3 : Q * K * Qᵀ = P * diagonal S.lam * Pᵀ := by
      nth_rewrite 1 [S.eq_conj]
      simp only [P, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [h2, h1, ← hK, h3]
    simp only [Matrix.mul_apply, transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [w, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by simp [Matrix.diagonal_apply]; ring
  rw [hE]
  refine sum_top_weights S.anti (S.lam_nonneg m hf hK)
    (fun i => Finset.sum_nonneg fun a _ => mul_self_nonneg _) (fun i => ?_) k ?_
  · have hPT : ∀ a, nrm (Pᵀ *ᵥ a) ≤ nrm a := fun a => le_of_eq <| by
      rw [nrm_eq, nrm_eq, dot_mulVec_t, transpose_transpose, mulVec_mulVec, hP, one_mulVec]
    have h := contr_of_transpose hPT (Pi.single i 1)
    have h' := pow_le_pow_left₀ (nrm_nonneg _) h 2
    rw [nrm_sq, nrm_sq] at h'
    simpa [w, dotProduct, mulVec_single_one, Pi.single_apply] using h'
  · have : ∑ i, w i = r := by
      simp only [w]
      rw [Finset.sum_comm]
      have : ∀ a, ∑ i, P a i * P a i = 1 := fun a => by
        have := congrFun (congrFun hP a) a
        simpa [Matrix.mul_apply] using this
      simp [this]
    rw [this]; exact_mod_cast hr

/-! ## 9. Main general theorems -/

section Main
variable (m : Mean n R) (A₁ : Matrix (Fin p) (Fin n) ℝ) (B₁ : Matrix (Fin n) (Fin p) ℝ)
  (A₂ : Matrix (Fin p) (Fin n) ℝ) (B₂ : Matrix (Fin n) (Fin p) ℝ)

/-- Spectral tail of `K = L Σ_μ Lᵀ` beyond index `k`: the energy dropped by width-`k` truncation. -/
noncomputable def linTail (k : ℕ) : ℝ :=
  (eigSys (covL m A₁ B₁ A₂ B₂) (covL_symm m A₁ B₁ A₂ B₂)).tail k

/-- Spectral tail of `𝔼[F Fᵀ]` beyond index `k`. -/
noncomputable def outTail (k : ℕ) : ℝ :=
  (eigSys (cov m (comp2 A₁ B₁ A₂ B₂)) (cov_symm m _)).tail k

/-- The collapse is optimal among all readouts for its ridge matrix. -/
theorem collapse_le_readout (k : ℕ) (δ : ℝ) (B : Matrix (Fin n) (Fin k) ℝ) :
    err m A₁ B₁ A₂ B₂ (collapse m A₁ B₁ A₂ B₂ k δ) ≤
      err m A₁ B₁ A₂ B₂ (stage (collapseA m A₁ B₁ A₂ B₂ k δ) B) :=
  lsqB_le m (cont_comp2 _ _ _ _) (cont_sg (cont_mulVec _ continuous_id)) B

/-- **Upper bound.** -/
theorem collapse_upper (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    err m A₁ B₁ A₂ B₂ (collapse m A₁ B₁ A₂ B₂ k δ) ≤
      linTail m A₁ B₁ A₂ B₂ k + 2 * kap A₁ B₁ A₂ B₂ * R ^ 3
        + δ * (gain A₁ B₁ A₂ B₂ * R) ^ 3 :=
  (collapse_le_readout m A₁ B₁ A₂ B₂ k δ _).trans (momB_bound m _ k hδ)

/-- **Lower bound**, for every single-stage map of width `k`: output-rank form. -/
theorem single_stage_lower (k : ℕ) (A : Matrix (Fin k) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ) :
    outTail m A₁ B₁ A₂ B₂ k ≤ err m A₁ B₁ A₂ B₂ (stage A B) :=
  tail_le_l2 m _ (cont_comp2 _ _ _ _) rfl (cont_sg (cont_mulVec A continuous_id)) B

/-- **Lower bound** with the same tail as the upper bound. -/
theorem single_stage_lower_lin (k : ℕ) (A : Matrix (Fin k) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin k) ℝ) :
    linTail m A₁ B₁ A₂ B₂ k - kap A₁ B₁ A₂ B₂ * R ^ 3 ≤ err m A₁ B₁ A₂ B₂ (stage A B) := by
  have cs : Continuous fun x => sg (A *ᵥ x) := cont_sg (cont_mulVec A continuous_id)
  have h1 := tail_le_l2 m (eigSys (covL m A₁ B₁ A₂ B₂) (covL_symm m A₁ B₁ A₂ B₂))
    cont_lin (covL_eq m A₁ B₁ A₂ B₂) cs B
  have h2 := l2_comp_sub_lin m (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
  have c1 : Continuous fun x => lin A₁ B₁ A₂ B₂ *ᵥ x - comp2 A₁ B₁ A₂ B₂ x :=
    cont_lin.sub (cont_comp2 _ _ _ _)
  have c2 : Continuous fun x => comp2 A₁ B₁ A₂ B₂ x - stage A B x :=
    (cont_comp2 _ _ _ _).sub (cont_stage A B)
  have h3 := l2_add m c1 c2
  have e1 : (fun x => (lin A₁ B₁ A₂ B₂ *ᵥ x - comp2 A₁ B₁ A₂ B₂ x) +
      (comp2 A₁ B₁ A₂ B₂ x - stage A B x)) =
      fun x => lin A₁ B₁ A₂ B₂ *ᵥ x - B *ᵥ sg (A *ᵥ x) := by
    funext x; rw [sub_add_sub_cancel]; rfl
  have e2 : l2 m (fun x => lin A₁ B₁ A₂ B₂ *ᵥ x - comp2 A₁ B₁ A₂ B₂ x) =
      l2 m (fun x => comp2 A₁ B₁ A₂ B₂ x - lin A₁ B₁ A₂ B₂ *ᵥ x) := by
    unfold l2; congr 2; funext x
    beta_reduce
    rw [← neg_sub (comp2 A₁ B₁ A₂ B₂ x), neg_dotProduct_neg]
  rw [e1, e2] at h3
  change _ ≤ l2 m _
  unfold linTail
  linarith

/-- **Near-optimality**: the closed form is within a cubic term of every width-`k` competitor. -/
theorem collapse_near_optimal (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (A : Matrix (Fin k) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin k) ℝ) :
    err m A₁ B₁ A₂ B₂ (collapse m A₁ B₁ A₂ B₂ k δ) ≤ err m A₁ B₁ A₂ B₂ (stage A B)
      + 3 * kap A₁ B₁ A₂ B₂ * R ^ 3 + δ * (gain A₁ B₁ A₂ B₂ * R) ^ 3 := by
  have h1 := collapse_upper m A₁ B₁ A₂ B₂ k hδ
  have h2 := single_stage_lower_lin m A₁ B₁ A₂ B₂ k A B
  linarith

end Main

/-! ## 10. A concrete instance: `n = p = 2` -/

section Witness

/-- `A₁`. -/ def wA₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, 1]
/-- `B₁`. -/ noncomputable def wB₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1/2, -1/2; -1, 0]
/-- `A₂`. -/ def wA₂ : Matrix (Fin 2) (Fin 2) ℝ := !![5, 0; 1, 1]
/-- `B₂`. -/ def wB₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, -2; 1, 0]

/-- The instance is not degenerate: every matrix, and `A₂ B₁`, is invertible. -/
theorem witness_nondegenerate :
    wA₁.det ≠ 0 ∧ wB₁.det ≠ 0 ∧ wA₂.det ≠ 0 ∧ wB₂.det ≠ 0 ∧ (wA₂ * wB₁).det ≠ 0 := by
  simp only [det_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [wA₁, wB₁, wA₂, wB₂, det_fin_two]; norm_num

lemma wcomp (x : Fin 2 → ℝ) : comp2 wA₁ wB₁ wA₂ wB₂ x =
    ![-2 * σ (-(1/2) * (σ (x 0 + 2 * x 1) + σ (2 * x 0 + x 1))),
      σ (5/2 * (σ (x 0 + 2 * x 1) - σ (2 * x 0 + x 1)))] := by
  have e1 : wA₁ *ᵥ x = ![x 0 + 2 * x 1, 2 * x 0 + x 1] := by
    funext i; fin_cases i <;> simp [wA₁, mulVec, dotProduct, Fin.sum_univ_two]
  funext i
  simp only [comp2, stage, Function.comp_apply, e1]
  fin_cases i
  · simp only [wA₂, wB₁, wB₂, sg, mulVec, dotProduct, Fin.sum_univ_two]
    simp
    congr 1; ring
  · simp only [wA₂, wB₁, wB₂, sg, mulVec, dotProduct, Fin.sum_univ_two]
    simp
    congr 1; ring

lemma nrm_le_one {v : Fin 2 → ℝ} (h : v 0 * v 0 + v 1 * v 1 ≤ 1) : nrm v ≤ 1 := by
  rw [nrm_eq]
  exact Real.sqrt_le_one.mpr (by simpa [dotProduct, Fin.sum_univ_two] using h)

/-- Four data points in the unit disc. -/
noncomputable def X₄ : Fin 4 → Fin 2 → ℝ := ![![1/4, 1/2], ![1/2, 1/4], ![1/4, 1/4], ![1/2, 1/2]]

/-- Uniform probability on the four points. -/
noncomputable def μ₄ : Mean 2 1 :=
  Mean.ensemble (fun _ : Fin 4 => 1/4) X₄ zero_le_one (fun _ => by norm_num)
    (by simp) (fun i => nrm_le_one (by fin_cases i <;> simp [X₄] <;> norm_num))

lemma μ₄_E (f : (Fin 2 → ℝ) → ℝ) : μ₄.E f =
    (f ![1/4, 1/2] + f ![1/2, 1/4] + f ![1/4, 1/4] + f ![1/2, 1/2]) / 4 := by
  simp only [μ₄, Mean.ensemble, X₄, Fin.sum_univ_four]
  simp
  ring

lemma wlin : lin wA₁ wB₁ wA₂ wB₂ = !![3, 3; -5/2, 5/2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lin, wA₁, wB₁, wA₂, wB₂, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

lemma wcov : covL μ₄ wA₁ wB₁ wA₂ wB₂ = !![171/32, 0; 0, 25/128] := by
  rw [covL_eq, wlin]
  ext i j
  simp only [cov, of_apply, μ₄_E]
  fin_cases i <;> fin_cases j <;>
    simp [mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- Every admissible eigenbasis has top eigenvector `± e₁`. -/
lemma wtop (S : EigSys (covL μ₄ wA₁ wB₁ wA₂ wB₂)) : S.U 0 1 = 0 ∧ S.U 0 0 ^ 2 = 1 := by
  have he : S.U * !![171/32, 0; 0, 25/128] = diagonal S.lam * S.U :=
    (congrArg (S.U * ·) wcov.symm).trans S.eig
  have e00 := congrFun (congrFun he 0) 0
  have e01 := congrFun (congrFun he 0) 1
  have e10 := congrFun (congrFun he 1) 0
  have o00 := congrFun (congrFun S.orth 0) 0
  have o01 := congrFun (congrFun S.orth 0) 1
  have o11 := congrFun (congrFun S.orth 1) 1
  have ha : S.lam 1 ≤ S.lam 0 := S.anti (by decide)
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 o00 o01 o11
  have h01 : S.U 0 1 = 0 := by
    by_contra h
    have l0 : S.lam 0 = 25/128 := by
      have : (S.lam 0 - 25/128) * S.U 0 1 = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · exact absurd h' h
    have u00 : S.U 0 0 = 0 := by rw [l0] at e00; linarith
    have u11 : S.U 1 1 = 0 := by
      rw [u00, zero_mul, zero_add] at o01
      exact (mul_eq_zero.mp o01).resolve_left h
    have u10 : S.U 1 0 ≠ 0 := fun h' => by simp [h', u11] at o11
    have l1 : S.lam 1 = 171/32 := by
      have : (S.lam 1 - 171/32) * S.U 1 0 = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · exact absurd h' u10
    rw [l0, l1] at ha; norm_num at ha
  refine ⟨h01, ?_⟩
  rw [h01] at o00; linarith

lemma wcurv (S : EigSys (covL μ₄ wA₁ wB₁ wA₂ wB₂)) : curv μ₄ S 1 0 = 5645/11236 := by
  obtain ⟨h1, h0⟩ := wtop S
  have t : ∀ v : Fin 2 → ℝ, (S.top 1 *ᵥ v) 0 = S.U 0 0 * v 0 := fun v => by
    simp [EigSys.top, mulVec, dotProduct, Fin.sum_univ_two, h1]
  have c : ∀ x : Fin 2 → ℝ, cubic wA₁ wB₁ wA₂ wB₂ x 0 =
      (x 0 + 2 * x 1) ^ 3 + (2 * x 0 + x 1) ^ 3 + 2 * (3/2 * (x 0 + x 1)) ^ 3 := fun x => by
    simp [cubic, cube, wA₁, wB₁, wA₂, wB₂, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have l : ∀ x : Fin 2 → ℝ, (lin wA₁ wB₁ wA₂ wB₂ *ᵥ x) 0 = 3 * (x 0 + x 1) := fun x => by
    rw [wlin]; simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
  have h4 : S.U 0 0 ^ 4 = 1 := by nlinarith
  have h6 : S.U 0 0 ^ 6 = 1 := by nlinarith
  unfold curv
  simp only [cube, t, c, l]
  have eN : (fun x : Fin 2 → ℝ => S.U 0 0 * ((x 0 + 2 * x 1) ^ 3 + (2 * x 0 + x 1) ^ 3
      + 2 * (3/2 * (x 0 + x 1)) ^ 3) * (S.U 0 0 * (3 * (x 0 + x 1))) ^ 3) =
      fun x => ((x 0 + 2 * x 1) ^ 3 + (2 * x 0 + x 1) ^ 3
      + 2 * (3/2 * (x 0 + x 1)) ^ 3) * (3 * (x 0 + x 1)) ^ 3 := by
    funext x
    linear_combination ((x 0 + 2 * x 1) ^ 3 + (2 * x 0 + x 1) ^ 3
      + 2 * (3/2 * (x 0 + x 1)) ^ 3) * (3 * (x 0 + x 1)) ^ 3 * h4
  have eD : (fun x : Fin 2 → ℝ => (S.U 0 0 * (3 * (x 0 + x 1))) ^ 3 *
      (S.U 0 0 * (3 * (x 0 + x 1))) ^ 3) = fun x => (3 * (x 0 + x 1)) ^ 6 := by
    funext x; linear_combination (3 * (x 0 + x 1)) ^ 6 * h6
  rw [eN, eD, μ₄_E, μ₄_E]
  simp
  norm_num

/-- The moment-only width-1 collapse of the instance, for every eigenbasis choice. -/
lemma wstage (S : EigSys (covL μ₄ wA₁ wB₁ wA₂ wB₂)) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (x : Fin 2 → ℝ) : stage (ridgeA μ₄ S 1 δ) (momB μ₄ S 1 δ) x =
      ![3 * (x 0 + x 1) / (1 + 5645/11236 * (3 * (x 0 + x 1)) ^ 2), 0] := by
  obtain ⟨h1, h0⟩ := wtop S
  set α := scale μ₄ S 1 δ 0 with hα
  have hα0 : 0 < α := scale_pos μ₄ S 1 hδ 0
  have hα2 : α ^ 2 = 5645/11236 := by
    rw [hα, scale, wcurv S, max_eq_left (by linarith), Real.sq_sqrt (by norm_num)]
  have hA : (ridgeA μ₄ S 1 δ *ᵥ x) 0 = α * (S.U 0 0 * (3 * (x 0 + x 1))) := by
    rw [ridgeA, wlin, ← mulVec_mulVec, mulVec_diagonal, ← mulVec_mulVec]
    simp [EigSys.top, mulVec, dotProduct, Fin.sum_univ_two, h1, ← hα]
    left; left; ring
  have hB : ∀ a, momB μ₄ S 1 δ a 0 = S.U 0 a * α⁻¹ := fun a => by
    simp [momB, Matrix.mul_diagonal, EigSys.top, ← hα]
  have hs : ∀ a, stage (ridgeA μ₄ S 1 δ) (momB μ₄ S 1 δ) x a =
      S.U 0 a * α⁻¹ * σ (α * (S.U 0 0 * (3 * (x 0 + x 1)))) := fun a => by
    simp only [stage, sg, mulVec, dotProduct, Fin.sum_univ_one] at hA ⊢
    rw [hB, hA]
  funext a
  rw [hs]
  fin_cases a
  · have hd : 1 + (α * (S.U 0 0 * (3 * (x 0 + x 1)))) ^ 2 =
        1 + 5645/11236 * (3 * (x 0 + x 1)) ^ 2 := by
      rw [mul_pow, mul_pow, hα2, h0]; ring
    simp only [σ, hd]
    have hp : (0:ℝ) < 1 + 5645/11236 * (3 * (x 0 + x 1)) ^ 2 := by positivity
    simp
    field_simp
    linear_combination (x 0 + x 1) * h0
  · simp [h1]

lemma err_sq (G : (Fin 2 → ℝ) → Fin 2 → ℝ) : err μ₄ wA₁ wB₁ wA₂ wB₂ G =
    Real.sqrt (μ₄.E fun x => (comp2 wA₁ wB₁ wA₂ wB₂ x 0 - G x 0) ^ 2 +
      (comp2 wA₁ wB₁ wA₂ wB₂ x 1 - G x 1) ^ 2) := by
  simp [err, l2, dotProduct, Fin.sum_univ_two, sq]

/-- **Beating every naive collapse.** Width-1 closed form: error `≤ 1/6`. Dropping a stage,
linearising `σ` everywhere, or linearising only the inner `σ` (all of width 2) is worse. -/
theorem beats_naive {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    err μ₄ wA₁ wB₁ wA₂ wB₂ (collapse μ₄ wA₁ wB₁ wA₂ wB₂ 1 δ) ≤ 1/6 ∧
    9/10 < err μ₄ wA₁ wB₁ wA₂ wB₂ (stage wA₁ wB₁) ∧
    7/4 < err μ₄ wA₁ wB₁ wA₂ wB₂ (stage wA₂ wB₂) ∧
    8/5 < err μ₄ wA₁ wB₁ wA₂ wB₂ (fun x => lin wA₁ wB₁ wA₂ wB₂ *ᵥ x) ∧
    3/8 < err μ₄ wA₁ wB₁ wA₂ wB₂ (stage (wA₂ * wB₁ * wA₁) wB₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (collapse_le_readout μ₄ wA₁ wB₁ wA₂ wB₂ 1 δ 
      (momB μ₄ (eigSys (covL μ₄ wA₁ wB₁ wA₂ wB₂) (covL_symm μ₄ wA₁ wB₁ wA₂ wB₂)) 1 δ)).trans ?_
    rw [err_sq]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    simp only [collapseA, wstage _ hδ hδ', μ₄_E, wcomp]
    simp [σ]
    norm_num
  · rw [err_sq]
    refine Real.lt_sqrt_of_sq_lt ?_
    simp only [μ₄_E, wcomp]
    simp [σ, stage, sg, wA₁, wB₁, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  · rw [err_sq]
    refine Real.lt_sqrt_of_sq_lt ?_
    simp only [μ₄_E, wcomp]
    simp [σ, stage, sg, wA₂, wB₂, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  · rw [err_sq]
    refine Real.lt_sqrt_of_sq_lt ?_
    simp only [μ₄_E, wcomp, wlin]
    simp [σ, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  · rw [err_sq]
    refine Real.lt_sqrt_of_sq_lt ?_
    simp only [μ₄_E, wcomp]
    simp [σ, stage, sg, wA₁, wB₁, wA₂, wB₂, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num

/-! ## 11. Exact irreducible width-1 gap -/

/-- Uniform probability on `{½e₁, e₁}`. -/
noncomputable def μ₂ : Mean 2 1 :=
  Mean.ensemble (fun _ : Fin 2 => 1/2) ![![1/2, 0], ![1, 0]] zero_le_one (fun _ => by norm_num)
    (by simp) (fun i => nrm_le_one (by fin_cases i <;> simp; norm_num))

lemma μ₂_E (f : (Fin 2 → ℝ) → ℝ) : μ₂.E f = (f ![1/2, 0] + f ![1, 0]) / 2 := by
  simp only [μ₂, Mean.ensemble, Fin.sum_univ_two]
  simp
  ring

lemma wF_half : comp2 wA₁ wB₁ wA₂ wB₂ ![1/2, 0] = ![360/481, -4/17] := by
  rw [wcomp]; funext i; fin_cases i <;> simp [σ] <;> norm_num

lemma wF_one : comp2 wA₁ wB₁ wA₂ wB₂ ![1, 0] = ![360/481, 4/17] := by
  rw [wcomp]; funext i; fin_cases i <;> simp [σ] <;> norm_num

/-- Explicit spectral data of the output second moment. -/
noncomputable def wS₂ : EigSys (cov μ₂ (comp2 wA₁ wB₁ wA₂ wB₂)) where
  U := 1
  lam := ![(360/481) ^ 2, (4/17) ^ 2]
  orth := by simp
  eig := by
    rw [Matrix.one_mul, Matrix.mul_one]
    ext i j
    simp only [cov, of_apply, μ₂_E, wF_half, wF_one]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  anti := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢
    norm_num

/-- **Exact depth-collapse gap.** Over all `Ã ∈ ℝ^{1×2}`, `B̃ ∈ ℝ^{2×1}` the least `L²(μ₂)` error
is exactly `4/17`, and it is attained. -/
theorem width_one_gap :
    IsLeast {e | ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ),
      e = err μ₂ wA₁ wB₁ wA₂ wB₂ (stage A B)} (4/17) := by
  constructor
  · refine ⟨!![Real.sqrt 2, 0], !![360/481 * 3 / Real.sqrt 2; 0], ?_⟩
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have s1 : stage !![Real.sqrt 2, 0] !![360/481 * 3 / Real.sqrt 2; 0] ![1/2, 0] =
        ![360/481, 0] := by
      funext i
      fin_cases i
      · simp [stage, sg, σ, mulVec, dotProduct]
        field_simp; norm_num
      · simp [stage, mulVec, dotProduct]
    have s2 : stage !![Real.sqrt 2, 0] !![360/481 * 3 / Real.sqrt 2; 0] ![1, 0] =
        ![360/481, 0] := by
      funext i
      fin_cases i
      · simp [stage, sg, σ, mulVec, dotProduct, h2]
        field_simp; norm_num
      · simp [stage, mulVec, dotProduct]
    unfold err l2
    rw [μ₂_E]
    beta_reduce
    rw [s1, s2, wF_half, wF_one]
    symm
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    simp [dotProduct, Fin.sum_univ_two]
    norm_num
  · rintro e ⟨A, B, rfl⟩
    have h := tail_le_l2 μ₂ wS₂ (cont_comp2 _ _ _ _) rfl
      (cont_sg (cont_mulVec A continuous_id)) B
    refine le_trans (le_of_eq ?_) h
    simp [EigSys.tail, wS₂, Fin.sum_univ_two]
    rw [Real.sqrt_sq (by norm_num)]

/-! ## 12. No width suffices -/

open Polynomial in
/-- **All-width obstruction.** On every ball of positive radius and for *every* width `k`, no
single stage reproduces the instance. The composition has a pole at `(1 + i)/2` along `e₁`,
whereas real ridge functions of `σ` only have purely imaginary poles. -/
theorem no_exact_collapse {R : ℝ} (hR : 0 < R) (k : ℕ) (A : Matrix (Fin k) (Fin 2) ℝ)
    (B : Matrix (Fin 2) (Fin k) ℝ) :
    ∃ x, nrm x ≤ R ∧ comp2 wA₁ wB₁ wA₂ wB₂ x ≠ stage A B x := by
  by_contra hcon
  push Not at hcon
  let a : Fin k → ℝ := fun j => A j 0
  let b : Fin k → ℝ := fun j => B 1 j
  let fac : Fin k → ℝ[X] := fun j => 1 + C (a j ^ 2) * X ^ 2
  let Q : ℝ[X] := ∏ j, fac j
  let H : ℝ[X] := ∑ j, C (b j * a j) * X * ∏ i ∈ Finset.univ.erase j, fac i
  let P : ℝ[X] := (1 + X ^ 2) * (1 + C 4 * X ^ 2)
  let M : ℝ[X] := C (5/2) * (C 2 * X ^ 3 - X)
  let W : ℝ[X] := M * P * Q - H * (P ^ 2 + M ^ 2)
  have hline : ∀ t ∈ Set.Ioo 0 R, W.IsRoot t := by
    intro t ht
    have hx : nrm ![t, 0] ≤ R := by
      rw [nrm_eq]
      simp only [dotProduct, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
      rw [Real.sqrt_mul_self ht.1.le]; exact ht.2.le
    have h := congrFun (hcon _ hx) 1
    rw [wcomp] at h
    have hr : stage A B ![t, 0] 1 = ∑ j, b j * σ (a j * t) := by
      simp [stage, sg, mulVec, dotProduct, Fin.sum_univ_two, a, b]
    rw [hr] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at h
    have hf : ∀ j, (fac j).eval t = 1 + (a j * t) ^ 2 := fun j => by simp [fac]; ring
    have hH : H.eval t = (∑ j, b j * σ (a j * t)) * Q.eval t := by
      simp only [H, Q, eval_finsetSum, Finset.sum_mul, eval_mul, eval_prod, eval_C, eval_X]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hf j]
      have : (1 + (a j * t) ^ 2) ≠ 0 := by positivity
      unfold σ; field_simp
    have hP : P.eval t = (1 + t ^ 2) * (1 + 4 * t ^ 2) := by simp [P]
    have hM : M.eval t = 5/2 * (2 * t ^ 3 - t) := by simp [M]
    have hP0 : (0:ℝ) < (1 + t ^ 2) * (1 + 4 * t ^ 2) := by positivity
    have hy : 5/2 * (σ t - σ (2 * t)) = M.eval t / P.eval t := by
      rw [hP, hM]
      have h1 : (1 + t ^ 2) ≠ 0 := by positivity
      have h2 : (1 + 4 * t ^ 2) ≠ 0 := by positivity
      have h3 : (1 + (2 * t) ^ 2) ≠ 0 := by positivity
      unfold σ; field_simp; ring
    have hF : σ (5/2 * (σ t - σ (2 * t))) * (P.eval t ^ 2 + M.eval t ^ 2) =
        M.eval t * P.eval t := by
      have hp : 0 < P.eval t := by rw [hP]; exact hP0
      rw [hy]
      have : P.eval t ^ 2 + M.eval t ^ 2 ≠ 0 := by positivity
      unfold σ; field_simp
    rw [IsRoot.def]
    simp only [W, eval_sub, eval_mul, eval_add, eval_pow]
    rw [hH, ← h]
    linear_combination (-(Q.eval t)) * hF
  have hW : W = 0 := Polynomial.eq_zero_of_infinite_isRoot W
    ((Set.Ioo_infinite hR).mono hline)
  let z : ℂ := (1 + Complex.I) / 2
  have hz2 : z ^ 2 = Complex.I / 2 := by
    simp only [z]; linear_combination (1/4 : ℂ) * Complex.I_sq
  have hz3 : z ^ 3 = z * (Complex.I / 2) := by rw [pow_succ, hz2]; ring
  have hPz : aeval z P = 5 / 2 * Complex.I := by
    simp only [P, map_mul, map_add, map_one, map_pow, aeval_X, aeval_C, hz2]
    simp
    linear_combination Complex.I_sq
  have hMz : aeval z M = -5 / 2 := by
    simp only [M, map_mul, map_sub, map_pow, aeval_X, aeval_C, hz3]
    simp only [z]
    simp
    linear_combination (5/4 : ℂ) * Complex.I_sq
  have h0 : aeval z W = 0 := by rw [hW, map_zero]
  have hQ : aeval z Q = 0 := by
    simp only [W, map_sub, map_mul, map_add, map_pow, hPz, hMz] at h0
    have h1 : (5 / 2 * Complex.I) ^ 2 + (-5 / 2 : ℂ) ^ 2 = 0 := by
      linear_combination (25/4 : ℂ) * Complex.I_sq
    rw [h1, mul_zero, sub_zero] at h0
    refine (mul_eq_zero.mp h0).resolve_left ?_
    simp [Complex.I_ne_zero]
  simp only [Q, map_prod] at hQ
  obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hQ
  simp only [fac, map_add, map_one, map_mul, map_pow, aeval_X, aeval_C, hz2] at hj
  have hre := congrArg Complex.re hj
  simp [← Complex.ofReal_pow] at hre

/-- Integrated form: under any faithful `μ` (full support on the ball) every width-`k` map has
strictly positive error. -/
theorem err_pos_of_faithful {R : ℝ} (hR : 0 < R) (m : Mean 2 R)
    (hm : ∀ f : (Fin 2 → ℝ) → ℝ, Continuous f → (∀ x, 0 ≤ f x) → m.E f = 0 →
      ∀ x, nrm x ≤ R → f x = 0)
    (k : ℕ) (A : Matrix (Fin k) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin k) ℝ) :
    0 < err m wA₁ wB₁ wA₂ wB₂ (stage A B) := by
  have c : Continuous fun x => comp2 wA₁ wB₁ wA₂ wB₂ x - stage A B x :=
    (cont_comp2 _ _ _ _).sub (cont_stage A B)
  refine Real.sqrt_pos.mpr (lt_of_le_of_ne (E_dot_nonneg m c) fun h => ?_)
  obtain ⟨x, hx, hne⟩ := no_exact_collapse hR k A B
  have h0 := hm _ (cont_dot c c) (fun _ => dot_self_nonneg _) h.symm x hx
  exact hne (sub_eq_zero.mp (dotProduct_self_eq_zero.mp h0))

end Witness

/-! ## 13. Radius-free guarantees: a finite dictionary with exact least-squares selection

The Taylor construction of section 5 is only accurate for small `R`. Here the rows of `Ã` are
chosen from a finite explicit dictionary, by comparing closed-form least-squares errors. -/

section Global

/-- Features `σ(Ax)`. -/
noncomputable def feat (A : Matrix (Fin k) (Fin n) ℝ) (x : Fin n → ℝ) : Fin k → ℝ := sg (A *ᵥ x)

lemma cont_feat (A : Matrix (Fin k) (Fin n) ℝ) : Continuous (feat A) :=
  cont_sg (cont_mulVec A continuous_id)

/-- Closed-form least-squares error of the input matrix `A`. -/
noncomputable def fitErr (m : Mean n R) (F : (Fin n → ℝ) → Fin r → ℝ)
    (A : Matrix (Fin k) (Fin n) ℝ) : ℝ := l2 m fun x => F x - lsqB m F (feat A) *ᵥ feat A x

/-- `fitErr² = 𝔼‖F‖² - 𝔼‖B̃ψ‖²`: no optimisation is involved in evaluating a candidate. -/
theorem fitErr_sq (m : Mean n R) {F : (Fin n → ℝ) → Fin r → ℝ} (hF : Continuous F)
    (A : Matrix (Fin k) (Fin n) ℝ) :
    fitErr m F A ^ 2 = l2 m F ^ 2 - l2 m (fun x => lsqB m F (feat A) *ᵥ feat A x) ^ 2 := by
  have h := lsqB_pythagoras m hF (cont_feat A) 0
  simp only [zero_mulVec, sub_zero] at h
  unfold fitErr; linarith

/-- Second-order moment fit of a scale. If `f = β σ(α s)` then `f (1 + α² s²) = β α s`; the linear
least-squares solution of this identity in `(α², βα)` is this ratio of moments. -/
noncomputable def ratScale (m : Mean n R) (f s : (Fin n → ℝ) → ℝ) : ℝ :=
  ((m.E fun x => f x * s x) * (m.E fun x => f x * s x ^ 3) -
      (m.E fun x => s x ^ 2) * m.E fun x => f x ^ 2 * s x ^ 2) /
    ((m.E fun x => s x ^ 2) * (m.E fun x => f x ^ 2 * s x ^ 4) - (m.E fun x => f x * s x ^ 3) ^ 2)

/-- The moment fit recovers the scale of a ridge function exactly, at every radius. -/
theorem ratScale_exact (m : Mean n R) {s : (Fin n → ℝ) → ℝ} (hs : Continuous s) (α β : ℝ)
    (hdet : (m.E fun x => s x ^ 2) * (m.E fun x => (β * σ (α * s x)) ^ 2 * s x ^ 4) -
      (m.E fun x => β * σ (α * s x) * s x ^ 3) ^ 2 ≠ 0) :
    ratScale m (fun x => β * σ (α * s x)) s = α ^ 2 := by
  set f : (Fin n → ℝ) → ℝ := fun x => β * σ (α * s x) with hf
  have cf : Continuous f := continuous_const.mul (cont_σ.comp (continuous_const.mul hs))
  have key : ∀ x, f x + α ^ 2 * (f x * s x ^ 2) = β * α * s x := fun x => by
    have : (1 + (α * s x) ^ 2) ≠ 0 := by positivity
    simp only [hf, σ]; field_simp
  have cfs : Continuous fun x => f x * s x := cf.mul hs
  have cfs3 : Continuous fun x => f x * s x ^ 3 := cf.mul (hs.pow 3)
  have cs2 : Continuous fun x => s x ^ 2 := hs.pow 2
  have cf2 : Continuous fun x => f x ^ 2 * s x ^ 2 := (cf.pow 2).mul (hs.pow 2)
  have cf4 : Continuous fun x => f x ^ 2 * s x ^ 4 := (cf.pow 2).mul (hs.pow 4)
  have e1 : (m.E fun x => f x * s x) + α ^ 2 * (m.E fun x => f x * s x ^ 3) =
      β * α * m.E fun x => s x ^ 2 := by
    rw [← m.smul _ cfs3, ← m.smul _ cs2, ← m.add cfs (cscal _ cfs3)]
    congr 1; funext x; linear_combination (s x) * key x
  have e2 : (m.E fun x => f x ^ 2 * s x ^ 2) + α ^ 2 * (m.E fun x => f x ^ 2 * s x ^ 4) =
      β * α * m.E fun x => f x * s x ^ 3 := by
    rw [← m.smul _ cf4, ← m.smul _ cfs3, ← m.add cf2 (cscal _ cf4)]
    congr 1; funext x; linear_combination (f x * s x ^ 2) * key x
  unfold ratScale
  rw [div_eq_iff hdet]
  linear_combination (m.E fun x => f x * s x ^ 3) * e1 - (m.E fun x => s x ^ 2) * e2

variable (m : Mean n R) (A₁ : Matrix (Fin p) (Fin n) ℝ) (B₁ : Matrix (Fin n) (Fin p) ℝ)
  (A₂ : Matrix (Fin p) (Fin n) ℝ) (B₂ : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) (δ : ℝ) (N : ℕ)

/-- `j`-th principal output component `⟨uⱼ, F⟩`, `uⱼ` an eigenvector of `𝔼[F Fᵀ]`. -/
noncomputable def princ (j : Fin k) (x : Fin n → ℝ) : ℝ :=
  ((eigSys (cov m (comp2 A₁ B₁ A₂ B₂)) (cov_symm m _)).top k *ᵥ comp2 A₁ B₁ A₂ B₂ x) j

/-- Regression direction `𝔼[xxᵀ]⁺ 𝔼[fⱼ x]` of a principal component. -/
noncomputable def regDir (j : Fin k) : Fin n → ℝ :=
  (eigSys (cov m fun x => x) (cov_symm m _)).pinv *ᵥ
    fun i => m.E fun x => princ m A₁ B₁ A₂ B₂ k j x * x i

/-- Rational-fit rows: regression direction times the moment-fitted scale. -/
noncomputable def ratA : Matrix (Fin k) (Fin n) ℝ := Matrix.of fun j =>
  Real.sqrt (max (ratScale m (princ m A₁ B₁ A₂ B₂ k j) fun x => regDir m A₁ B₁ A₂ B₂ k j ⬝ᵥ x) δ) •
    regDir m A₁ B₁ A₂ B₂ k j

/-- Dyadic grid rows with entries in `[-2^N, 2^N]`, spacing `2^{-N}`. -/
noncomputable def gridRow (g : Fin n → Fin (2 * 4 ^ N + 1)) : Fin n → ℝ :=
  fun i => ((g i : ℕ) - (4:ℝ) ^ N) / 2 ^ N

/-- Index set of the dictionary: rows of `A₁`, `A₂B₁A₁`, `A₂`, Taylor rows, rational-fit rows,
grid rows. -/
abbrev Idx (n p k N : ℕ) : Type :=
  ((Fin p ⊕ Fin p) ⊕ Fin p) ⊕ ((Fin k ⊕ Fin k) ⊕ (Fin n → Fin (2 * 4 ^ N + 1)))

/-- The dictionary of candidate ridge directions. -/
noncomputable def dict : Idx n p k N → Fin n → ℝ :=
  Sum.elim (Sum.elim (Sum.elim A₁ (A₂ * B₁ * A₁)) A₂)
    (Sum.elim (Sum.elim (collapseA m A₁ B₁ A₂ B₂ k δ) (ratA m A₁ B₁ A₂ B₂ k δ)) (gridRow N))

/-- Input matrix built from `k` dictionary rows. -/
noncomputable def dictA (c : Fin k → Idx n p k N) : Matrix (Fin k) (Fin n) ℝ :=
  Matrix.of fun j => dict m A₁ B₁ A₂ B₂ k δ N (c j)

instance : Nonempty (Fin k → Idx n p k N) := ⟨fun _ => Sum.inr (Sum.inr fun _ => 0)⟩

/-- The selected rows: least closed-form error over the finite dictionary. -/
noncomputable def globalA : Matrix (Fin k) (Fin n) ℝ :=
  dictA m A₁ B₁ A₂ B₂ k δ N (Finite.exists_min fun c =>
    fitErr m (comp2 A₁ B₁ A₂ B₂) (dictA m A₁ B₁ A₂ B₂ k δ N c)).choose

/-- Its least-squares readout. -/
noncomputable def globalB : Matrix (Fin n) (Fin k) ℝ :=
  lsqB m (comp2 A₁ B₁ A₂ B₂) (feat (globalA m A₁ B₁ A₂ B₂ k δ N))

/-- The radius-free collapsed map. -/
noncomputable def globalG : (Fin n → ℝ) → Fin n → ℝ :=
  stage (globalA m A₁ B₁ A₂ B₂ k δ N) (globalB m A₁ B₁ A₂ B₂ k δ N)

/-- Selection guarantee: no worse than any dictionary input matrix with any readout. -/
theorem global_le_dict (c : Fin k → Idx n p k N) (B : Matrix (Fin n) (Fin k) ℝ) :
    err m A₁ B₁ A₂ B₂ (globalG m A₁ B₁ A₂ B₂ k δ N) ≤
      err m A₁ B₁ A₂ B₂ (stage (dictA m A₁ B₁ A₂ B₂ k δ N c) B) :=
  ((Finite.exists_min fun c =>
    fitErr m (comp2 A₁ B₁ A₂ B₂) (dictA m A₁ B₁ A₂ B₂ k δ N c)).choose_spec c).trans
    (lsqB_le m (cont_comp2 _ _ _ _) (cont_feat _) B)

/-- The Taylor collapse is in the dictionary, so its bounds carry over. -/
theorem global_le_collapse : err m A₁ B₁ A₂ B₂ (globalG m A₁ B₁ A₂ B₂ k δ N) ≤
    err m A₁ B₁ A₂ B₂ (collapse m A₁ B₁ A₂ B₂ k δ) :=
  global_le_dict m A₁ B₁ A₂ B₂ k δ N (fun j => Sum.inr (Sum.inl (Sum.inl j))) _

theorem global_le_ratA (B : Matrix (Fin n) (Fin k) ℝ) :
    err m A₁ B₁ A₂ B₂ (globalG m A₁ B₁ A₂ B₂ k δ N) ≤
      err m A₁ B₁ A₂ B₂ (stage (ratA m A₁ B₁ A₂ B₂ k δ) B) :=
  global_le_dict m A₁ B₁ A₂ B₂ k δ N (fun j => Sum.inr (Sum.inl (Sum.inr j))) _

/-- **For every instance** with `k = p`, the collapse is no worse than dropping either stage or
linearising the inner `σ`. -/
theorem global_le_naive :
    err m A₁ B₁ A₂ B₂ (globalG m A₁ B₁ A₂ B₂ p δ N) ≤ err m A₁ B₁ A₂ B₂ (stage A₁ B₁) ∧
    err m A₁ B₁ A₂ B₂ (globalG m A₁ B₁ A₂ B₂ p δ N) ≤ err m A₁ B₁ A₂ B₂ (stage A₂ B₂) ∧
    err m A₁ B₁ A₂ B₂ (globalG m A₁ B₁ A₂ B₂ p δ N) ≤
      err m A₁ B₁ A₂ B₂ (stage (A₂ * B₁ * A₁) B₂) :=
  ⟨global_le_dict m A₁ B₁ A₂ B₂ p δ N (fun j => Sum.inl (Sum.inl (Sum.inl j))) _,
    global_le_dict m A₁ B₁ A₂ B₂ p δ N (fun j => Sum.inl (Sum.inr j)) _,
    global_le_dict m A₁ B₁ A₂ B₂ p δ N (fun j => Sum.inl (Sum.inl (Sum.inr j))) _⟩

/-! ### Certificate: upper and lower bounds that hold at every radius -/

lemma top_diag {K : Matrix (Fin n) (Fin n) ℝ} (S : EigSys K) (k : ℕ) :
    (S.top k * (S.top k)ᵀ) * S.top k = S.top k := by
  rw [S.top_mul_transpose]
  ext i j
  rw [Matrix.diagonal_mul]
  by_cases hi : i.1 < n <;> simp [EigSys.top, hi]

/-- Splitting a target into its discarded output energy and the fit of the kept components. -/
lemma split_bound {f : (Fin n → ℝ) → Fin n → ℝ} (hf : Continuous f)
    (S : EigSys (cov m f)) {g : (Fin n → ℝ) → Fin k → ℝ} (hg : Continuous g) :
    l2 m (fun x => f x - (S.top k)ᵀ *ᵥ g x) ^ 2 ≤
      S.tail k ^ 2 + l2 m (fun x => S.top k *ᵥ f x - g x) ^ 2 := by
  set V := S.top k with hV
  have c1 : Continuous fun x => f x - Vᵀ *ᵥ (V *ᵥ f x) :=
    vsub hf (cont_mulVec _ (cont_mulVec _ hf))
  have c2 : Continuous fun x => V *ᵥ f x - g x := vsub (cont_mulVec _ hf) hg
  have c3 : Continuous fun x => f x - Vᵀ *ᵥ g x := vsub hf (cont_mulVec _ hg)
  rw [← l2_residual m S hf rfl k, l2_sq m c1, l2_sq m c2, l2_sq m c3,
    ← m.add (cont_dot c1 c1) (cont_dot c2 c2)]
  refine m.mono (cont_dot c3 c3) (cadd (cont_dot c1 c1) (cont_dot c2 c2)) fun x _ => ?_
  set y := f x
  set a := V *ᵥ y - g x with ha
  set z := y - Vᵀ *ᵥ (V *ᵥ y) with hz
  have e : y - Vᵀ *ᵥ g x = z - (-1 : ℝ) • (Vᵀ *ᵥ a) := by
    rw [ha, hz, mulVec_sub]; simp
  have hVz : V *ᵥ z = 0 := by
    rw [hz, mulVec_sub, mulVec_mulVec, mulVec_mulVec, top_diag, sub_self]
  have h0 : z ⬝ᵥ (Vᵀ *ᵥ a) = 0 := by
    rw [dot_mulVec_t, transpose_transpose, hVz, zero_dotProduct]
  have h1 : (Vᵀ *ᵥ a) ⬝ᵥ (Vᵀ *ᵥ a) ≤ a ⬝ᵥ a := by
    rw [← nrm_sq, ← nrm_sq]
    exact pow_le_pow_left₀ (nrm_nonneg _) (S.nrm_topT k a) 2
  change (y - Vᵀ *ᵥ g x) ⬝ᵥ (y - Vᵀ *ᵥ g x) ≤ z ⬝ᵥ z + a ⬝ᵥ a
  rw [e, dot_expand, h0]
  linarith

/-- **Radius-free upper bound.** The squared error is at most the discarded output energy plus the
scalar ridge-fit errors of the kept principal components; any scalar readouts `β` may be used. -/
theorem global_certificate (β : Fin k → ℝ) :
    err m A₁ B₁ A₂ B₂ (globalG m A₁ B₁ A₂ B₂ k δ N) ^ 2 ≤ outTail m A₁ B₁ A₂ B₂ k ^ 2 +
      ∑ j, m.E fun x => (princ m A₁ B₁ A₂ B₂ k j x -
        β j * σ ((ratA m A₁ B₁ A₂ B₂ k δ *ᵥ x) j)) ^ 2 := by
  set S := eigSys (cov m (comp2 A₁ B₁ A₂ B₂)) (cov_symm m _) with hS
  set A := ratA m A₁ B₁ A₂ B₂ k δ
  let g : (Fin n → ℝ) → Fin k → ℝ := fun x j => β j * σ ((A *ᵥ x) j)
  have cA := cont_mulVec A (continuous_id (X := Fin n → ℝ))
  have cg : Continuous g := continuous_pi fun j => cscal _ (cont_σ.comp (cap cA j))
  have cF := cont_comp2 A₁ B₁ A₂ B₂
  have h1 := global_le_ratA m A₁ B₁ A₂ B₂ k δ N ((S.top k)ᵀ * diagonal β)
  have e : (fun x => comp2 A₁ B₁ A₂ B₂ x - stage A ((S.top k)ᵀ * diagonal β) x) =
      fun x => comp2 A₁ B₁ A₂ B₂ x - (S.top k)ᵀ *ᵥ g x := by
    funext x
    unfold stage
    rw [← mulVec_mulVec]
    congr 2
    funext j; rw [mulVec_diagonal]; rfl
  have h2 := split_bound m k cF S cg
  have h3 : l2 m (fun x => S.top k *ᵥ comp2 A₁ B₁ A₂ B₂ x - g x) ^ 2 =
      ∑ j, m.E fun x => (princ m A₁ B₁ A₂ B₂ k j x - β j * σ ((A *ᵥ x) j)) ^ 2 := by
    have c := vsub (cont_mulVec (S.top k) cF) cg
    rw [l2_sq m c]
    simp only [dotProduct]
    rw [m.sum _ fun j => cmul (cap c j) (cap c j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; funext x
    simp only [Pi.sub_apply, princ, g, ← hS]; ring
  have h4 := pow_le_pow_left₀ (l2_nonneg m _) h1 2
  unfold err at h4 ⊢
  rw [e] at h4
  rw [← h3]
  exact h4.trans h2

/-- **Suboptimality at every radius**: against any width-`k` competitor the squared excess error is
at most the total scalar ridge-fit error. -/
theorem global_suboptimality (β : Fin k → ℝ) (A : Matrix (Fin k) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin k) ℝ) :
    err m A₁ B₁ A₂ B₂ (globalG m A₁ B₁ A₂ B₂ k δ N) ^ 2 ≤ err m A₁ B₁ A₂ B₂ (stage A B) ^ 2 +
      ∑ j, m.E fun x => (princ m A₁ B₁ A₂ B₂ k j x -
        β j * σ ((ratA m A₁ B₁ A₂ B₂ k δ *ᵥ x) j)) ^ 2 := by
  have h1 := global_certificate m A₁ B₁ A₂ B₂ k δ N β
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (single_stage_lower m A₁ B₁ A₂ B₂ k A B) 2
  have h3 : outTail m A₁ B₁ A₂ B₂ k ^ 2 ≤ err m A₁ B₁ A₂ B₂ (stage A B) ^ 2 := h2
  linarith

lemma abs_σ_le_half (t : ℝ) : |σ t| ≤ 1/2 := by
  have ht : (0:ℝ) < 1 + t ^ 2 := by positivity
  unfold σ
  rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
  nlinarith [sq_nonneg (|t| - 1), sq_abs t]

lemma nrm_le_sqrt {v : Fin k → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |v i| ≤ c) :
    nrm v ≤ Real.sqrt k * c := by
  rw [nrm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
  calc v ⬝ᵥ v ≤ ∑ _i : Fin k, c ^ 2 := Finset.sum_le_sum fun i _ => by
        have := pow_le_pow_left₀ (abs_nonneg _) (h i) 2
        rw [sq_abs] at this; nlinarith
    _ = k * c ^ 2 := by simp

/-- **Radius-free cap**: the error never exceeds `b₂ √p / 2`, whatever `R`, `A₁`, `B₁`, `A₂`. -/
theorem global_cap :
    err m A₁ B₁ A₂ B₂ (globalG m A₁ B₁ A₂ B₂ k δ N) ≤ opn B₂ * (Real.sqrt p * (1/2)) := by
  refine (global_le_ratA m A₁ B₁ A₂ B₂ k δ N 0).trans ?_
  have hb := opn_nonneg B₂
  refine l2_bound m (vsub (cont_comp2 _ _ _ _) (cont_stage _ _)) (by positivity) fun x _ => ?_
  have : stage (ratA m A₁ B₁ A₂ B₂ k δ) (0 : Matrix (Fin n) (Fin k) ℝ) x = 0 := by
    simp [stage]
  rw [this, sub_zero]
  exact (nrm_mulVec B₂ _).trans (mul_le_mul_of_nonneg_left
    (nrm_le_sqrt _ (by norm_num) fun i => abs_σ_le_half _) hb)

/-! ### Convergence to the true optimum at every radius -/

lemma exists_grid (a : ℝ) (ha : |a| ≤ 2 ^ N) :
    ∃ g : Fin (2 * 4 ^ N + 1), |((g : ℕ) - (4:ℝ) ^ N) / 2 ^ N - a| ≤ 1 / 2 ^ N := by
  have h2 : (0:ℝ) < 2 ^ N := by positivity
  have h4 : (4:ℝ) ^ N = 2 ^ N * 2 ^ N := by rw [← mul_pow]; norm_num
  obtain ⟨h1, h3⟩ := abs_le.mp ha
  have hy0 : 0 ≤ (a + 2 ^ N) * 2 ^ N := mul_nonneg (by linarith) h2.le
  have hy1 : (a + 2 ^ N) * 2 ^ N ≤ 2 * 4 ^ N := by rw [h4]; nlinarith
  have hfl : ⌊(a + 2 ^ N) * 2 ^ N⌋₊ < 2 * 4 ^ N + 1 := by
    have : ⌊(a + 2 ^ N) * 2 ^ N⌋₊ ≤ 2 * 4 ^ N := by
      refine Nat.floor_le_of_le ?_
      push_cast; exact hy1
    omega
  refine ⟨⟨_, hfl⟩, ?_⟩
  have f1 := Nat.floor_le hy0
  have f2 := Nat.lt_floor_add_one ((a + 2 ^ N) * 2 ^ N)
  set q := (⌊(a + 2 ^ N) * 2 ^ N⌋₊ : ℝ)
  have e : (q - 4 ^ N) / 2 ^ N - a = (q - (a + 2 ^ N) * 2 ^ N) / 2 ^ N := by
    rw [h4]; field_simp; ring
  change |(q - 4 ^ N) / 2 ^ N - a| ≤ _
  rw [e, abs_div, abs_of_pos h2]
  gcongr
  rw [abs_le]; constructor <;> linarith

/-- **Near-optimality at every radius.** Against any competitor with entries of `A` in
`[-2^N, 2^N]`, the excess error is at most `‖B‖ √k √n R 2^{-N}`. -/
theorem global_near_optimal (A : Matrix (Fin k) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ)
    (hA : ∀ i j, |A i j| ≤ 2 ^ N) :
    err m A₁ B₁ A₂ B₂ (globalG m A₁ B₁ A₂ B₂ k δ N) ≤ err m A₁ B₁ A₂ B₂ (stage A B) +
      opn B * (Real.sqrt k * (Real.sqrt n * R)) / 2 ^ N := by
  have hR := m.hR
  choose g hg using fun i j => exists_grid N (A i j) (hA i j)
  let A' := dictA m A₁ B₁ A₂ B₂ k δ N fun j => Sum.inr (Sum.inr (g j))
  have hA' : ∀ i j, |A' i j - A i j| ≤ 1 / 2 ^ N := hg
  refine (global_le_dict m A₁ B₁ A₂ B₂ k δ N (fun j => Sum.inr (Sum.inr (g j))) B).trans ?_
  change err m A₁ B₁ A₂ B₂ (stage A' B) ≤ _
  have c1 := vsub (cont_comp2 A₁ B₁ A₂ B₂) (cont_stage A B)
  have c2 := vsub (cont_stage A B) (cont_stage A' B)
  have h := l2_add m c1 c2
  have e : (fun x => (comp2 A₁ B₁ A₂ B₂ x - stage A B x) + (stage A B x - stage A' B x)) =
      fun x => comp2 A₁ B₁ A₂ B₂ x - stage A' B x := by
    funext x; rw [sub_add_sub_cancel]
  rw [e] at h
  refine h.trans (add_le_add le_rfl ?_)
  have hb := opn_nonneg B
  have hs : (0:ℝ) < 2 ^ N := by positivity
  refine l2_bound m c2 (by positivity) fun x hx => ?_
  have e2 : stage A B x - stage A' B x = B *ᵥ (sg (A *ᵥ x) - sg (A' *ᵥ x)) := by
    simp only [stage, mulVec_sub]
  rw [e2, mul_div_assoc]
  refine (nrm_mulVec _ _).trans (mul_le_mul_of_nonneg_left ?_ hb)
  rw [mul_div_assoc]
  refine nrm_le_sqrt _ (by positivity) fun i => ?_
  refine (abs_σ_sub _ _).trans ?_
  have e3 : (A *ᵥ x) i - (A' *ᵥ x) i = ∑ j, (A i j - A' i j) * x j := by
    simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, sub_mul]
  have h1 : ∑ j, |x j| ≤ Real.sqrt n * nrm x := by
    have := dot_le (fun _ : Fin n => (1:ℝ)) fun j => |x j|
    have e4 : nrm (fun _ : Fin n => (1:ℝ)) = Real.sqrt n := by
      rw [nrm_eq]; simp [dotProduct]
    have e5 : nrm (fun j => |x j|) ≤ nrm x := nrm_le_of_abs fun j => by simp
    rw [e4] at this
    calc ∑ j, |x j| = (fun _ : Fin n => (1:ℝ)) ⬝ᵥ fun j => |x j| := by simp [dotProduct]
      _ ≤ _ := this.trans (mul_le_mul_of_nonneg_left e5 (Real.sqrt_nonneg _))
  rw [e3]
  calc |∑ j, (A i j - A' i j) * x j| ≤ ∑ j, 1 / 2 ^ N * |x j| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul, abs_sub_comm]
        exact mul_le_mul_of_nonneg_right (hA' i j) (abs_nonneg _)
    _ = 1 / 2 ^ N * ∑ j, |x j| := by rw [Finset.mul_sum]
    _ ≤ 1 / 2 ^ N * (Real.sqrt n * R) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- Set of errors achievable by width-`k` single stages. -/
def errSet : Set ℝ :=
  {e | ∃ (A : Matrix (Fin k) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ),
    e = err m A₁ B₁ A₂ B₂ (stage A B)}

/-- **The closed form attains the optimal width-`k` error in the limit, at every radius.** -/
theorem global_tendsto_optimal : Filter.Tendsto
    (fun N => err m A₁ B₁ A₂ B₂ (globalG m A₁ B₁ A₂ B₂ k δ N)) Filter.atTop
    (nhds (sInf (errSet m A₁ B₁ A₂ B₂ k))) := by
  have hbdd : BddBelow (errSet m A₁ B₁ A₂ B₂ k) :=
    ⟨0, by rintro _ ⟨A, B, rfl⟩; exact l2_nonneg m _⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hne : (errSet m A₁ B₁ A₂ B₂ k).Nonempty := ⟨_, 0, 0, rfl⟩
  obtain ⟨_, ⟨A, B, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne
    (lt_add_of_pos_right (sInf (errSet m A₁ B₁ A₂ B₂ k)) (half_pos hε))
  set C := opn B * (Real.sqrt k * (Real.sqrt n * R)) with hC
  have hC0 : 0 ≤ C := by
    have := opn_nonneg B; have := m.hR; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ i j, |A i j| ≤ M := by
    obtain ⟨M, hM⟩ := exists_nat_ge (∑ i, ∑ j, |A i j|)
    refine ⟨M, fun i j => le_trans ?_ hM⟩
    refine le_trans (Finset.single_le_sum (f := fun j => |A i j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)) ?_
    exact Finset.single_le_sum (f := fun i => ∑ j, |A i j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  obtain ⟨L, hL⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨max M L, fun N hN => ?_⟩
  have hNM : (N:ℝ) ≤ 2 ^ N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
  have hMN : (M:ℝ) ≤ N := by exact_mod_cast (le_max_left _ _).trans hN
  have hLN : (L:ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
  have h1 := global_near_optimal m A₁ B₁ A₂ B₂ k δ N A B fun i j => (hM i j).trans (by linarith)
  have h2 : C / 2 ^ N < ε / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have : 2 * C / ε < 2 ^ N := by linarith
    rw [div_lt_iff₀ hε] at this
    linarith
  have h3 : sInf (errSet m A₁ B₁ A₂ B₂ k) ≤ err m A₁ B₁ A₂ B₂ (globalG m A₁ B₁ A₂ B₂ k δ N) :=
    csInf_le hbdd ⟨_, _, rfl⟩
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

end Global

/-! ## 14. An explicit positive gap for every width -/

section Gap

open Polynomial

/-- Second output of the instance along `e₁`. -/
noncomputable def axisF (t : ℝ) : ℝ := σ (5/2 * (σ t - σ (2 * t)))

/-- Numerator of `axisF t / t` in the variable `s = t²`. -/
noncomputable def numP : ℝ[X] := C (5/2) * (C 2 * X - 1) * ((1 + X) * (1 + C 4 * X))

/-- Denominator of `axisF t / t` in the variable `s = t²`. -/
noncomputable def denP : ℝ[X] := ((1 + X) * (1 + C 4 * X)) ^ 2 + C (25/4) * X * (C 2 * X - 1) ^ 2

/-- The non-real pole `s = i/2`. -/
noncomputable def zc : ℂ := Complex.I / 2

lemma denP_eval (s : ℝ) :
    denP.eval s = ((1 + s) * (1 + 4 * s)) ^ 2 + 25/4 * s * (2 * s - 1) ^ 2 := by simp [denP]

lemma numP_eval (s : ℝ) : numP.eval s = 5/2 * (2 * s - 1) * ((1 + s) * (1 + 4 * s)) := by
  simp [numP]

lemma denP_pos {s : ℝ} (hs : 0 ≤ s) : 0 < denP.eval s := by rw [denP_eval]; positivity

lemma axisF_eq (t : ℝ) : axisF t * denP.eval (t ^ 2) = t * numP.eval (t ^ 2) := by
  have h1 : (1 + t ^ 2) ≠ 0 := by positivity
  have h2 : (1 + 4 * t ^ 2) ≠ 0 := by positivity
  have h3 : (1 + (2 * t) ^ 2) ≠ 0 := by positivity
  set P := (1 + t ^ 2) * (1 + 4 * t ^ 2) with hP
  have hP0 : P ≠ 0 := mul_ne_zero h1 h2
  set M := 5/2 * (t * (2 * t ^ 2 - 1)) with hM
  have hy : 5/2 * (σ t - σ (2 * t)) = M / P := by
    rw [hM, hP]; unfold σ; field_simp; ring
  have hd : denP.eval (t ^ 2) = P ^ 2 + M ^ 2 := by rw [denP_eval, hM, hP]; ring
  have hn : t * numP.eval (t ^ 2) = M * P := by rw [numP_eval, hM, hP]; ring
  have hpos : P ^ 2 + M ^ 2 ≠ 0 := by positivity
  rw [hd, hn, axisF, hy]
  unfold σ; field_simp

lemma aeval_denP : aeval zc denP = 0 := by
  simp only [denP, zc, map_mul, map_add, map_sub, map_one, map_pow, aeval_X, aeval_C]
  simp
  linear_combination (1 + 65/8 * Complex.I + Complex.I ^ 2) * Complex.I_sq

lemma norm_aeval_numP : 8 ≤ ‖aeval zc numP‖ := by
  have h : aeval zc numP = -(25/4) - (25/4) * Complex.I := by
    simp only [numP, zc, map_mul, map_add, map_sub, map_one, aeval_X, aeval_C]
    simp
    linear_combination (15/4 + 5/2 * Complex.I) * Complex.I_sq
  have h2 : ‖aeval zc numP‖ ^ 2 = 625/8 := by
    rw [h, Complex.sq_norm, Complex.normSq_apply]
    simp; norm_num
  nlinarith [norm_nonneg (aeval zc numP)]

lemma natDegree_denP : denP.natDegree ≤ 4 := by unfold denP; compute_degree
lemma natDegree_numP : numP.natDegree ≤ 3 := by unfold numP; compute_degree

/-- Interpolation weight of node `i`. -/
noncomputable def lagW {N : ℕ} (t : Fin N → ℝ) (i : Fin N) : ℝ :=
  denP.eval (t i ^ 2) / t i *
    ‖aeval zc (Lagrange.basis Finset.univ (fun j => t j ^ 2) i)‖

lemma lagW_nonneg {N : ℕ} {t : Fin N → ℝ} (h0 : ∀ i, 0 < t i) (i : Fin N) : 0 ≤ lagW t i :=
  mul_nonneg (div_nonneg (denP_pos (sq_nonneg _)).le (h0 i).le) (norm_nonneg _)

/-- One-dimensional core: any sum of `k` ridges misses `axisF` on `k + 4` nodes. -/
theorem axis_gap {k : ℕ} (α β : Fin k → ℝ) {t : Fin (k + 4) → ℝ} (h0 : ∀ i, 0 < t i)
    (h1 : ∀ i, t i ≤ 1) (hinj : Function.Injective t) :
    8 * (1 / Real.sqrt 5) ^ k ≤
      ∑ i, lagW t i * |(∑ j, β j * σ (α j * t i)) - axisF (t i)| := by
  let w : Fin k → ℝ := fun j => (1 + α j ^ 2)⁻¹
  have hw : ∀ j, 0 < w j := fun j => by positivity
  let fac : Fin k → ℝ[X] := fun j => C (w j) * (1 + C (α j ^ 2) * X)
  let D : ℝ[X] := ∏ j, fac j
  let T : Fin k → ℝ[X] := fun j => C (w j * (β j * α j)) * ∏ i ∈ Finset.univ.erase j, fac i
  let W : ℝ[X] := (∑ j, T j) * denP - D * numP
  have dfac : ∀ j, (fac j).natDegree ≤ 1 := fun j => by simp only [fac]; compute_degree
  have dW : W.natDegree ≤ k + 3 := by
    refine (natDegree_sub_le_of_le (m := k + 3) (n := k + 3) ?_ ?_).trans (by simp)
    · rw [Finset.sum_mul]
      refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      have hk : 0 < k := j.pos
      have e1 : (∏ i ∈ Finset.univ.erase j, fac i).natDegree ≤ k - 1 := by
        refine (natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun i _ => dfac i).trans ?_)
        simp [Finset.card_erase_of_mem]
      have e2 : (T j).natDegree ≤ k - 1 := (natDegree_C_mul_le _ _).trans e1
      have := natDegree_mul_le (p := T j) (q := denP)
      have := natDegree_denP
      omega
    · have e1 : D.natDegree ≤ k := by
        refine (natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun i _ => dfac i).trans ?_)
        simp
      have := natDegree_mul_le (p := D) (q := numP)
      have := natDegree_numP
      omega
  have hv : Set.InjOn (fun i => t i ^ 2) (Finset.univ : Finset (Fin (k + 4))) := by
    intro i _ j _ hij
    exact hinj ((pow_left_inj₀ (h0 i).le (h0 j).le two_ne_zero).mp hij)
  have hdeg : W.degree < (Finset.univ : Finset (Fin (k + 4))).card := by
    refine (degree_le_of_natDegree_le dW).trans_lt ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_self (k + 3)
  -- values at the nodes
  have facE : ∀ j s, (fac j).eval s = w j * (1 + α j ^ 2 * s) := fun j s => by simp [fac]
  have DE : ∀ i, |D.eval (t i ^ 2)| ≤ 1 := fun i => by
    simp only [D, eval_prod]
    rw [Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
    have hs0 : 0 ≤ t i ^ 2 := sq_nonneg _
    have hs1 : t i ^ 2 ≤ 1 := pow_le_one₀ (h0 i).le (h1 i)
    rw [facE, abs_of_nonneg (mul_nonneg (hw j).le (by positivity))]
    have : w j * (1 + α j ^ 2) = 1 := inv_mul_cancel₀ (by positivity)
    have h3 : α j ^ 2 * t i ^ 2 ≤ α j ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hs1
    calc w j * (1 + α j ^ 2 * t i ^ 2) ≤ w j * (1 + α j ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (hw j).le
      _ = 1 := this
  have GE : ∀ i, (∑ j, β j * σ (α j * t i)) * D.eval (t i ^ 2) =
      t i * (∑ j, T j).eval (t i ^ 2) := fun i => by
    rw [eval_finsetSum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [T, D, eval_mul, eval_prod, eval_C]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), facE]
    have : (1 + (α j * t i) ^ 2) ≠ 0 := by positivity
    have e : α j ^ 2 * t i ^ 2 = (α j * t i) ^ 2 := by ring
    rw [e]
    unfold σ; field_simp
  have WE : ∀ i, |W.eval (t i ^ 2)| ≤ denP.eval (t i ^ 2) / t i *
      |(∑ j, β j * σ (α j * t i)) - axisF (t i)| := fun i => by
    have ht := h0 i
    have hd := denP_pos (sq_nonneg (t i))
    have e : W.eval (t i ^ 2) = D.eval (t i ^ 2) * (denP.eval (t i ^ 2) / t i *
        ((∑ j, β j * σ (α j * t i)) - axisF (t i))) := by
      have g := GE i
      have f := axisF_eq (t i)
      simp only [W, eval_sub, eval_mul]
      generalize (∑ j, β j * σ (α j * t i)) = G at g ⊢
      generalize axisF (t i) = a at f ⊢
      field_simp
      linear_combination (-(denP.eval (t i ^ 2))) * g + D.eval (t i ^ 2) * f
    rw [e, abs_mul, abs_mul, abs_of_pos (div_pos hd ht)]
    exact mul_le_of_le_one_left (by positivity) (DE i)
  -- upper estimate by interpolation
  have hup : ‖aeval zc W‖ ≤ ∑ i, lagW t i * |(∑ j, β j * σ (α j * t i)) - axisF (t i)| := by
    have hI := Lagrange.eq_interpolate hv hdeg
    have e : aeval zc W = ∑ i, ((W.eval (t i ^ 2) : ℝ) : ℂ) *
        aeval zc (Lagrange.basis Finset.univ (fun j => t j ^ 2) i) := by
      conv_lhs => rw [hI]
      rw [Lagrange.interpolate_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, aeval_C]; rfl
    rw [e]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have := mul_le_mul_of_nonneg_right (WE i)
      (norm_nonneg (aeval zc (Lagrange.basis Finset.univ (fun j => t j ^ 2) i)))
    unfold lagW; linarith
  -- lower estimate at the pole
  have hlow : 8 * (1 / Real.sqrt 5) ^ k ≤ ‖aeval zc W‖ := by
    have e : aeval zc W = -(aeval zc D * aeval zc numP) := by
      simp only [W, map_sub, map_mul, aeval_denP]; ring
    have hD : (1 / Real.sqrt 5) ^ k ≤ ‖aeval zc D‖ := by
      simp only [D, map_prod, norm_prod]
      have ec : (1 / Real.sqrt 5) ^ k = ∏ _j : Fin k, (1 / Real.sqrt 5) := by simp
      rw [ec]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
      have ea : aeval zc (fac j) = (w j : ℂ) * (1 + ((α j ^ 2 : ℝ) : ℂ) * (Complex.I / 2)) := by
        simp only [fac, zc, map_mul, map_add, map_one, aeval_X, aeval_C]; rfl
      have en : ‖aeval zc (fac j)‖ ^ 2 = w j ^ 2 * (1 + (α j ^ 2) ^ 2 / 4) := by
        rw [ea, Complex.sq_norm, Complex.normSq_apply]
        generalize α j ^ 2 = a
        simp; ring
      have h5 : (0:ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
      have hs5 : (1 / Real.sqrt 5) ^ 2 = 1/5 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
      rw [hs5, en]
      have hwj : w j * (1 + α j ^ 2) = 1 := inv_mul_cancel₀ (by positivity)
      have : w j ^ 2 * (1 + α j ^ 2) ^ 2 = 1 := by rw [← mul_pow, hwj, one_pow]
      nlinarith [mul_nonneg (sq_nonneg (w j)) (sq_nonneg (α j ^ 2 / 2 - 2))]
    rw [e, norm_neg, norm_mul]
    have := norm_aeval_numP
    calc 8 * (1 / Real.sqrt 5) ^ k = (1 / Real.sqrt 5) ^ k * 8 := mul_comm _ _
      _ ≤ _ := mul_le_mul hD this (by norm_num) (norm_nonneg _)
  exact hlow.trans hup

/-- Explicit pointwise gap constant of a node set. -/
noncomputable def gapC (k : ℕ) (t : Fin (k + 4) → ℝ) : ℝ :=
  8 * (1 / Real.sqrt 5) ^ k / ∑ i, lagW t i

section Nodes
variable {k : ℕ} {t : Fin (k + 4) → ℝ} (h0 : ∀ i, 0 < t i) (h1 : ∀ i, t i ≤ 1)
  (hinj : Function.Injective t)
include h0 h1 hinj

lemma sum_lagW_pos : 0 < ∑ i, lagW t i := by
  have h := axis_gap (k := k) 0 0 h0 h1 hinj
  have h5 : 0 < 8 * (1 / Real.sqrt 5) ^ k := by positivity
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => lagW_nonneg h0 i) fun he => ?_
  have hz : ∀ i, lagW t i = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => lagW_nonneg h0 i).mp he.symm i (Finset.mem_univ i)
  simp only [hz, zero_mul, Finset.sum_const_zero] at h
  linarith

lemma gapC_pos : 0 < gapC k t := div_pos (by positivity) (sum_lagW_pos h0 h1 hinj)

/-- Along *every* ray `{tᵢ d}`, every width-`k` map misses the values `axisF tᵢ` at some node. -/
theorem ray_gap (A : Matrix (Fin k) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin k) ℝ) (d : Fin 2 → ℝ) :
    ∃ i, gapC k t ≤ |stage A B (t i • d) 1 - axisF (t i)| := by
  by_contra hcon
  push Not at hcon
  have hS := sum_lagW_pos h0 h1 hinj
  have h := axis_gap (A *ᵥ d) (fun j => B 1 j) h0 h1 hinj
  have e : ∀ i, stage A B (t i • d) 1 = ∑ j, B 1 j * σ ((A *ᵥ d) j * t i) := fun i => by
    simp only [stage, mulVec_smul]
    simp only [mulVec, dotProduct, sg, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm (t i)]
  simp only [e] at hcon
  obtain ⟨i₀, _, hi₀⟩ : ∃ i ∈ Finset.univ, 0 < lagW t i := by
    by_contra hn; push Not at hn
    exact absurd (Finset.sum_nonpos hn) (not_le.mpr hS)
  have hlt : ∑ i, lagW t i * |(∑ j, B 1 j * σ ((A *ᵥ d) j * t i)) - axisF (t i)| <
      ∑ i, lagW t i * gapC k t :=
    Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hcon i).le (lagW_nonneg h0 i))
      ⟨i₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hcon i₀) hi₀⟩
  rw [← Finset.sum_mul, gapC, mul_div_cancel₀ _ hS.ne'] at hlt
  linarith

end Nodes

lemma wcomp_axis (t : ℝ) : comp2 wA₁ wB₁ wA₂ wB₂ ![t, 0] 1 = axisF t := by
  rw [wcomp]; simp [axisF]

/-- Equispaced nodes `ρ (i+1)/(k+4)`. -/
noncomputable def nodes (k : ℕ) (ρ : ℝ) (i : Fin (k + 4)) : ℝ := ρ * ((i : ℕ) + 1) / (k + 4)

section EqNodes
variable (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
include hρ

lemma nodes_pos (i : Fin (k + 4)) : 0 < nodes k ρ i := by unfold nodes; positivity

lemma nodes_le (i : Fin (k + 4)) : nodes k ρ i ≤ ρ := by
  have : ((i : ℕ) : ℝ) + 1 ≤ k + 4 := by exact_mod_cast i.2
  unfold nodes
  rw [div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left this hρ.le

lemma nodes_inj : Function.Injective (nodes k ρ) := fun i j h => by
  unfold nodes at h
  have hk : ((k:ℝ) + 4) ≠ 0 := by positivity
  have h2 := mul_left_cancel₀ hρ.ne' ((div_left_inj₀ hk).mp h)
  exact Fin.ext (by exact_mod_cast add_right_cancel h2)

end EqNodes

/-- Uniform probability on the `k + 4` points `(tᵢ, 0)` of the ball of radius `R ≥ ρ`. -/
noncomputable def axisMean (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hR : ρ ≤ R) : Mean 2 R :=
  Mean.ensemble (fun _ : Fin (k + 4) => 1 / ((k:ℝ) + 4)) (fun i => ![nodes k ρ i, 0])
    (hρ.le.trans hR) (fun _ => by positivity)
    (by simp; field_simp)
    fun i => by
      rw [nrm_eq]
      have e : ![nodes k ρ i, 0] ⬝ᵥ ![nodes k ρ i, 0] = nodes k ρ i ^ 2 := by
        simp [dotProduct, Fin.sum_univ_two, sq]
      rw [e, Real.sqrt_sq (nodes_pos k hρ i).le]
      exact (nodes_le k hρ i).trans hR

/-- **Every width has an explicit positive gap.** For every `k` and every ball radius `R ≥ ρ > 0`,
no width-`k` map gets below `gapC / √(k+4)` on `k + 4` explicit points. -/
theorem every_width_gap (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hR : ρ ≤ R) :
    0 < gapC k (nodes k ρ) / Real.sqrt (k + 4) ∧
    ∀ (A : Matrix (Fin k) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin k) ℝ),
      gapC k (nodes k ρ) / Real.sqrt (k + 4) ≤
        err (axisMean k hρ hR) wA₁ wB₁ wA₂ wB₂ (stage A B) := by
  have p0 := nodes_pos k hρ
  have p1 := fun i => (nodes_le k hρ i).trans hρ1
  have hg := gapC_pos p0 p1 (nodes_inj k hρ)
  have hk : (0:ℝ) < k + 4 := by positivity
  refine ⟨div_pos hg (Real.sqrt_pos.mpr hk), fun A B => ?_⟩
  obtain ⟨i, hi⟩ := ray_gap p0 p1 (nodes_inj k hρ) A B ![1, 0]
  have ed : nodes k ρ i • ![(1:ℝ), 0] = ![nodes k ρ i, 0] := by
    funext a; fin_cases a <;> simp
  rw [ed] at hi
  set g := gapC k (nodes k ρ)
  rw [← Real.sqrt_sq (div_pos hg (Real.sqrt_pos.mpr hk)).le]
  apply Real.sqrt_le_sqrt
  rw [div_pow, Real.sq_sqrt hk.le]
  let v : Fin (k + 4) → Fin 2 → ℝ := fun i =>
    comp2 wA₁ wB₁ wA₂ wB₂ ![nodes k ρ i, 0] - stage A B ![nodes k ρ i, 0]
  have hvi : g ^ 2 ≤ v i ⬝ᵥ v i := by
    have h1 : g ≤ |v i 1| := by
      simp only [v, Pi.sub_apply, wcomp_axis]; rw [abs_sub_comm]; exact hi
    have h2 := pow_le_pow_left₀ hg.le h1 2
    rw [sq_abs] at h2
    simp only [dotProduct, Fin.sum_univ_two]
    nlinarith [mul_self_nonneg (v i 0)]
  change g ^ 2 / (k + 4) ≤ ∑ i, 1 / ((k:ℝ) + 4) * (v i ⬝ᵥ v i)
  rw [← Finset.mul_sum]
  have h3 : v i ⬝ᵥ v i ≤ ∑ i, v i ⬝ᵥ v i :=
    Finset.single_le_sum (f := fun i => v i ⬝ᵥ v i) (fun i _ => dot_self_nonneg _) (Finset.mem_univ i)
  rw [div_eq_inv_mul, one_div]
  exact mul_le_mul_of_nonneg_left (hvi.trans h3) (by positivity)

/-- The composition is Lipschitz with constant `gain`. -/
lemma comp2_lip {A₁ : Matrix (Fin p) (Fin n) ℝ} {B₁ : Matrix (Fin n) (Fin p) ℝ}
    {A₂ : Matrix (Fin p) (Fin n) ℝ} {B₂ : Matrix (Fin n) (Fin p) ℝ} (x y : Fin n → ℝ) :
    nrm (comp2 A₁ B₁ A₂ B₂ x - comp2 A₁ B₁ A₂ B₂ y) ≤ gain A₁ B₁ A₂ B₂ * nrm (x - y) := by
  have lip : ∀ {q : ℕ} (u v : Fin q → ℝ), nrm (sg u - sg v) ≤ nrm (u - v) := fun u v =>
    nrm_le_of_abs fun i => abs_σ_sub (u i) (v i)
  have b2 := opn_nonneg B₂; have a2 := opn_nonneg A₂; have b1 := opn_nonneg B₁
  have e : comp2 A₁ B₁ A₂ B₂ x - comp2 A₁ B₁ A₂ B₂ y = B₂ *ᵥ
      (sg (A₂ *ᵥ (B₁ *ᵥ sg (A₁ *ᵥ x))) - sg (A₂ *ᵥ (B₁ *ᵥ sg (A₁ *ᵥ y)))) := by
    simp only [comp2, stage, Function.comp_apply, mulVec_sub]
  rw [e]
  have h1 : nrm (sg (A₁ *ᵥ x) - sg (A₁ *ᵥ y)) ≤ opn A₁ * nrm (x - y) := by
    refine (lip _ _).trans ?_
    rw [← mulVec_sub]; exact nrm_mulVec _ _
  have h2 : nrm (sg (A₂ *ᵥ (B₁ *ᵥ sg (A₁ *ᵥ x))) - sg (A₂ *ᵥ (B₁ *ᵥ sg (A₁ *ᵥ y)))) ≤
      opn A₂ * opn B₁ * (opn A₁ * nrm (x - y)) := by
    refine (lip _ _).trans ?_
    rw [← mulVec_sub, ← mulVec_sub]
    exact (nrm_chain _).trans (mul_le_mul_of_nonneg_left h1 (mul_nonneg a2 b1))
  refine (nrm_mulVec _ _).trans ((mul_le_mul_of_nonneg_left h2 b2).trans (le_of_eq ?_))
  unfold gain; ring

/-- The gap survives on a whole open cone of rays around `e₁`. -/
theorem cone_gap {k : ℕ} {t : Fin (k + 4) → ℝ} (h0 : ∀ i, 0 < t i) (h1 : ∀ i, t i ≤ 1)
    (hinj : Function.Injective t) {d : Fin 2 → ℝ}
    (hd : gain wA₁ wB₁ wA₂ wB₂ * nrm (d - ![1, 0]) ≤ gapC k t / 2)
    (A : Matrix (Fin k) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin k) ℝ) :
    (gapC k t / 2) ^ 2 ≤ ∑ i, (comp2 wA₁ wB₁ wA₂ wB₂ (t i • d) - stage A B (t i • d)) ⬝ᵥ
      (comp2 wA₁ wB₁ wA₂ wB₂ (t i • d) - stage A B (t i • d)) := by
  obtain ⟨i, hi⟩ := ray_gap h0 h1 hinj A B d
  have hg := gapC_pos h0 h1 hinj
  have hG := gain_nonneg (A₁ := wA₁) (B₁ := wB₁) (A₂ := wA₂) (B₂ := wB₂)
  set F := comp2 wA₁ wB₁ wA₂ wB₂
  set e := F (t i • d) - stage A B (t i • d)
  have ed : ![t i, 0] = t i • ![(1:ℝ), 0] := by funext a; fin_cases a <;> simp
  have h2 : |F (t i • d) 1 - axisF (t i)| ≤ gapC k t / 2 := by
    rw [← wcomp_axis]
    refine (abs_le_nrm (F (t i • d) - F ![t i, 0]) 1).trans ((comp2_lip _ _).trans ?_)
    have e1 : nrm (t i • d - ![t i, 0]) ≤ nrm (d - ![1, 0]) := by
      rw [ed, ← smul_sub]
      refine nrm_le_of_abs fun a => ?_
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (h0 i)]
      exact mul_le_of_le_one_left (abs_nonneg _) (h1 i)
    exact (mul_le_mul_of_nonneg_left e1 hG).trans hd
  have h3 : gapC k t / 2 ≤ |e 1| := by
    have := abs_sub_abs_le_abs_sub (stage A B (t i • d) 1 - axisF (t i))
      (F (t i • d) 1 - axisF (t i))
    have h4 : |stage A B (t i • d) 1 - axisF (t i) - (F (t i • d) 1 - axisF (t i))| = |e 1| := by
      rw [← abs_neg]; congr 1; simp only [e, Pi.sub_apply]; ring
    linarith
  have h4 := pow_le_pow_left₀ (half_pos hg).le h3 2
  rw [sq_abs] at h4
  refine h4.trans (le_trans ?_ (Finset.single_le_sum (f := fun i =>
    (F (t i • d) - stage A B (t i • d)) ⬝ᵥ (F (t i • d) - stage A B (t i • d)))
    (fun i _ => dot_self_nonneg _) (Finset.mem_univ i)))
  simp only [dotProduct, Fin.sum_univ_two]
  nlinarith [mul_self_nonneg (e 0)]

end Gap

/-! ## 15. The witness revisited: the radius-free collapse is nearly optimal -/

section Witness2

lemma wF₁ : comp2 wA₁ wB₁ wA₂ wB₂ ![1/4, 1/2] = ![26568/33457, -820/26921] := by
  rw [wcomp]; funext i; fin_cases i <;> simp [σ] <;> norm_num
lemma wF₂ : comp2 wA₁ wB₁ wA₂ wB₂ ![1/2, 1/4] = ![26568/33457, 820/26921] := by
  rw [wcomp]; funext i; fin_cases i <;> simp [σ] <;> norm_num
lemma wF₃ : comp2 wA₁ wB₁ wA₂ wB₂ ![1/4, 1/4] = ![600/769, 0] := by
  rw [wcomp]; funext i; fin_cases i <;> simp [σ] <;> norm_num
lemma wF₄ : comp2 wA₁ wB₁ wA₂ wB₂ ![1/2, 1/2] = ![156/205, 0] := by
  rw [wcomp]; funext i; fin_cases i <;> simp [σ] <;> norm_num

/-- Spectral data of the output second moment on the four points. -/
noncomputable def wS₄ : EigSys (cov μ₄ (comp2 wA₁ wB₁ wA₂ wB₂)) where
  U := 1
  lam := ![((26568/33457) ^ 2 * 2 + (600/769) ^ 2 + (156/205) ^ 2) / 4, (820/26921) ^ 2 / 2]
  orth := by simp
  eig := by
    rw [Matrix.one_mul, Matrix.mul_one]
    ext i j
    simp only [cov, of_apply, μ₄_E, wF₁, wF₂, wF₃, wF₄]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  anti := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢
    norm_num

/-- On the four points the radius-free width-1 collapse has error at most `1/40`, while **every**
width-1 map has error at least `1/47`. -/
theorem witness_near_optimal (δ : ℝ) :
    err μ₄ wA₁ wB₁ wA₂ wB₂ (globalG μ₄ wA₁ wB₁ wA₂ wB₂ 1 δ 1) ≤ 1/40 ∧
    ∀ (A : Matrix (Fin 1) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ),
      1/47 ≤ err μ₄ wA₁ wB₁ wA₂ wB₂ (stage A B) := by
  constructor
  · refine (global_le_dict μ₄ wA₁ wB₁ wA₂ wB₂ 1 δ 1
      (fun _ => Sum.inr (Sum.inr fun _ => ⟨7, by norm_num⟩)) !![1617/1000; 0]).trans ?_
    have hA : dictA μ₄ wA₁ wB₁ wA₂ wB₂ 1 δ 1
        (fun _ => Sum.inr (Sum.inr fun _ => ⟨7, by norm_num⟩)) = !![3/2, 3/2] := by
      ext i j
      fin_cases i; fin_cases j <;> simp [dictA, dict, gridRow] <;> norm_num
    rw [hA, err_sq]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    simp only [μ₄_E, wF₁, wF₂, wF₃, wF₄]
    simp [σ, stage, sg, mulVec, dotProduct]
    norm_num
  · intro A B
    refine le_trans ?_ (tail_le_l2 μ₄ wS₄ (cont_comp2 _ _ _ _) rfl
      (cont_sg (cont_mulVec A continuous_id)) B)
    refine Real.le_sqrt_of_sq_le ?_
    simp [wS₄, Fin.sum_univ_two]
    norm_num

end Witness2

/-! ## 16. Genuine integrals: probability measures on the ball -/

section Measure

open MeasureTheory

lemma cont_nrm : Continuous (nrm : (Fin k → ℝ) → ℝ) := by
  have : (nrm : (Fin k → ℝ) → ℝ) = fun v => Real.sqrt (v ⬝ᵥ v) := funext nrm_eq
  rw [this]
  exact Real.continuous_sqrt.comp (cont_dot continuous_id continuous_id)

/-- The closed Euclidean ball of radius `R`. -/
def ball₂ (n : ℕ) (R : ℝ) : Set (Fin n → ℝ) := {x | nrm x ≤ R}

lemma isClosed_ball₂ : IsClosed (ball₂ n R) := isClosed_le cont_nrm continuous_const

lemma ball₂_subset : ball₂ n R ⊆ Metric.closedBall 0 R := fun x hx => by
  rw [mem_closedBall_zero_iff]
  exact ((pi_norm_le_iff_of_nonneg (nrm_nonneg x)).mpr fun i => abs_le_nrm x i).trans hx

lemma integrable_cont {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ] (h : ∀ᵐ x ∂μ, nrm x ≤ R)
    {f : (Fin n → ℝ) → ℝ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : Fin n → ℝ) R).exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [h] with x hx using hC x (ball₂_subset hx)

/-- **Integration against any probability measure carried by the ball is a `Mean`**, so every
theorem above holds verbatim for `∫ · ∂μ`. -/
noncomputable def Mean.ofMeasure (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (h : ∀ᵐ x ∂μ, nrm x ≤ R) : Mean n R where
  E f := ∫ x, f x ∂μ
  hR := by
    obtain ⟨x, hx⟩ := h.exists
    exact (nrm_nonneg x).trans hx
  add hf hg := integral_add (integrable_cont h hf) (integrable_cont h hg)
  smul c _ _ := integral_const_mul c _
  one := by simp
  mono hf hg hle := integral_mono_ae (integrable_cont h hf) (integrable_cont h hg)
    (by filter_upwards [h] with x hx using hle x hx)

/-- For a measure, `err` is the usual `L²(μ)` distance. -/
theorem err_ofMeasure (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (h : ∀ᵐ x ∂μ, nrm x ≤ R) (A₁ : Matrix (Fin p) (Fin n) ℝ) (B₁ : Matrix (Fin n) (Fin p) ℝ)
    (A₂ : Matrix (Fin p) (Fin n) ℝ) (B₂ : Matrix (Fin n) (Fin p) ℝ)
    (G : (Fin n → ℝ) → Fin n → ℝ) :
    err (Mean.ofMeasure μ h) A₁ B₁ A₂ B₂ G =
      Real.sqrt (∫ x, nrm (comp2 A₁ B₁ A₂ B₂ x - G x) ^ 2 ∂μ) := by
  simp only [nrm_sq]; rfl

/-- **Positive gap for continuous measures.** If `μ` has density at least `c > 0` on the ball, then
for every width `k` the error of *all* width-`k` maps is bounded below by one positive constant. -/
theorem measure_gap {c : ℝ} (hc : 0 < c) (hR : 0 < R) (μ : Measure (Fin 2 → ℝ))
    [IsProbabilityMeasure μ] (h : ∀ᵐ x ∂μ, nrm x ≤ R)
    (hμ : ENNReal.ofReal c • volume.restrict (ball₂ 2 R) ≤ μ) (k : ℕ) :
    ∃ ε > 0, ∀ (A : Matrix (Fin k) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin k) ℝ),
      ε ≤ err (Mean.ofMeasure μ h) wA₁ wB₁ wA₂ wB₂ (stage A B) := by
  set ρ := min 1 (R / 2) with hρ
  have hρ0 : 0 < ρ := lt_min one_pos (half_pos hR)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρR : ρ * 2 ≤ R := by have := min_le_right 1 (R / 2); linarith
  set t := nodes k ρ with ht
  have t0 : ∀ i, 0 < t i := nodes_pos k hρ0
  have t1 : ∀ i, t i ≤ 1 := fun i => (nodes_le k hρ0 i).trans hρ1
  have tinj := nodes_inj k hρ0
  set γ := gapC k t with hγ
  have hγ0 : 0 < γ := gapC_pos t0 t1 tinj
  set L := gain wA₁ wB₁ wA₂ wB₂
  have hL : 0 ≤ L := gain_nonneg
  set η := min 1 (γ / (2 * (L + 1))) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hLη : L * η ≤ γ / 2 := by
    have h1 : η ≤ γ / (2 * (L + 1)) := min_le_right _ _
    calc L * η ≤ (L + 1) * (γ / (2 * (L + 1))) :=
          mul_le_mul (by linarith) h1 hη0.le (by linarith)
      _ = γ / 2 := by field_simp
  let U : Set (Fin 2 → ℝ) := {d | nrm (d - ![1, 0]) < η}
  have hUo : IsOpen U := isOpen_lt (cont_nrm.comp (continuous_id.sub continuous_const))
    continuous_const
  have hUne : U.Nonempty := ⟨![1, 0], by
    change nrm (![1, 0] - ![1, 0]) < η
    rw [sub_self, nrm_eq]; simpa using hη0⟩
  have ne1 : nrm ![(1:ℝ), 0] = 1 := by rw [nrm_eq]; simp [dotProduct, Fin.sum_univ_two]
  have hU2 : U ⊆ ball₂ 2 2 := fun d hd => by
    have h1 := nrm_add (d - ![1, 0]) ![1, 0]
    rw [sub_add_cancel, ne1] at h1
    have h2 : nrm (d - ![1, 0]) < η := hd
    have h3 : η ≤ 1 := min_le_left _ _
    change nrm d ≤ 2; linarith
  have finB : ∀ r, volume (ball₂ 2 r) < ⊤ := fun r =>
    (measure_mono ball₂_subset).trans_lt (isCompact_closedBall _ _).measure_lt_top
  have finU : volume U < ⊤ := (measure_mono hU2).trans_lt (finB 2)
  have hfU : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using finU⟩
  have hfB : IsFiniteMeasure (volume.restrict (ball₂ 2 R)) := ⟨by simpa using finB R⟩
  have aeU : ∀ᵐ x ∂(volume.restrict U), nrm x ≤ 2 :=
    ae_restrict_of_forall_mem hUo.measurableSet hU2
  have aeB : ∀ᵐ x ∂(volume.restrict (ball₂ 2 R)), nrm x ≤ R :=
    ae_restrict_of_forall_mem isClosed_ball₂.measurableSet fun _ hx => hx
  have vU : 0 < volume.real U := ENNReal.toReal_pos (hUo.measure_pos volume hUne).ne' finU.ne
  set Θ := ∑ i, (t i ^ 2)⁻¹ with hΘ
  have hΘ0 : 0 < Θ := Finset.sum_pos (fun i _ => by have := t0 i; positivity) Finset.univ_nonempty
  refine ⟨Real.sqrt ((γ / 2) ^ 2 * volume.real U * c / Θ), Real.sqrt_pos.mpr (by positivity),
    fun A B => ?_⟩
  let g : (Fin 2 → ℝ) → ℝ := fun x =>
    (comp2 wA₁ wB₁ wA₂ wB₂ x - stage A B x) ⬝ᵥ (comp2 wA₁ wB₁ wA₂ wB₂ x - stage A B x)
  have cg : Continuous g := by
    have := vsub (cont_comp2 wA₁ wB₁ wA₂ wB₂) (cont_stage A B)
    exact cont_dot this this
  have g0 : ∀ x, 0 ≤ g x := fun x => dot_self_nonneg _
  apply Real.sqrt_le_sqrt
  change _ ≤ ∫ x, g x ∂μ
  have s1 : c * ∫ x in ball₂ 2 R, g x ≤ ∫ x, g x ∂μ := by
    have := integral_mono_measure hμ (Filter.Eventually.of_forall g0) (integrable_cont h cg)
    rwa [integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul] at this
  have s2 : ∀ i, ∫ d in U, g (t i • d) ≤ (t i ^ 2)⁻¹ * ∫ x in ball₂ 2 R, g x := fun i => by
    rw [Measure.setIntegral_comp_smul_of_pos volume g U (t0 i)]
    have hfr : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
    rw [hfr, smul_eq_mul]
    have hti := t0 i
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine setIntegral_mono_set (integrable_cont aeB cg) (Filter.Eventually.of_forall g0) ?_
    refine Filter.Eventually.of_forall ?_
    rintro _ ⟨d, hd, rfl⟩
    have h1 : nrm (t i • d) ≤ ρ * 2 := by
      have e : nrm (t i • d) = t i * nrm d := by
        rw [nrm_eq, nrm_eq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
          Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hti.le]
      rw [e]
      exact mul_le_mul (nodes_le k hρ0 i) (hU2 hd) (nrm_nonneg _) hρ0.le
    exact h1.trans hρR
  have s3 : (γ / 2) ^ 2 * volume.real U ≤ ∑ i, ∫ d in U, g (t i • d) := by
    have ci : ∀ i, Continuous fun d : Fin 2 → ℝ => g (t i • d) := fun i =>
      cg.comp (continuous_const_smul (t i))
    rw [← integral_finsetSum _ fun i _ => integrable_cont aeU (ci i)]
    have e : (γ / 2) ^ 2 * volume.real U = ∫ _d in U, (γ / 2) ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [e]
    refine integral_mono_ae (integrable_cont aeU continuous_const)
      (integrable_cont aeU (csum _ ci)) ?_
    refine ae_restrict_of_forall_mem hUo.measurableSet fun d hd => ?_
    refine cone_gap t0 t1 tinj ((mul_le_mul_of_nonneg_left (le_of_lt hd) hL).trans hLη) A B
  have s4 : (γ / 2) ^ 2 * volume.real U ≤ Θ * ∫ x in ball₂ 2 R, g x := by
    refine s3.trans ((Finset.sum_le_sum fun i _ => s2 i).trans (le_of_eq ?_))
    rw [hΘ, Finset.sum_mul]
  rw [div_le_iff₀ hΘ0]
  calc (γ / 2) ^ 2 * volume.real U * c ≤ Θ * (∫ x in ball₂ 2 R, g x) * c :=
        mul_le_mul_of_nonneg_right s4 hc.le
    _ = c * (∫ x in ball₂ 2 R, g x) * Θ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right s1 hΘ0.le

lemma volume_ball₂_pos (hR : 0 < R) : 0 < volume (ball₂ n R) := by
  have ho : IsOpen {x : Fin n → ℝ | nrm x < R} := isOpen_lt cont_nrm continuous_const
  refine (ho.measure_pos volume ⟨0, ?_⟩).trans_le (measure_mono fun x (hx : nrm x < R) => hx.le)
  change nrm 0 < R
  rw [nrm_eq]; simpa using hR

lemma volume_ball₂_lt_top : volume (ball₂ n R) < ⊤ :=
  (measure_mono ball₂_subset).trans_lt (isCompact_closedBall _ _).measure_lt_top

/-- Uniform probability measure on the ball. -/
noncomputable def uniformBall (n : ℕ) (R : ℝ) : Measure (Fin n → ℝ) :=
  (volume (ball₂ n R))⁻¹ • volume.restrict (ball₂ n R)

lemma uniformBall_prob (hR : 0 < R) : IsProbabilityMeasure (uniformBall n R) := ⟨by
  simp only [uniformBall, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (volume_ball₂_pos hR).ne' volume_ball₂_lt_top.ne⟩

lemma uniformBall_ae : ∀ᵐ x ∂(uniformBall n R), nrm x ≤ R :=
  Measure.ae_smul_measure
    (ae_restrict_of_forall_mem isClosed_ball₂.measurableSet fun _ hx => hx) _

/-- **Uniform measure on a ball**: for every radius and every width there is one positive constant
below the `L²` error of all width-`k` maps. -/
theorem uniformBall_gap (hR : 0 < R) (k : ℕ) :
    ∃ ε > 0, ∀ (A : Matrix (Fin k) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin k) ℝ),
      ε ≤ Real.sqrt (∫ x, nrm (comp2 wA₁ wB₁ wA₂ wB₂ x - stage A B x) ^ 2 ∂(uniformBall 2 R)) := by
  have hprob := uniformBall_prob (n := 2) hR
  have v0 := (volume_ball₂_pos (n := 2) hR).ne'
  have v1 := (volume_ball₂_lt_top (n := 2) (R := R)).ne
  have hc : 0 < ((volume (ball₂ 2 R))⁻¹).toReal :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr v1) (ENNReal.inv_ne_top.mpr v0)
  obtain ⟨ε, hε, h⟩ := measure_gap hc hR (uniformBall 2 R) uniformBall_ae
    (by rw [ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr v0)]; exact le_rfl) k
  exact ⟨ε, hε, fun A B => by rw [← err_ofMeasure _ uniformBall_ae]; exact h A B⟩

end Measure

/-! ## 17. Summary -/

/-- The small-radius construction and the concrete instance in one statement. -/
theorem depth_collapse_main :
    -- (1) upper bound, optimal readout, two lower bounds and near-optimality, in general
    (∀ {n p : ℕ} {R : ℝ} (m : Mean n R) (A₁ : Matrix (Fin p) (Fin n) ℝ)
        (B₁ : Matrix (Fin n) (Fin p) ℝ) (A₂ : Matrix (Fin p) (Fin n) ℝ)
        (B₂ : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) (δ : ℝ), 0 < δ →
      err m A₁ B₁ A₂ B₂ (collapse m A₁ B₁ A₂ B₂ k δ) ≤
          linTail m A₁ B₁ A₂ B₂ k + 2 * kap A₁ B₁ A₂ B₂ * R ^ 3
            + δ * (gain A₁ B₁ A₂ B₂ * R) ^ 3 ∧
      ∀ (A : Matrix (Fin k) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ),
        outTail m A₁ B₁ A₂ B₂ k ≤ err m A₁ B₁ A₂ B₂ (stage A B) ∧
        linTail m A₁ B₁ A₂ B₂ k - kap A₁ B₁ A₂ B₂ * R ^ 3 ≤ err m A₁ B₁ A₂ B₂ (stage A B) ∧
        err m A₁ B₁ A₂ B₂ (collapse m A₁ B₁ A₂ B₂ k δ) ≤ err m A₁ B₁ A₂ B₂ (stage A B)
          + 3 * kap A₁ B₁ A₂ B₂ * R ^ 3 + δ * (gain A₁ B₁ A₂ B₂ * R) ^ 3) ∧
    -- (2) on the concrete instance the closed form beats every naive collapse
    (∀ δ : ℝ, 0 < δ → δ ≤ 1/2 →
      let e := err μ₄ wA₁ wB₁ wA₂ wB₂
      let c := e (collapse μ₄ wA₁ wB₁ wA₂ wB₂ 1 δ)
      c < e (stage wA₁ wB₁) ∧ c < e (stage wA₂ wB₂) ∧
      c < e (fun x => lin wA₁ wB₁ wA₂ wB₂ *ᵥ x) ∧ c < e (stage (wA₂ * wB₁ * wA₁) wB₂)) ∧
    -- (3) the exact width-1 gap
    IsLeast {e | ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ),
      e = err μ₂ wA₁ wB₁ wA₂ wB₂ (stage A B)} (4/17) ∧
    -- (4) no width at all is exact
    (∀ R : ℝ, 0 < R → ∀ (k : ℕ) (A : Matrix (Fin k) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin k) ℝ),
      ∃ x, nrm x ≤ R ∧ comp2 wA₁ wB₁ wA₂ wB₂ x ≠ stage A B x) := by
  refine ⟨fun m A₁ B₁ A₂ B₂ k δ hδ => ⟨collapse_upper m A₁ B₁ A₂ B₂ k hδ, fun A B =>
    ⟨single_stage_lower m A₁ B₁ A₂ B₂ k A B, single_stage_lower_lin m A₁ B₁ A₂ B₂ k A B,
      collapse_near_optimal m A₁ B₁ A₂ B₂ k hδ A B⟩⟩, fun δ h h' => ?_, width_one_gap,
    fun R hR k A B => no_exact_collapse hR k A B⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := beats_naive h h'
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Radius-free guarantees in one statement; `depth_collapse_main` is the small-radius companion. -/
theorem depth_collapse_global :
    -- (1) general instances, any radius
    (∀ {n p : ℕ} {R : ℝ} (m : Mean n R) (A₁ : Matrix (Fin p) (Fin n) ℝ)
        (B₁ : Matrix (Fin n) (Fin p) ℝ) (A₂ : Matrix (Fin p) (Fin n) ℝ)
        (B₂ : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) (δ : ℝ),
      -- the closed form converges to the optimal width-`k` error
      Filter.Tendsto (fun N => err m A₁ B₁ A₂ B₂ (globalG m A₁ B₁ A₂ B₂ k δ N)) Filter.atTop
        (nhds (sInf (errSet m A₁ B₁ A₂ B₂ k))) ∧
      ∀ N : ℕ,
        -- with an explicit rate
        (∀ (A : Matrix (Fin k) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ),
          (∀ i j, |A i j| ≤ 2 ^ N) →
          err m A₁ B₁ A₂ B₂ (globalG m A₁ B₁ A₂ B₂ k δ N) ≤ err m A₁ B₁ A₂ B₂ (stage A B) +
            opn B * (Real.sqrt k * (Real.sqrt n * R)) / 2 ^ N) ∧
        -- never exceeds a bound independent of the radius
        err m A₁ B₁ A₂ B₂ (globalG m A₁ B₁ A₂ B₂ k δ N) ≤ opn B₂ * (Real.sqrt p * (1/2)) ∧
        -- never exceeds the small-radius construction
        err m A₁ B₁ A₂ B₂ (globalG m A₁ B₁ A₂ B₂ k δ N) ≤
          err m A₁ B₁ A₂ B₂ (collapse m A₁ B₁ A₂ B₂ k δ)) ∧
    -- (2) every width has a positive gap: explicit points, and uniform measure on every ball
    (∀ k : ℕ, 0 < gapC k (nodes k 1) / Real.sqrt (k + 4) ∧
      ∀ (A : Matrix (Fin k) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin k) ℝ),
        gapC k (nodes k 1) / Real.sqrt (k + 4) ≤
          err (axisMean k one_pos le_rfl) wA₁ wB₁ wA₂ wB₂ (stage A B)) ∧
    (∀ R : ℝ, 0 < R → ∀ k : ℕ, ∃ ε > 0,
      ∀ (A : Matrix (Fin k) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin k) ℝ),
        ε ≤ Real.sqrt (∫ x, nrm (comp2 wA₁ wB₁ wA₂ wB₂ x - stage A B x) ^ 2
          ∂(uniformBall 2 R))) ∧
    -- (3) near-optimality on the four-point witness
    (∀ δ : ℝ, err μ₄ wA₁ wB₁ wA₂ wB₂ (globalG μ₄ wA₁ wB₁ wA₂ wB₂ 1 δ 1) ≤ 1/40 ∧
      ∀ (A : Matrix (Fin 1) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ),
        1/47 ≤ err μ₄ wA₁ wB₁ wA₂ wB₂ (stage A B)) :=
  ⟨fun m A₁ B₁ A₂ B₂ k δ => ⟨global_tendsto_optimal m A₁ B₁ A₂ B₂ k δ, fun N =>
      ⟨global_near_optimal m A₁ B₁ A₂ B₂ k δ N, global_cap m A₁ B₁ A₂ B₂ k δ N,
        global_le_collapse m A₁ B₁ A₂ B₂ k δ N⟩⟩,
    fun k => every_width_gap k one_pos le_rfl le_rfl,
    fun _ hR k => uniformBall_gap hR k, witness_near_optimal⟩

end DepthCollapse

#print axioms DepthCollapse.depth_collapse_main
#print axioms DepthCollapse.depth_collapse_global
