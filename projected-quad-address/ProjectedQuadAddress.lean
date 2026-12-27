import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Metric-Aligned Projected Degree-2 Addressing (`projected-quad-address`)

Resolves the `O(d²)` address dimension blow-up in `smooth-table`: naive full degree-2 lifting
`φ₂(x) = (x_i ; x_i x_j)_{i ≤ j}` maps `ℝ^d` to `ℝ^{d(d+3)/2}` (`525,824` coordinates for `d = 1024`).

We project `x ↦ P x ∈ ℝ^k` (`P Pᵀ = I_k`, `k ≤ d`) before lifting to `φ₂(P x) ∈ ℝ^{k(k+3)/2}`:

1. **Exact dimension identity & strict reduction.**
2. **Two-sided orthogonal-projection sandwich & Ky Fan optimality.**
3. **`d × d` kurtosis-3 exact recovery (no `d² × d²` matrix).**
4. **Non-degenerate witnesses (`d = 4 → k = 2` beating linear & variance PCA; `d = 3 → k = 1` sharp sandwich `5 ≤ 5 ≤ 10`).**

All proofs use zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms.
-/

set_option autoImplicit false

open scoped BigOperators Matrix
open Matrix Finset

namespace ProjectedQuadAddress

/-! ## Section 1: Concrete Degree-2 Feature Lift and Exact Dimension Count -/

abbrev QuadIdx (d : ℕ) := Fin d ⊕ { p : Fin d × Fin d // p.1 ≤ p.2 }

def phi2 (d : ℕ) (x : Fin d → ℝ) : QuadIdx d → ℝ
  | Sum.inl i => x i
  | Sum.inr ⟨(i, j), _⟩ => x i * x j

lemma card_upper_tri (d : ℕ) :
    2 * Fintype.card { p : Fin d × Fin d // p.1 ≤ p.2 } = d * (d + 1) := by
  induction d with
  | zero => simp
  | succ n ih =>
    have hsplit : Fintype.card { p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2 } =
        Fintype.card { p : Fin n × Fin n // p.1 ≤ p.2 } + (n + 1) := by
      let f : { p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2 } ≃
          { p : Fin n × Fin n // p.1 ≤ p.2 } ⊕ Fin (n + 1) :=
        { toFun := fun ⟨(i, j), hij⟩ =>
            if hj : j.val < n then
              Sum.inl ⟨(⟨i.val, lt_of_le_of_lt hij hj⟩, ⟨j.val, hj⟩), hij⟩
            else
              Sum.inr i
          invFun := fun
            | Sum.inl ⟨(i, j), hij⟩ => ⟨(i.castSucc, j.castSucc), hij⟩
            | Sum.inr i => ⟨(i, Fin.last n), Fin.le_last i⟩
          left_inv := by
            rintro ⟨⟨i, j⟩, hij⟩
            by_cases hj : j.val < n
            · simp [hj]
            · simp only [hj, ↓reduceDIte]
              have hjeq : j = Fin.last n := Fin.ext (by have := j.isLt; simp [Fin.last]; omega)
              subst hjeq
              rfl
          right_inv := by
            rintro (⟨⟨i, j⟩, hij⟩ | i)
            · simp [j.isLt]
            · simp [Fin.last] }
      rw [Fintype.card_congr f, Fintype.card_sum, Fintype.card_fin]
    rw [hsplit]
    ring_nf at ih ⊢
    omega

theorem two_mul_card_quadIdx (d : ℕ) :
    2 * Fintype.card (QuadIdx d) = d * (d + 3) := by
  rw [Fintype.card_sum, Fintype.card_fin]
  have h := card_upper_tri d
  ring_nf at h ⊢
  omega

theorem card_quadIdx_eq (d : ℕ) :
    Fintype.card (QuadIdx d) = d + d * (d + 1) / 2 := by
  have h := card_upper_tri d
  have hdiv : Fintype.card { p : Fin d × Fin d // p.1 ≤ p.2 } = d * (d + 1) / 2 := by omega
  rw [Fintype.card_sum, Fintype.card_fin, hdiv]

theorem card_quadIdx_strictMono {k d : ℕ} (hkd : k < d) :
    Fintype.card (QuadIdx k) < Fintype.card (QuadIdx d) := by
  have hk := two_mul_card_quadIdx k
  have hd := two_mul_card_quadIdx d
  have hmul : k * (k + 3) < d * (d + 3) := by nlinarith
  omega

def coeffOfSymm {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ) : QuadIdx k → ℝ
  | Sum.inl _ => 0
  | Sum.inr ⟨(i, j), _⟩ => if i = j then Q i j else 2 * Q i j

theorem phi2_recovers_quad {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Q.IsSymm)
    (z : Fin k → ℝ) :
    ∑ α : QuadIdx k, coeffOfSymm Q α * phi2 k z α = dotProduct z (Q.mulVec z) := by
  rw [Fintype.sum_sum_type]
  have hlin : ∑ i : Fin k, coeffOfSymm Q (Sum.inl i) * phi2 k z (Sum.inl i) = 0 := by
    simp [coeffOfSymm]
  rw [hlin, zero_add]
  have hsub : ∑ p : { q : Fin k × Fin k // q.1 ≤ q.2 },
      coeffOfSymm Q (Sum.inr p) * phi2 k z (Sum.inr p) =
      ∑ i : Fin k, ∑ j : Fin k, z i * Q i j * z j := by
    have h1 : ∑ p : { q : Fin k × Fin k // q.1 ≤ q.2 },
        coeffOfSymm Q (Sum.inr p) * phi2 k z (Sum.inr p) =
        ∑ q : Fin k × Fin k, if q.1 ≤ q.2 then
          (if q.1 = q.2 then Q q.1 q.2 else 2 * Q q.1 q.2) * (z q.1 * z q.2) else 0 := by
      rw [← Finset.sum_filter]
      exact Finset.sum_bij (fun p _ => p.1)
        (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun q hq => ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩)
        (fun p _ => by simp [coeffOfSymm, phi2])
    rw [h1, Fintype.sum_prod_type]
    have hsplit : ∀ i j : Fin k,
        (if i ≤ j then (if i = j then Q i j else 2 * Q i j) * (z i * z j) else 0) =
        (if i ≤ j then z i * Q i j * z j else 0) +
        (if i < j then z j * Q j i * z i else 0) := by
      intro i j
      have hsym : Q j i = Q i j := congrFun (congrFun hQ i) j
      by_cases hij : i < j
      · have hle : i ≤ j := hij.le
        have hne : i ≠ j := hij.ne
        simp [hle, hne, hij, hsym]; ring
      · by_cases heq : i = j
        · subst heq; simp; ring
        · have hnotle : ¬ i ≤ j := fun h => hij (lt_of_le_of_ne h heq)
          simp [hij, hnotle]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap : ∑ i : Fin k, ∑ j : Fin k, (if i < j then z j * Q j i * z i else 0) =
        ∑ i : Fin k, ∑ j : Fin k, (if j < i then z i * Q i j * z j else 0) := by
      rw [Finset.sum_comm]
    rw [hswap, ← Finset.sum_add_distrib]
    congr 1; ext i
    rw [← Finset.sum_add_distrib]
    congr 1; ext j
    by_cases hle : i ≤ j
    · simp [hle, not_lt_of_ge hle]
    · simp [hle, lt_of_not_ge hle]
  rw [hsub]
  simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

theorem phi2_projected_recovers_quad {k d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm)
    (P : Matrix (Fin k) (Fin d) ℝ) (x : Fin d → ℝ) :
    let Qk := P * Q * Pᵀ
    let Pi := Pᵀ * P
    ∑ α : QuadIdx k, coeffOfSymm Qk α * phi2 k (P.mulVec x) α =
      dotProduct x ((Pi * Q * Pi).mulVec x) := by
  intro Qk Pi
  have hQk : Qk.IsSymm := by
    change (P * Q * Pᵀ)ᵀ = P * Q * Pᵀ
    simp [Matrix.transpose_mul, hQ.eq, Matrix.mul_assoc]
  rw [phi2_recovers_quad hQk]
  have hmat : Pᵀ * Qk * P = Pi * Q * Pi := by
    simp only [Qk, Pi, Matrix.mul_assoc]
  have hdl : ∀ (A : Matrix (Fin k) (Fin d) ℝ) (u : Fin d → ℝ) (w : Fin k → ℝ),
      dotProduct (A.mulVec u) w = dotProduct u (Aᵀ.mulVec w) := by
    intro A u w
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  calc dotProduct (P.mulVec x) (Qk.mulVec (P.mulVec x))
      = dotProduct x ((Pᵀ).mulVec (Qk.mulVec (P.mulVec x))) := hdl P x _
    _ = dotProduct x ((Pᵀ * Qk * P).mulVec x) := by
          simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = dotProduct x ((Pi * Q * Pi).mulVec x) := by rw [hmat]

/-! ## Section 2: Frobenius Geometry, Two-Sided Sandwich, and Ky Fan Subspace Selection -/

def frobSq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2

def frobInner {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, A i j * B i j

lemma frobSq_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ frobSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobSq_eq_trace {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    frobSq M = Matrix.trace (Mᵀ * M) := by
  simp only [frobSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]; congr 1; ext j; congr 1; ext i; ring

lemma frobInner_eq_trace {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A B = Matrix.trace (Aᵀ * B) := by
  simp only [frobInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

lemma frobSq_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    frobSq Mᵀ = frobSq M := by
  simp only [frobSq, Matrix.transpose_apply]; exact Finset.sum_comm

lemma frobSq_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobSq (A + B) = frobSq A + 2 * frobInner A B + frobSq B := by
  simp only [frobSq, frobInner, Matrix.add_apply]
  have h : ∀ i j, (A i j + B i j) ^ 2 = A i j ^ 2 + 2 * (A i j * B i j) + B i j ^ 2 :=
    fun _ _ => by ring
  simp_rw [h, Finset.sum_add_distrib, Finset.mul_sum]

lemma frobSq_proj_symm_eq {d : ℕ} {Pi Q : Matrix (Fin d) (Fin d) ℝ}
    (hPis : Pi.IsSymm) (hPii : Pi * Pi = Pi) (hQ : Q.IsSymm) :
    frobSq ((1 - Pi) * Q) = Matrix.trace ((1 - Pi) * (Q * Q)) := by
  have hc : (1 - Pi) * (1 - Pi) = 1 - Pi := by simp [Matrix.sub_mul, Matrix.mul_sub, hPii]
  have hcs : (1 - Pi)ᵀ = 1 - Pi := by simp [Matrix.transpose_sub, Matrix.transpose_one, hPis.eq]
  rw [frobSq_eq_trace, Matrix.transpose_mul, hQ.eq, hcs]
  calc Matrix.trace (Q * (1 - Pi) * ((1 - Pi) * Q))
      = Matrix.trace (Q * ((1 - Pi) * (1 - Pi)) * Q) := by simp [Matrix.mul_assoc]
    _ = Matrix.trace (Q * (1 - Pi) * Q) := by rw [hc]
    _ = Matrix.trace ((1 - Pi) * Q * Q) := by
          rw [show Q * (1 - Pi) * Q = Q * ((1 - Pi) * Q) by simp [Matrix.mul_assoc],
              Matrix.trace_mul_comm]
    _ = Matrix.trace ((1 - Pi) * (Q * Q)) := by simp [Matrix.mul_assoc]

theorem quad_proj_block_decomp {d : ℕ} {Pi Q : Matrix (Fin d) (Fin d) ℝ}
    (hPis : Pi.IsSymm) (hPii : Pi * Pi = Pi) (hQ : Q.IsSymm) :
    frobSq (Q - Pi * Q * Pi) =
      2 * frobSq (Pi * Q * (1 - Pi)) + frobSq ((1 - Pi) * Q * (1 - Pi)) := by
  let C := (1 - Pi : Matrix (Fin d) (Fin d) ℝ)
  have hCs : Cᵀ = C := by simp [C, Matrix.transpose_sub, Matrix.transpose_one, hPis.eq]
  have hCPi : C * Pi = 0 := by simp [C, Matrix.sub_mul, hPii]
  have hPiC : Pi * C = 0 := by simp [C, Matrix.mul_sub, hPii]
  have hCC : C * C = C := by simp [C, Matrix.sub_mul, Matrix.mul_sub, hPii]
  have hdecomp : Q - Pi * Q * Pi = C * Q * Pi + (Pi * Q * C + C * Q * C) := by
    simp only [C, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
  have ho1 : frobInner (C * Q * Pi) (Pi * Q * C + C * Q * C) = 0 := by
    rw [frobInner_eq_trace, Matrix.transpose_mul, Matrix.transpose_mul, hPis.eq, hQ.eq, hCs]
    have hmul : Pi * (Q * C) * (Pi * Q * C + C * Q * C) = Pi * Q * (C * C) * Q * C := by
      rw [Matrix.mul_add]
      have hz : Pi * (Q * C) * (Pi * Q * C) = 0 := by
        calc Pi * (Q * C) * (Pi * Q * C) = Pi * Q * (C * Pi) * Q * C := by simp only [Matrix.mul_assoc]
          _ = 0 := by simp [hCPi]
      rw [hz, zero_add]; simp only [Matrix.mul_assoc]
    rw [hmul, hCC]
    calc Matrix.trace (Pi * Q * C * Q * C)
        = Matrix.trace (C * (Pi * Q * C * Q)) := by rw [Matrix.trace_mul_comm]
      _ = Matrix.trace ((C * Pi) * (Q * C * Q)) := by simp only [Matrix.mul_assoc]
      _ = 0 := by simp [hCPi]
  have ho2 : frobInner (Pi * Q * C) (C * Q * C) = 0 := by
    rw [frobInner_eq_trace, Matrix.transpose_mul, Matrix.transpose_mul, hCs, hQ.eq, hPis.eq]
    calc Matrix.trace (C * (Q * Pi) * (C * Q * C))
        = Matrix.trace (C * Q * (Pi * C) * Q * C) := by simp only [Matrix.mul_assoc]
      _ = 0 := by simp [hPiC]
  have hsym_off : frobSq (C * Q * Pi) = frobSq (Pi * Q * C) := by
    rw [← frobSq_transpose (C * Q * Pi)]
    simp [Matrix.transpose_mul, hPis.eq, hQ.eq, hCs, Matrix.mul_assoc]
  rw [hdecomp, frobSq_add, ho1, frobSq_add, ho2, hsym_off]; ring

lemma comp_proj_block_decomp {d : ℕ} {Pi Q : Matrix (Fin d) (Fin d) ℝ}
    (hPis : Pi.IsSymm) (hPii : Pi * Pi = Pi) (hQ : Q.IsSymm) :
    frobSq ((1 - Pi) * Q) =
      frobSq (Pi * Q * (1 - Pi)) + frobSq ((1 - Pi) * Q * (1 - Pi)) := by
  let C := (1 - Pi : Matrix (Fin d) (Fin d) ℝ)
  have hCs : Cᵀ = C := by simp [C, Matrix.transpose_sub, Matrix.transpose_one, hPis.eq]
  have hCPi : C * Pi = 0 := by simp [C, Matrix.sub_mul, hPii]
  have hsplit : C * Q = C * Q * Pi + C * Q * C := by
    simp only [C, Matrix.mul_sub, Matrix.mul_one]; abel
  have ho : frobInner (C * Q * Pi) (C * Q * C) = 0 := by
    rw [frobInner_eq_trace, Matrix.transpose_mul, Matrix.transpose_mul, hPis.eq, hQ.eq, hCs]
    calc Matrix.trace (Pi * (Q * C) * (C * Q * C))
        = Matrix.trace ((Pi * Q * C * (C * Q)) * C) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (C * (Pi * Q * C * (C * Q))) := by rw [Matrix.trace_mul_comm]
      _ = Matrix.trace ((C * Pi) * (Q * C * (C * Q))) := by simp only [Matrix.mul_assoc]
      _ = 0 := by simp [hCPi]
  have hsym_off : frobSq (C * Q * Pi) = frobSq (Pi * Q * C) := by
    rw [← frobSq_transpose (C * Q * Pi)]
    simp [Matrix.transpose_mul, hPis.eq, hQ.eq, hCs, Matrix.mul_assoc]
  change frobSq (C * Q) = frobSq (Pi * Q * C) + frobSq (C * Q * C)
  conv_lhs => rw [hsplit]
  rw [frobSq_add, ho, hsym_off]; ring

theorem quad_proj_sandwich {d : ℕ} {Pi Q : Matrix (Fin d) (Fin d) ℝ}
    (hPis : Pi.IsSymm) (hPii : Pi * Pi = Pi) (hQ : Q.IsSymm) :
    Matrix.trace ((1 - Pi) * (Q * Q)) ≤ frobSq (Q - Pi * Q * Pi) ∧
    frobSq (Q - Pi * Q * Pi) ≤ 2 * Matrix.trace ((1 - Pi) * (Q * Q)) := by
  rw [← frobSq_proj_symm_eq hPis hPii hQ,
      quad_proj_block_decomp hPis hPii hQ,
      comp_proj_block_decomp hPis hPii hQ]
  have h1 := frobSq_nonneg (Pi * Q * (1 - Pi))
  have h2 := frobSq_nonneg ((1 - Pi) * Q * (1 - Pi))
  constructor <;> linarith

theorem sum_quad_proj_le {m d : ℕ} {Pi : Matrix (Fin d) (Fin d) ℝ}
    (hPis : Pi.IsSymm) (hPii : Pi * Pi = Pi)
    (Q : Fin m → Matrix (Fin d) (Fin d) ℝ) (hQ : ∀ j, (Q j).IsSymm) :
    ∑ j : Fin m, frobSq (Q j - Pi * Q j * Pi) ≤
      2 * Matrix.trace ((1 - Pi) * ∑ j : Fin m, Q j * Q j) := by
  calc ∑ j : Fin m, frobSq (Q j - Pi * Q j * Pi)
      ≤ ∑ j : Fin m, 2 * Matrix.trace ((1 - Pi) * (Q j * Q j)) :=
          Finset.sum_le_sum fun j _ => (quad_proj_sandwich hPis hPii (hQ j)).2
    _ = 2 * ∑ j : Fin m, Matrix.trace ((1 - Pi) * (Q j * Q j)) := by rw [← Finset.mul_sum]
    _ = 2 * Matrix.trace (∑ j : Fin m, (1 - Pi) * (Q j * Q j)) := by
          congr 1; simp [Matrix.trace_sum]
    _ = 2 * Matrix.trace ((1 - Pi) * ∑ j : Fin m, Q j * Q j) := by rw [Finset.mul_sum]

lemma quad_form_sq_le {d : ℕ} (E : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    (dotProduct x (E.mulVec x)) ^ 2 ≤ frobSq E * (∑ i : Fin d, (x i) ^ 2) ^ 2 := by
  have hrew : dotProduct x (E.mulVec x) =
      ∑ p : Fin d × Fin d, E p.1 p.2 * (x p.1 * x p.2) := by
    rw [Fintype.sum_prod_type]
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
  rw [hrew]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
    (fun p => E p.1 p.2) (fun p => x p.1 * x p.2)
  have hE : ∑ p : Fin d × Fin d, (E p.1 p.2) ^ 2 = frobSq E := by
    rw [Fintype.sum_prod_type]; rfl
  have hx : ∑ p : Fin d × Fin d, (x p.1 * x p.2) ^ 2 = (∑ i : Fin d, (x i) ^ 2) ^ 2 := by
    rw [Fintype.sum_prod_type]
    calc ∑ i : Fin d, ∑ j : Fin d, (x i * x j) ^ 2
        = ∑ i : Fin d, (x i) ^ 2 * ∑ j : Fin d, (x j) ^ 2 := by
            congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext j; ring
      _ = (∑ i : Fin d, (x i) ^ 2) * (∑ j : Fin d, (x j) ^ 2) := by rw [← Finset.sum_mul]
      _ = (∑ i : Fin d, (x i) ^ 2) ^ 2 := by ring
  rw [hE, hx] at hcs
  exact hcs

def quadEnergy {m d : ℕ} (Q : Fin m → Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ j : Fin m, Q j * Q j

lemma quadEnergy_isHermitian {m d : ℕ} (Q : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (hQ : ∀ j, (Q j).IsSymm) : (quadEnergy Q).IsHermitian := by
  rw [Matrix.IsHermitian]
  change (∑ j : Fin m, Q j * Q j)ᵀ = ∑ j : Fin m, Q j * Q j
  rw [Matrix.transpose_sum]; exact Finset.sum_congr rfl fun j _ => by rw [Matrix.transpose_mul, (hQ j).eq]

lemma quadEnergy_posSemidef {m d : ℕ} (Q : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (hQ : ∀ j, (Q j).IsSymm) : (quadEnergy Q).PosSemidef := by
  refine ⟨quadEnergy_isHermitian Q hQ, fun x => ?_⟩
  simp only [star_trivial]
  have hsum : dotProduct x ((quadEnergy Q).mulVec x) =
      ∑ j : Fin m, dotProduct x ((Q j * Q j).mulVec x) := by
    simp only [quadEnergy, dotProduct, Matrix.mulVec, Matrix.sum_apply, Finset.sum_mul,
      Finset.mul_sum]
    calc ∑ i : Fin d, ∑ l : Fin d, ∑ j : Fin m, x i * ((Q j * Q j) i l * x l)
        = ∑ i : Fin d, ∑ j : Fin m, ∑ l : Fin d, x i * ((Q j * Q j) i l * x l) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j : Fin m, ∑ i : Fin d, ∑ l : Fin d, x i * ((Q j * Q j) i l * x l) :=
            Finset.sum_comm
  rw [hsum]
  refine Finset.sum_nonneg fun j _ => ?_
  have : dotProduct x ((Q j * Q j).mulVec x) = dotProduct ((Q j).mulVec x) ((Q j).mulVec x) := by
    calc dotProduct x ((Q j * Q j).mulVec x)
        = dotProduct x ((Q j).mulVec ((Q j).mulVec x)) := by rw [Matrix.mulVec_mulVec]
      _ = dotProduct ((Q j)ᵀ.mulVec x) ((Q j).mulVec x) := by
            let y := (Q j).mulVec x
            change dotProduct x ((Q j).mulVec y) = dotProduct ((Q j)ᵀ.mulVec x) y
            simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
      _ = dotProduct ((Q j).mulVec x) ((Q j).mulVec x) := by rw [(hQ j).eq]
  rw [this]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-! ### Closed-Form Eigendecomposition Helpers -/

/-- Real matrix spectral theorem expanded entrywise via `hM.spectral_theorem`. -/
lemma spectral_entrywise {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    (p : Equiv.Perm (Fin d)) :
    let U : Matrix (Fin d) (Fin d) ℝ := fun i j => hM.eigenvectorBasis (p j) i
    let lam : Fin d → ℝ := fun i => hM.eigenvalues (p i)
    M = U * Matrix.diagonal lam * Uᵀ := by
  intro U lam
  have hspec := hM.spectral_theorem
  ext i j
  have hij := congrFun (congrFun hspec i) j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    Matrix.star_apply, star_trivial, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.IsHermitian.eigenvectorUnitary_apply, U, lam] at hij ⊢
  rw [hij]
  exact (Equiv.sum_comp p (fun l =>
    hM.eigenvectorBasis l i * hM.eigenvalues l * hM.eigenvectorBasis l j)).symm

lemma eig_orthonormal_mul {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    (p : Equiv.Perm (Fin d)) :
    let U : Matrix (Fin d) (Fin d) ℝ := fun i j => hM.eigenvectorBasis (p j) i
    Uᵀ * U = 1 := by
  intro U; ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.one_apply]
  have horth := hM.eigenvectorBasis.orthonormal
  have hin : (∑ i : Fin d, hM.eigenvectorBasis (p a) i * hM.eigenvectorBasis (p b) i) =
      @inner ℝ _ _ (hM.eigenvectorBasis (p a)) (hM.eigenvectorBasis (p b)) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  rw [hin]
  by_cases hab : a = b
  · subst hab; rw [real_inner_self_eq_norm_sq, horth.1 _, one_pow]; simp
  · rw [horth.2 (fun h => hab (p.injective h))]; simp [hab]

noncomputable def descPerm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) :
    Equiv.Perm (Fin d) :=
  Tuple.sort (fun i : Fin d => -hM.eigenvalues i)

noncomputable def lamSorted {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    (i : Fin d) : ℝ :=
  hM.eigenvalues (descPerm hM i)

noncomputable def eigVecSorted {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => hM.eigenvectorBasis (descPerm hM j) i

lemma eigVecSorted_transpose_mul_self {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) :
    (eigVecSorted hM)ᵀ * eigVecSorted hM = 1 :=
  eig_orthonormal_mul hM (descPerm hM)

lemma eigVecSorted_mul_transpose {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) :
    eigVecSorted hM * (eigVecSorted hM)ᵀ = 1 :=
  Matrix.mul_eq_one_comm.mp (eigVecSorted_transpose_mul_self hM)

lemma eigVecSorted_spectral {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) :
    M = eigVecSorted hM * Matrix.diagonal (lamSorted hM) * (eigVecSorted hM)ᵀ :=
  spectral_entrywise hM (descPerm hM)

noncomputable def tailSum {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) (k : ℕ) : ℝ :=
  ∑ i : Fin d, if k ≤ i.val then lamSorted hM i else 0

noncomputable def optProj {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) (k : ℕ) :
    Matrix (Fin k) (Fin d) ℝ :=
  fun a j => if ha : a.val < d then eigVecSorted hM j ⟨a.val, ha⟩ else 0

theorem optProj_orthonormal {d k : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    (hkd : k ≤ d) : optProj hM k * (optProj hM k)ᵀ = 1 := by
  have hu := eigVecSorted_transpose_mul_self hM
  ext a b
  have ha : a.val < d := lt_of_lt_of_le a.isLt hkd
  have hb : b.val < d := lt_of_lt_of_le b.isLt hkd
  simp only [Matrix.mul_apply, Matrix.transpose_apply, optProj, ha, hb, ↓reduceDIte,
    Matrix.one_apply]
  have hab := congrFun (congrFun hu ⟨a.val, ha⟩) ⟨b.val, hb⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.mk.injEq,
    Fin.val_inj] at hab
  exact hab

lemma optProj_rank_le {d k : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) :
    Matrix.rank (optProj hM k) ≤ k := by
  simpa using Matrix.rank_le_card_height (optProj hM k)

lemma optProj_proj_isSymm {d k : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) :
    ((optProj hM k)ᵀ * optProj hM k).IsSymm := by
  change ((optProj hM k)ᵀ * optProj hM k)ᵀ = (optProj hM k)ᵀ * optProj hM k
  simp [Matrix.transpose_mul]

lemma optProj_proj_idem {d k : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    (hkd : k ≤ d) :
    ((optProj hM k)ᵀ * optProj hM k) * ((optProj hM k)ᵀ * optProj hM k) =
      (optProj hM k)ᵀ * optProj hM k := by
  calc ((optProj hM k)ᵀ * optProj hM k) * ((optProj hM k)ᵀ * optProj hM k)
      = (optProj hM k)ᵀ * (optProj hM k * (optProj hM k)ᵀ) * optProj hM k := by
          simp [Matrix.mul_assoc]
    _ = (optProj hM k)ᵀ * optProj hM k := by rw [optProj_orthonormal hM hkd, Matrix.mul_one]

lemma optProj_proj_eq {d k : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    (hkd : k ≤ d) :
    (optProj hM k)ᵀ * optProj hM k =
      eigVecSorted hM * Matrix.diagonal (fun i : Fin d => if i.val < k then (1 : ℝ) else 0) *
        (eigVecSorted hM)ᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, optProj,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  trans ∑ l ∈ Finset.univ.filter (fun l : Fin d => l.val < k),
      eigVecSorted hM i l * eigVecSorted hM j l
  · refine Finset.sum_bij (fun a _ => (⟨a.val, lt_of_lt_of_le a.isLt hkd⟩ : Fin d))
      (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun l hl => ⟨⟨l.val, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun a _ => by simp [lt_of_lt_of_le a.isLt hkd])
  · rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun l _ => by by_cases h : l.val < k <;> simp [h]

theorem trace_comp_optProj_eq_tailSum {d k : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    (hkd : k ≤ d) :
    Matrix.trace ((1 - (optProj hM k)ᵀ * optProj hM k) * M) = tailSum hM k := by
  let U := eigVecSorted hM
  let Dc := Matrix.diagonal (fun i : Fin d => if k ≤ i.val then (1 : ℝ) else 0)
  let Dl := Matrix.diagonal (lamSorted hM)
  have hUU : U * Uᵀ = 1 := eigVecSorted_mul_transpose hM
  have hUtU : Uᵀ * U = 1 := eigVecSorted_transpose_mul_self hM
  have hcomp : 1 - (optProj hM k)ᵀ * optProj hM k = U * Dc * Uᵀ := by
    rw [optProj_proj_eq hM hkd]
    calc 1 - U * Matrix.diagonal (fun i : Fin d => if i.val < k then (1 : ℝ) else 0) * Uᵀ
        = U * (1 - Matrix.diagonal (fun i : Fin d => if i.val < k then (1 : ℝ) else 0)) * Uᵀ := by
            simp [Matrix.mul_sub, Matrix.sub_mul, hUU]
      _ = U * Dc * Uᵀ := by
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij
              by_cases h : i.val < k <;> simp [Dc, h, not_le_of_gt, le_of_not_gt]
            · simp [Dc, hij]
  have hspec : M = U * Dl * Uᵀ := eigVecSorted_spectral hM
  rw [hcomp]; conv_lhs => rw [hspec]
  calc Matrix.trace (U * Dc * Uᵀ * (U * Dl * Uᵀ))
      = Matrix.trace ((U * Dc * (Uᵀ * U) * Dl) * Uᵀ) := by simp [Matrix.mul_assoc]
    _ = Matrix.trace (Uᵀ * (U * Dc * Dl)) := by rw [hUtU, Matrix.mul_one, Matrix.trace_mul_comm]
    _ = Matrix.trace ((Uᵀ * U) * (Dc * Dl)) := by simp [Matrix.mul_assoc]
    _ = Matrix.trace (Dc * Dl) := by rw [hUtU, Matrix.one_mul]
    _ = tailSum hM k := by
          simp [Dc, Dl, tailSum, Matrix.trace, Matrix.diag, Matrix.diagonal_mul_diagonal]

theorem projected_quad_spectral_bound {m d k : ℕ}
    (Q : Fin m → Matrix (Fin d) (Fin d) ℝ) (hQ : ∀ j, (Q j).IsSymm) (hkd : k ≤ d) :
    let hM := quadEnergy_isHermitian Q hQ
    let P := optProj hM k
    P * Pᵀ = 1 ∧ Matrix.rank P ≤ k ∧
    ∀ x : Fin d → ℝ,
      ∑ j : Fin m,
        (dotProduct x ((Q j).mulVec x) -
          ∑ α : QuadIdx k, coeffOfSymm (P * Q j * Pᵀ) α * phi2 k (P.mulVec x) α) ^ 2 ≤
        2 * (∑ i : Fin d, (x i) ^ 2) ^ 2 * tailSum hM k := by
  intro hM P
  let Pi := Pᵀ * P
  refine ⟨optProj_orthonormal hM hkd, optProj_rank_le hM, fun x => ?_⟩
  have hterm : ∀ j : Fin m,
      (dotProduct x ((Q j).mulVec x) -
        ∑ α : QuadIdx k, coeffOfSymm (P * Q j * Pᵀ) α * phi2 k (P.mulVec x) α) ^ 2 ≤
      frobSq (Q j - Pi * Q j * Pi) * (∑ i : Fin d, (x i) ^ 2) ^ 2 := by
    intro j
    rw [phi2_projected_recovers_quad (hQ j) P x]
    have hsub : dotProduct x ((Q j).mulVec x) - dotProduct x ((Pi * Q j * Pi).mulVec x) =
        dotProduct x ((Q j - Pi * Q j * Pi).mulVec x) := by
      simp [Matrix.sub_mulVec, dotProduct_sub]
    rw [hsub]
    exact quad_form_sq_le (Q j - Pi * Q j * Pi) x
  calc ∑ j : Fin m, _
      ≤ ∑ j : Fin m, frobSq (Q j - Pi * Q j * Pi) * (∑ i : Fin d, (x i) ^ 2) ^ 2 :=
          Finset.sum_le_sum fun j _ => hterm j
    _ = (∑ j : Fin m, frobSq (Q j - Pi * Q j * Pi)) * (∑ i : Fin d, (x i) ^ 2) ^ 2 := by
          rw [← Finset.sum_mul]
    _ ≤ (2 * Matrix.trace ((1 - Pi) * quadEnergy Q)) * (∑ i : Fin d, (x i) ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (sum_quad_proj_le (optProj_proj_isSymm hM) (optProj_proj_idem hM hkd) Q hQ)
            (sq_nonneg _)
    _ = 2 * (∑ i : Fin d, (x i) ^ 2) ^ 2 * tailSum hM k := by
          rw [trace_comp_optProj_eq_tailSum hM hkd]; ring

theorem projected_quad_exact_of_tail_zero {m d k : ℕ}
    (Q : Fin m → Matrix (Fin d) (Fin d) ℝ) (hQ : ∀ j, (Q j).IsSymm) (hkd : k ≤ d)
    (htail : tailSum (quadEnergy_isHermitian Q hQ) k = 0) (x : Fin d → ℝ) (j : Fin m) :
    let P := optProj (quadEnergy_isHermitian Q hQ) k
    ∑ α : QuadIdx k, coeffOfSymm (P * Q j * Pᵀ) α * phi2 k (P.mulVec x) α =
      dotProduct x ((Q j).mulVec x) := by
  intro P
  have hb := (projected_quad_spectral_bound Q hQ hkd).2.2 x
  rw [htail, mul_zero] at hb
  have hsum0 : ∑ j' : Fin m,
      (dotProduct x ((Q j').mulVec x) -
        ∑ α : QuadIdx k, coeffOfSymm (P * Q j' * Pᵀ) α * phi2 k (P.mulVec x) α) ^ 2 = 0 :=
    le_antisymm hb (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
    hsum0 j (Finset.mem_univ j)
  linarith [sq_eq_zero_iff.mp hj0]

/-! ### Exact Global Minimum for Single Symmetric `Q` (Sorted by `|λ_i(Q)|`) -/

noncomputable def absDescPerm {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsHermitian) :
    Equiv.Perm (Fin d) :=
  Tuple.sort (fun i : Fin d => -(hQ.eigenvalues i) ^ 2)

noncomputable def eigVecAbsSorted {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsHermitian) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => hQ.eigenvectorBasis (absDescPerm hQ j) i

noncomputable def eigAbsSorted {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsHermitian)
    (i : Fin d) : ℝ :=
  hQ.eigenvalues (absDescPerm hQ i)

noncomputable def sqTailSum {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsHermitian) (k : ℕ) : ℝ :=
  ∑ i : Fin d, if k ≤ i.val then (eigAbsSorted hQ i) ^ 2 else 0

noncomputable def optProjAbs {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsHermitian) (k : ℕ) :
    Matrix (Fin k) (Fin d) ℝ :=
  fun a j => if ha : a.val < d then eigVecAbsSorted hQ j ⟨a.val, ha⟩ else 0

theorem single_quad_optProj_global_min {d k : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsSymm) (hkd : k ≤ d) :
    let hH : Q.IsHermitian := hQ
    let Popt := optProjAbs hH k
    Popt * Poptᵀ = 1 ∧ Matrix.rank Popt ≤ k ∧
    frobSq (Q - (Poptᵀ * Popt) * Q * (Poptᵀ * Popt)) = sqTailSum hH k ∧
    ∀ P : Matrix (Fin k) (Fin d) ℝ, P * Pᵀ = 1 →
      sqTailSum hH k ≤ frobSq (Q - (Pᵀ * P) * Q * (Pᵀ * P)) := by
  intro hH Popt
  let U := eigVecAbsSorted hH
  let Dp := Matrix.diagonal (fun i : Fin d => if i.val < k then (1 : ℝ) else 0)
  let Dc := Matrix.diagonal (fun i : Fin d => if k ≤ i.val then (1 : ℝ) else 0)
  let Dq := Matrix.diagonal (eigAbsSorted hH)
  let Dq2 := Matrix.diagonal (fun i : Fin d => (eigAbsSorted hH i) ^ 2)
  have hUtU : Uᵀ * U = 1 := eig_orthonormal_mul hH (absDescPerm hH)
  have hUU : U * Uᵀ = 1 := Matrix.mul_eq_one_comm.mp hUtU
  have hPopt_orth : Popt * Poptᵀ = 1 := by
    ext a b
    have ha : a.val < d := lt_of_lt_of_le a.isLt hkd
    have hb : b.val < d := lt_of_lt_of_le b.isLt hkd
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Popt, optProjAbs, ha, hb, ↓reduceDIte,
      Matrix.one_apply]
    have hab := congrFun (congrFun hUtU ⟨a.val, ha⟩) ⟨b.val, hb⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.mk.injEq,
      Fin.val_inj] at hab
    exact hab
  have hPopt_proj : Poptᵀ * Popt = U * Dp * Uᵀ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Popt, optProjAbs,
      Dp, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    trans ∑ l ∈ Finset.univ.filter (fun l : Fin d => l.val < k), U i l * U j l
    · refine Finset.sum_bij (fun a _ => (⟨a.val, lt_of_lt_of_le a.isLt hkd⟩ : Fin d))
        (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun l hl => ⟨⟨l.val, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun a _ => by simp [U, eigVecAbsSorted, lt_of_lt_of_le a.isLt hkd])
    · rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun l _ => by by_cases h : l.val < k <;> simp [h]
  have hQ_spec : Q = U * Dq * Uᵀ := spectral_entrywise hH (absDescPerm hH)
  have hQ2_spec : Q * Q = U * Dq2 * Uᵀ := by
    calc Q * Q = U * Dq * (Uᵀ * U) * Dq * Uᵀ := by
            conv_lhs => rw [hQ_spec]
            simp only [Matrix.mul_assoc]
      _ = U * (Dq * Dq) * Uᵀ := by rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Dq2 * Uᵀ := by congr 2; simp [Dq, Dq2, Matrix.diagonal_mul_diagonal, sq]
  have hcomp : 1 - Poptᵀ * Popt = U * Dc * Uᵀ := by
    rw [hPopt_proj]
    calc 1 - U * Dp * Uᵀ = U * (1 - Dp) * Uᵀ := by simp [Matrix.mul_sub, Matrix.sub_mul, hUU]
      _ = U * Dc * Uᵀ := by
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij; by_cases hi : i.val < k <;> simp [Dp, Dc, hi, not_le_of_gt, le_of_not_gt]
            · simp [Dp, Dc, hij]
  have hcomm : (Poptᵀ * Popt) * Q = Q * (Poptᵀ * Popt) := by
    rw [hPopt_proj, hQ_spec]
    calc U * Dp * Uᵀ * (U * Dq * Uᵀ)
        = U * Dp * (Uᵀ * U) * Dq * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (Dp * Dq) * Uᵀ := by rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * (Dq * Dp) * Uᵀ := by
            congr 2; simp [Dp, Dq, Matrix.diagonal_mul_diagonal, mul_comm]
      _ = U * Dq * (Uᵀ * U) * Dp * Uᵀ := by rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Dq * Uᵀ * (U * Dp * Uᵀ) := by simp only [Matrix.mul_assoc]
  have hPopt_s : (Poptᵀ * Popt).IsSymm := by
    change (Poptᵀ * Popt)ᵀ = Poptᵀ * Popt; simp [Matrix.transpose_mul]
  have hPopt_i : (Poptᵀ * Popt) * (Poptᵀ * Popt) = Poptᵀ * Popt := by
    calc (Poptᵀ * Popt) * (Poptᵀ * Popt) = Poptᵀ * (Popt * Poptᵀ) * Popt := by simp [Matrix.mul_assoc]
      _ = Poptᵀ * Popt := by rw [hPopt_orth, Matrix.mul_one]
  refine ⟨hPopt_orth, by simpa using Matrix.rank_le_card_height Popt, ?_, ?_⟩
  · have hoff : (Poptᵀ * Popt) * Q * (1 - Poptᵀ * Popt) = 0 := by
      rw [hcomm, Matrix.mul_assoc, show (Poptᵀ * Popt) * (1 - Poptᵀ * Popt) = 0 by
        simp [Matrix.mul_sub, hPopt_i], Matrix.mul_zero]
    rw [quad_proj_block_decomp hPopt_s hPopt_i hQ, hoff,
        show frobSq (0 : Matrix (Fin d) (Fin d) ℝ) = 0 by simp [frobSq]]
    have htr_eq : Matrix.trace ((1 - Poptᵀ * Popt) * (Q * Q)) = sqTailSum hH k := by
      rw [hcomp, hQ2_spec]
      calc Matrix.trace (U * Dc * Uᵀ * (U * Dq2 * Uᵀ))
          = Matrix.trace ((U * Dc * (Uᵀ * U) * Dq2) * Uᵀ) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Uᵀ * (U * (Dc * Dq2))) := by
              rw [hUtU, Matrix.mul_one, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Dc * Dq2) := by
              rw [show Uᵀ * (U * (Dc * Dq2)) = (Uᵀ * U) * (Dc * Dq2) by simp only [Matrix.mul_assoc],
                  hUtU, Matrix.one_mul]
        _ = sqTailSum hH k := by
              simp [Dc, Dq2, sqTailSum, Matrix.trace, Matrix.diag, Matrix.diagonal_mul_diagonal]
    rw [← htr_eq, ← frobSq_proj_symm_eq hPopt_s hPopt_i hQ,
        comp_proj_block_decomp hPopt_s hPopt_i hQ, hoff]
    simp [frobSq]
  · intro P hPP
    have hPs : (Pᵀ * P).IsSymm := by
      change (Pᵀ * P)ᵀ = Pᵀ * P; simp [Matrix.transpose_mul]
    have hPi : (Pᵀ * P) * (Pᵀ * P) = Pᵀ * P := by
      calc (Pᵀ * P) * (Pᵀ * P) = Pᵀ * (P * Pᵀ) * P := by simp [Matrix.mul_assoc]
        _ = Pᵀ * P := by rw [hPP, Matrix.mul_one]
    have htr : Matrix.trace (Pᵀ * P) ≤ (k : ℝ) := by
      calc Matrix.trace (Pᵀ * P) = Matrix.trace (P * Pᵀ) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (1 : Matrix (Fin k) (Fin k) ℝ) := by rw [hPP]
        _ = (k : ℝ) := by simp [Matrix.trace]
        _ ≤ (k : ℝ) := le_rfl
    let A := Uᵀ * (Pᵀ * P) * U
    have hdiag_range : ∀ i : Fin d, 0 ≤ A i i ∧ A i i ≤ 1 := by
      intro i
      have hAs : Aᵀ = A := by simp [A, Matrix.transpose_mul, hPs.eq, Matrix.mul_assoc]
      have hAi : A * A = A := by
        calc A * A = Uᵀ * (Pᵀ * P) * (U * Uᵀ) * (Pᵀ * P) * U := by simp only [A, Matrix.mul_assoc]
          _ = Uᵀ * ((Pᵀ * P) * (Pᵀ * P)) * U := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = A := by simp [A, hPi]
      have hsq : A i i = ∑ j : Fin d, (A i j) ^ 2 := by
        have := congrFun (congrFun hAi i) i
        simp only [Matrix.mul_apply] at this
        rw [← this]; congr 1; ext j
        have hji : A j i = A i j := by
          have := congrFun (congrFun hAs i) j; simpa [Matrix.transpose_apply] using this
        rw [hji]; ring
      have hle : (A i i) ^ 2 ≤ A i i := by
        have hs := Finset.single_le_sum (fun j _ => sq_nonneg (A i j)) (Finset.mem_univ i)
        linarith
      exact ⟨by rw [hsq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _, by nlinarith⟩
    have htrA : ∑ i : Fin d, A i i ≤ (k : ℝ) := by
      have : ∑ i : Fin d, A i i = Matrix.trace A := rfl
      rw [this]
      calc Matrix.trace (Uᵀ * (Pᵀ * P) * U)
          = Matrix.trace (U * (Uᵀ * (Pᵀ * P))) := by rw [Matrix.trace_mul_comm]
        _ = Matrix.trace ((U * Uᵀ) * (Pᵀ * P)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Pᵀ * P) := by rw [hUU, Matrix.one_mul]
        _ ≤ (k : ℝ) := htr
    have htrQ2 : Matrix.trace ((1 - Pᵀ * P) * (Q * Q)) =
        ∑ i : Fin d, (1 - A i i) * (eigAbsSorted hH i) ^ 2 := by
      rw [hQ2_spec]
      calc Matrix.trace ((1 - Pᵀ * P) * (U * Dq2 * Uᵀ))
          = Matrix.trace (Uᵀ * ((1 - Pᵀ * P) * (U * Dq2))) := by
              rw [show (1 - Pᵀ * P) * (U * Dq2 * Uᵀ) = ((1 - Pᵀ * P) * (U * Dq2)) * Uᵀ by
                simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
        _ = Matrix.trace ((Uᵀ * (1 - Pᵀ * P) * U) * Dq2) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((1 - A) * Dq2) := by
              rw [show Uᵀ * (1 - Pᵀ * P) * U = 1 - A by
                simp [A, Matrix.mul_sub, Matrix.sub_mul, hUtU]]
        _ = ∑ i : Fin d, (1 - A i i) * (eigAbsSorted hH i) ^ 2 := by
              simp [Dq2, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
    have hkf : sqTailSum hH k ≤ Matrix.trace ((1 - Pᵀ * P) * (Q * Q)) := by
      rw [htrQ2, sqTailSum]
      have hanti : Antitone (fun i : Fin d => (eigAbsSorted hH i) ^ 2) := by
        intro i j hij
        have hm : -(hH.eigenvalues (absDescPerm hH i)) ^ 2 ≤
            -(hH.eigenvalues (absDescPerm hH j)) ^ 2 :=
          Tuple.monotone_sort (fun t : Fin d => -(hH.eigenvalues t) ^ 2) hij
        change (hH.eigenvalues (absDescPerm hH j)) ^ 2 ≤ (hH.eigenvalues (absDescPerm hH i)) ^ 2
        linarith
      by_cases hkd' : k < d
      · let t : ℝ := (eigAbsSorted hH ⟨k, hkd'⟩) ^ 2
        have ht : 0 ≤ t := sq_nonneg _
        have hdiff : ∑ i : Fin d, (1 - A i i) * (eigAbsSorted hH i) ^ 2 -
            ∑ i : Fin d, (if k ≤ i.val then (eigAbsSorted hH i) ^ 2 else 0) =
            ∑ i : Fin d, ((if i.val < k then (1 : ℝ) else 0) - A i i) * ((eigAbsSorted hH i) ^ 2 - t) +
            t * ((∑ i : Fin d, (if i.val < k then (1 : ℝ) else 0)) - ∑ i : Fin d, A i i) := by
          rw [← Finset.sum_sub_distrib]
          have hterm : ∀ i : Fin d,
              (1 - A i i) * (eigAbsSorted hH i) ^ 2 -
                (if k ≤ i.val then (eigAbsSorted hH i) ^ 2 else 0) =
              ((if i.val < k then (1 : ℝ) else 0) - A i i) * ((eigAbsSorted hH i) ^ 2 - t) +
              t * ((if i.val < k then (1 : ℝ) else 0) - A i i) := by
            intro i; by_cases hi : i.val < k <;> simp [hi, not_le_of_gt, le_of_not_gt] <;> ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
        have hnn1 : 0 ≤ ∑ i : Fin d,
            ((if i.val < k then (1 : ℝ) else 0) - A i i) * ((eigAbsSorted hH i) ^ 2 - t) :=
          Finset.sum_nonneg fun i _ => by
            obtain ⟨h0, h1⟩ := hdiag_range i
            by_cases hi : i.val < k
            · have hge : t ≤ (eigAbsSorted hH i) ^ 2 :=
                hanti (show i ≤ ⟨k, hkd'⟩ from Fin.le_def.mpr (le_of_lt hi))
              simp only [hi, ↓reduceIte]; exact mul_nonneg (by linarith) (by linarith)
            · have hle : (eigAbsSorted hH i) ^ 2 ≤ t :=
                hanti (show ⟨k, hkd'⟩ ≤ i from Fin.le_def.mpr (le_of_not_gt hi))
              simp only [hi, ↓reduceIte]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        have hcount : ∑ i : Fin d, (if i.val < k then (1 : ℝ) else 0) = (k : ℝ) := by
          have hcard : (Finset.univ.filter (fun i : Fin d => i.val < k)).card = k := by
            have hbij : (Finset.univ.filter (fun i : Fin d => i.val < k)).card =
                (Finset.univ : Finset (Fin k)).card :=
              Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k))
                (fun _ _ => Finset.mem_univ _)
                (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun j _ => ⟨⟨j.val, lt_trans j.isLt hkd'⟩, by simp [j.isLt], Fin.ext rfl⟩)
            simpa using hbij
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
        have hnn2 : 0 ≤ t * ((∑ i : Fin d, (if i.val < k then (1 : ℝ) else 0)) - ∑ i : Fin d, A i i) := by
          rw [hcount]; exact mul_nonneg ht (by linarith)
        linarith
      · rw [Finset.sum_eq_zero fun i _ => by simp [show ¬ k ≤ i.val by omega]]
        exact Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [(hdiag_range i).2]) (sq_nonneg _)
    exact le_trans hkf (quad_proj_sandwich hPs hPi hQ).1

/-! ## Section 3: Exact `d × d` Kurtosis-3 Recovery (No `d² × d²` Lifting!) -/

noncomputable def k3Val : Fin 3 → ℝ
  | 0 => -Real.sqrt 3
  | 1 => 0
  | 2 => Real.sqrt 3

noncomputable def k3Prob : Fin 3 → ℝ
  | 0 => 1 / 6
  | 1 => 2 / 3
  | 2 => 1 / 6

lemma k3_sum_prob : ∑ c : Fin 3, k3Prob c = 1 := by
  rw [Fin.sum_univ_three]; norm_num [k3Prob]

lemma k3_m1 : ∑ c : Fin 3, k3Prob c * k3Val c = 0 := by
  rw [Fin.sum_univ_three]; simp [k3Prob, k3Val]

lemma k3_m2 : ∑ c : Fin 3, k3Prob c * (k3Val c) ^ 2 = 1 := by
  rw [Fin.sum_univ_three]
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp [k3Prob, k3Val, hs]; norm_num

lemma k3_m3 : ∑ c : Fin 3, k3Prob c * (k3Val c) ^ 3 = 0 := by
  rw [Fin.sum_univ_three]; simp [k3Prob, k3Val]; ring

lemma k3_m4 : ∑ c : Fin 3, k3Prob c * (k3Val c) ^ 4 = 3 := by
  rw [Fin.sum_univ_three]
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 : (Real.sqrt 3) ^ 4 = 9 := by nlinarith
  have h4n : (-Real.sqrt 3) ^ 4 = 9 := by ring_nf; exact h4
  simp [k3Prob, k3Val, h4, h4n]; norm_num

noncomputable def k3Exp {d : ℕ} (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ∑ ω : Fin d → Fin 3, (∏ i : Fin d, k3Prob (ω i)) * f (fun i => k3Val (ω i))

lemma k3Exp_const {d : ℕ} (c : ℝ) : k3Exp (fun _ : Fin d → ℝ => c) = c := by
  unfold k3Exp
  rw [← Finset.sum_mul]
  have hprod : ∑ ω : Fin d → Fin 3, ∏ i : Fin d, k3Prob (ω i) =
      ∏ _i : Fin d, ∑ s : Fin 3, k3Prob s :=
    (Fintype.prod_sum (fun (_ : Fin d) (s : Fin 3) => k3Prob s)).symm
  rw [hprod]; simp [k3_sum_prob]

lemma k3Exp_add {d : ℕ} (f g : (Fin d → ℝ) → ℝ) :
    k3Exp (fun u => f u + g u) = k3Exp f + k3Exp g := by
  simp only [k3Exp, mul_add, Finset.sum_add_distrib]

lemma k3Exp_sub {d : ℕ} (f g : (Fin d → ℝ) → ℝ) :
    k3Exp (fun u => f u - g u) = k3Exp f - k3Exp g := by
  simp only [k3Exp, mul_sub, Finset.sum_sub_distrib]

lemma k3Exp_mul_const {d : ℕ} (c : ℝ) (f : (Fin d → ℝ) → ℝ) :
    k3Exp (fun u => c * f u) = c * k3Exp f := by
  simp only [k3Exp, Finset.mul_sum]; congr 1; ext ω; ring

lemma k3Exp_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin d → ℝ) → ℝ) :
    k3Exp (fun u => ∑ a ∈ s, f a u) = ∑ a ∈ s, k3Exp (f a) := by
  simp only [k3Exp, Finset.mul_sum]; exact Finset.sum_comm

lemma k3Exp_prod {d : ℕ} (g : Fin d → ℝ → ℝ) :
    k3Exp (fun u => ∏ i : Fin d, g i (u i)) =
      ∏ i : Fin d, ∑ c : Fin 3, k3Prob c * g i (k3Val c) := by
  unfold k3Exp
  have h : ∀ ω : Fin d → Fin 3,
      (∏ i : Fin d, k3Prob (ω i)) * (∏ i : Fin d, g i (k3Val (ω i))) =
      ∏ i : Fin d, k3Prob (ω i) * g i (k3Val (ω i)) :=
    fun ω => (Finset.prod_mul_distrib).symm
  simp_rw [h]
  exact (Fintype.prod_sum (fun i c => k3Prob c * g i (k3Val c))).symm

lemma k3Exp_monomial {d : ℕ} (e : Fin d → ℕ) :
    k3Exp (fun u => ∏ i : Fin d, (u i) ^ (e i)) =
      ∏ i : Fin d, ∑ c : Fin 3, k3Prob c * (k3Val c) ^ (e i) :=
  k3Exp_prod (fun _ t => t ^ (e _))

lemma k3Exp_zero_of_odd_deg1 {d : ℕ} (e : Fin d → ℕ) (a : Fin d) (ha : e a = 1 ∨ e a = 3) :
    k3Exp (fun u => ∏ i : Fin d, (u i) ^ (e i)) = 0 := by
  rw [k3Exp_monomial]
  refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
  rcases ha with h1 | h3
  · rw [h1]; simpa using k3_m1
  · rw [h3]; exact k3_m3

lemma indicator_pow_eq {d : ℕ} (u : Fin d → ℝ) (a : Fin d) :
    ∏ i : Fin d, (u i) ^ (if i = a then 1 else 0) = u a := by
  simp [Finset.prod_ite_eq']

lemma k3Exp_coord_1 {d : ℕ} (a : Fin d) : k3Exp (fun u => u a) = 0 := by
  have heq : (fun u : Fin d → ℝ => u a) =
      (fun u => ∏ i : Fin d, (u i) ^ (if i = a then 1 else 0)) := by
    ext u; exact (indicator_pow_eq u a).symm
  rw [heq]; exact k3Exp_zero_of_odd_deg1 _ a (Or.inl (by simp))

lemma k3Exp_coord_2 {d : ℕ} (a b : Fin d) :
    k3Exp (fun u => u a * u b) = if a = b then 1 else 0 := by
  let e : Fin d → ℕ := fun i => (if i = a then 1 else 0) + (if i = b then 1 else 0)
  have heq : (fun u : Fin d → ℝ => u a * u b) = (fun u => ∏ i : Fin d, (u i) ^ (e i)) := by
    ext u
    simp only [e, pow_add, Finset.prod_mul_distrib, indicator_pow_eq]
  rw [heq]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, k3Exp_monomial]
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases h : i = a
    · subst h; simp only [e, ↓reduceIte]; exact k3_m2
    · simp only [e, h, ↓reduceIte, add_zero, pow_zero, mul_one]; exact k3_sum_prob
  · rw [if_neg hab]
    exact k3Exp_zero_of_odd_deg1 e a (Or.inl (by simp [e, hab]))

lemma k3Exp_coord_3 {d : ℕ} (a b c : Fin d) :
    k3Exp (fun u => u a * u b * u c) = 0 := by
  let e : Fin d → ℕ := fun i =>
    (if i = a then 1 else 0) + (if i = b then 1 else 0) + (if i = c then 1 else 0)
  have heq : (fun u : Fin d → ℝ => u a * u b * u c) = (fun u => ∏ i : Fin d, (u i) ^ (e i)) := by
    ext u; simp only [e, pow_add, Finset.prod_mul_distrib, indicator_pow_eq]
  rw [heq]
  by_cases hab : a = b
  · subst hab
    by_cases hac : a = c
    · subst hac; exact k3Exp_zero_of_odd_deg1 e a (Or.inr (by simp [e]))
    · exact k3Exp_zero_of_odd_deg1 e c (Or.inl (by simp [e, Ne.symm hac]))
  · by_cases hac : a = c
    · subst hac; exact k3Exp_zero_of_odd_deg1 e b (Or.inl (by simp [e, Ne.symm hab]))
    · exact k3Exp_zero_of_odd_deg1 e a (Or.inl (by simp [e, hab, hac]))

theorem k3Exp_coord_4 {d : ℕ} (a b p q : Fin d) :
    k3Exp (fun u => u a * u b * u p * u q) =
      (if a = p ∧ b = q then 1 else 0) +
      (if a = q ∧ b = p then 1 else 0) +
      (if a = b ∧ p = q then 1 else 0) := by
  let e : Fin d → ℕ := fun i =>
    (if i = a then 1 else 0) + (if i = b then 1 else 0) +
    (if i = p then 1 else 0) + (if i = q then 1 else 0)
  have heq : (fun u : Fin d → ℝ => u a * u b * u p * u q) =
      (fun u => ∏ i : Fin d, (u i) ^ (e i)) := by
    ext u; simp only [e, pow_add, Finset.prod_mul_distrib, indicator_pow_eq]
  rw [heq]
  have hpair : ∀ x y : Fin d, x ≠ y →
      k3Exp (fun u => ∏ i : Fin d, (u i) ^ ((if i = x then 2 else 0) + (if i = y then 2 else 0))) = 1 := by
    intro x y hxy
    rw [k3Exp_monomial]
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases hix : i = x
    · subst hix; simp only [↓reduceIte, hxy, add_zero]; exact k3_m2
    · by_cases hiy : i = y
      · subst hiy; simp only [hix, ↓reduceIte, zero_add]; exact k3_m2
      · simp only [hix, hiy, ↓reduceIte, add_zero, pow_zero, mul_one]; exact k3_sum_prob
  have hfour : ∀ x : Fin d,
      k3Exp (fun u => ∏ i : Fin d, (u i) ^ (if i = x then 4 else 0)) = 3 := by
    intro x
    rw [k3Exp_monomial]
    calc ∏ i : Fin d, ∑ c : Fin 3, k3Prob c * (k3Val c) ^ (if i = x then 4 else 0)
        = ∏ i : Fin d, if i = x then (3 : ℝ) else 1 := by
            congr 1; ext i; by_cases h : i = x
            · subst h; simp only [↓reduceIte]; exact k3_m4
            · simp only [h, ↓reduceIte, pow_zero, mul_one]; exact k3_sum_prob
      _ = 3 := by simp [Finset.prod_ite_eq']
  by_cases hab : a = b
  · subst hab
    by_cases hpq : p = q
    · subst hpq
      by_cases hap : a = p
      · subst hap
        have : e = fun i => if i = a then 4 else 0 := by
          ext i; by_cases h : i = a <;> simp [e, h]
        rw [this, hfour a]; norm_num
      · have : e = fun i => (if i = a then 2 else 0) + (if i = p then 2 else 0) := by
          ext i; by_cases h1 : i = a
          · subst h1; simp [e, hap]
          · by_cases h2 : i = p
            · subst h2; simp [e, h1]
            · simp [e, h1, h2]
        rw [this, hpair a p hap]; simp [hap]
    · by_cases hap : a = p
      · subst hap
        have hz := k3Exp_zero_of_odd_deg1 e q (Or.inl (by simp [e, Ne.symm hpq]))
        rw [hz]; simp [hpq, Ne.symm hpq]
      · have hz := k3Exp_zero_of_odd_deg1 e p (Or.inl (by simp [e, Ne.symm hap, hpq]))
        rw [hz]; simp [hap, hpq]
  · by_cases hap : a = p
    · subst hap
      by_cases hbq : b = q
      · subst hbq
        have : e = fun i => (if i = a then 2 else 0) + (if i = b then 2 else 0) := by
          ext i; by_cases h1 : i = a
          · subst h1; simp [e, hab]
          · by_cases h2 : i = b
            · subst h2; simp [e, h1]
            · simp [e, h1, h2]
        rw [this, hpair a b hab]; simp [hab]
      · have hz := k3Exp_zero_of_odd_deg1 e b (Or.inl (by simp [e, Ne.symm hab, hbq]))
        rw [hz]
        have hfalse : ¬ (a = q ∧ b = a) := fun h => hab h.2.symm
        simp [hab, hbq, hfalse]
    · by_cases haq : a = q
      · subst haq
        by_cases hbp : b = p
        · subst hbp
          have : e = fun i => (if i = a then 2 else 0) + (if i = b then 2 else 0) := by
            ext i; by_cases h1 : i = a
            · subst h1; simp [e, hab]
            · by_cases h2 : i = b
              · subst h2; simp [e, h1]
              · simp [e, h1, h2]
          rw [this, hpair a b hab]; simp [hab]
        · have hz := k3Exp_zero_of_odd_deg1 e b (Or.inl (by simp [e, Ne.symm hab, hbp]))
          rw [hz]
          have hfalse : ¬ (a = p ∧ b = a) := fun h => hab h.2.symm
          simp [hab, hbp, hfalse]
      · have hz := k3Exp_zero_of_odd_deg1 e a (Or.inl (by simp [e, hab, hap, haq]))
        rw [hz]; simp [hab, hap, haq]

theorem k3_linear_blind_spot {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (a : Fin d) :
    k3Exp (fun u => dotProduct u (Q.mulVec u) * u a) = 0 := by
  have hr : ∀ u : Fin d → ℝ,
      dotProduct u (Q.mulVec u) * u a = ∑ p : Fin d, ∑ q : Fin d, Q p q * (u p * u q * u a) := by
    intro u; simp [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    congr 1; ext p; congr 1; ext q; ring
  simp_rw [hr, k3Exp_sum, k3Exp_mul_const, k3Exp_coord_3, mul_zero, Finset.sum_const_zero]

theorem k3_exact_dd_recovery {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm)
    (s : Fin d → ℝ) (hs : ∀ i, s i ≠ 0) (c : ℝ) (l : Fin d → ℝ) :
    let scale := fun u : Fin d → ℝ => fun i => s i * u i
    let y := fun x : Fin d → ℝ => c + dotProduct l x + dotProduct x (Q.mulVec x)
    let H : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a b =>
      k3Exp (fun u => y (scale u) * (scale u a * scale u b - if a = b then (s a) ^ 2 else 0))
    let SigInv : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun i => ((s i) ^ 2)⁻¹)
    SigInv * H * SigInv = (2 : ℝ) • Q := by
  intro scale y H SigInv
  have hH_entry : ∀ a b : Fin d, H a b = 2 * (s a) ^ 2 * (s b) ^ 2 * Q a b := by
    intro a b
    have hfac : ∀ u : Fin d → ℝ,
        (scale u a * scale u b - if a = b then (s a) ^ 2 else 0) =
        s a * s b * (u a * u b - if a = b then 1 else 0) := by
      intro u; by_cases hab : a = b
      · subst hab; simp [scale]; ring
      · simp [scale, hab]; ring
    have hsplit : ∀ u : Fin d → ℝ,
        y (scale u) * (scale u a * scale u b - if a = b then (s a) ^ 2 else 0) =
        s a * s b * (c * (u a * u b - if a = b then 1 else 0)) +
        s a * s b * (∑ i : Fin d, (l i * s i) * (u i * u a * u b - if a = b then u i else 0)) +
        s a * s b * (∑ p : Fin d, ∑ q : Fin d, (s p * s q * Q p q) *
          (u p * u q * u a * u b - if a = b then u p * u q else 0)) := by
      intro u
      rw [hfac u]
      simp only [y, dotProduct, Matrix.mulVec, scale, add_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · congr 1
        · ring
        · congr 1; ext i; by_cases hab : a = b <;> simp [hab] <;> ring
      · congr 1; ext p; congr 1; ext q; by_cases hab : a = b <;> simp [hab] <;> ring
    change k3Exp (fun u => y (scale u) * (scale u a * scale u b - if a = b then (s a) ^ 2 else 0)) = _
    simp_rw [hsplit]
    rw [k3Exp_add, k3Exp_add, k3Exp_mul_const, k3Exp_mul_const, k3Exp_mul_const]
    have hc0 : k3Exp (fun u => c * (u a * u b - if a = b then 1 else 0)) = 0 := by
      rw [k3Exp_mul_const, k3Exp_sub, k3Exp_coord_2, k3Exp_const]; ring
    have hl0 : k3Exp (fun u => ∑ i : Fin d, (l i * s i) *
        (u i * u a * u b - if a = b then u i else 0)) = 0 := by
      rw [k3Exp_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [k3Exp_mul_const, k3Exp_sub, k3Exp_coord_3]
      by_cases hab : a = b
      · simp [hab, k3Exp_coord_1]
      · simp [hab, k3Exp_const]
    have hq_val : k3Exp (fun u => ∑ p : Fin d, ∑ q : Fin d, (s p * s q * Q p q) *
        (u p * u q * u a * u b - if a = b then u p * u q else 0)) =
        2 * s a * s b * Q a b := by
      rw [k3Exp_sum]
      have hterm : ∀ p q : Fin d,
          k3Exp (fun u => (s p * s q * Q p q) *
            (u p * u q * u a * u b - if a = b then u p * u q else 0)) =
          (s p * s q * Q p q) *
            ((if p = a ∧ q = b then 1 else 0) + (if p = b ∧ q = a then 1 else 0)) := by
        intro p q
        rw [k3Exp_mul_const, k3Exp_sub, k3Exp_coord_4]
        by_cases hab : a = b
        · simp [hab, k3Exp_coord_2]
        · simp [hab, k3Exp_const]
      simp_rw [k3Exp_sum, hterm]
      have hsum1 : ∑ p : Fin d, ∑ q : Fin d,
          (s p * s q * Q p q) * (if p = a ∧ q = b then (1 : ℝ) else 0) =
          s a * s b * Q a b := by
        calc ∑ p : Fin d, ∑ q : Fin d,
              (s p * s q * Q p q) * (if p = a ∧ q = b then (1 : ℝ) else 0)
            = ∑ p : Fin d, ∑ q : Fin d,
                if p = a then (if q = b then s p * s q * Q p q else 0) else 0 :=
                Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
                  by_cases hp : p = a <;> by_cases hq : q = b <;> simp [hp, hq]
          _ = s a * s b * Q a b := by simp
      have hsum2 : ∑ p : Fin d, ∑ q : Fin d,
          (s p * s q * Q p q) * (if p = b ∧ q = a then (1 : ℝ) else 0) =
          s b * s a * Q b a := by
        calc ∑ p : Fin d, ∑ q : Fin d,
              (s p * s q * Q p q) * (if p = b ∧ q = a then (1 : ℝ) else 0)
            = ∑ p : Fin d, ∑ q : Fin d,
                if p = b then (if q = a then s p * s q * Q p q else 0) else 0 :=
                Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
                  by_cases hp : p = b <;> by_cases hq : q = a <;> simp [hp, hq]
          _ = s b * s a * Q b a := by simp
      have hadd : ∀ p q : Fin d,
          (s p * s q * Q p q) * ((if p = a ∧ q = b then (1 : ℝ) else 0) +
            (if p = b ∧ q = a then (1 : ℝ) else 0)) =
          (s p * s q * Q p q) * (if p = a ∧ q = b then (1 : ℝ) else 0) +
          (s p * s q * Q p q) * (if p = b ∧ q = a then (1 : ℝ) else 0) :=
        fun _ _ => by ring
      simp_rw [hadd, Finset.sum_add_distrib]
      have hsym : Q b a = Q a b := by
        have := congrFun (congrFun hQ a) b; simpa [Matrix.transpose_apply] using this
      rw [hsum1, hsum2, hsym]; ring
    have hc0' : s a * s b * k3Exp (fun u => c * (u a * u b - if a = b then 1 else 0)) = 0 := by
      rw [hc0, mul_zero]
    have hl0' : s a * s b * k3Exp (fun u => ∑ i : Fin d, (l i * s i) *
        (u i * u a * u b - if a = b then u i else 0)) = 0 := by
      rw [hl0, mul_zero]
    rw [k3Exp_mul_const (s a * s b), hq_val]
    have hc0'' : k3Exp (fun u => c * (u a * u b - if a = b then 1 else 0)) = 0 := hc0
    rw [k3Exp_mul_const] at hc0''
    rw [hc0'', hl0]; ring
  ext a b
  have hsa : (s a) ^ 2 ≠ 0 := pow_ne_zero 2 (hs a)
  have hsb : (s b) ^ 2 ≠ 0 := pow_ne_zero 2 (hs b)
  simp only [SigInv, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    mul_ite, mul_zero, Finset.sum_ite_eq', hH_entry]
  field_simp [hsa, hsb]; ring

/-! ## Section 4: Concrete Non-Degenerate Witnesses -/

def w1_Q : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![0, 0, 1, 2]
def w1_s : Fin 4 → ℝ := ![10, 10, 1, 1]
def w1_P_pca : Matrix (Fin 2) (Fin 4) ℝ := fun a j => if a.val = j.val then 1 else 0
def w1_P_opt : Matrix (Fin 2) (Fin 4) ℝ := fun a j => if a.val + 2 = j.val then 1 else 0

lemma w1_Q_isSymm : w1_Q.IsSymm := Matrix.isSymm_diagonal _

theorem witness_beats_linear_and_pca :
    Fintype.card (QuadIdx 2) = 5 ∧
    Fintype.card (QuadIdx 4) = 14 ∧
    Fintype.card (QuadIdx 2) < Fintype.card (QuadIdx 4) ∧
    (∀ a : Fin 4, k3Exp (fun u => dotProduct u (w1_Q.mulVec u) * u a) = 0) ∧
    w1_P_pca * w1_P_pcaᵀ = 1 ∧
    w1_P_opt * w1_P_optᵀ = 1 ∧
    frobSq (w1_Q - (w1_P_pcaᵀ * w1_P_pca) * w1_Q * (w1_P_pcaᵀ * w1_P_pca)) = 5 ∧
    frobSq (w1_Q - (w1_P_optᵀ * w1_P_opt) * w1_Q * (w1_P_optᵀ * w1_P_opt)) = 0 ∧
    (∀ x : Fin 4 → ℝ,
      ∑ α : QuadIdx 2,
        coeffOfSymm (w1_P_opt * w1_Q * w1_P_optᵀ) α * phi2 2 (w1_P_opt.mulVec x) α =
      dotProduct x (w1_Q.mulVec x)) ∧
    Matrix.diagonal (fun i => ((w1_s i) ^ 2)⁻¹) *
      Matrix.of (fun a b => k3Exp (fun u =>
        dotProduct (fun i => w1_s i * u i) (w1_Q.mulVec (fun i => w1_s i * u i)) *
          ((w1_s a * u a) * (w1_s b * u b) - if a = b then (w1_s a) ^ 2 else 0))) *
      Matrix.diagonal (fun i => ((w1_s i) ^ 2)⁻¹) = (2 : ℝ) • w1_Q := by
  have h5 : Fintype.card (QuadIdx 2) = 5 := by rw [card_quadIdx_eq]
  have h14 : Fintype.card (QuadIdx 4) = 14 := by rw [card_quadIdx_eq]
  have hrec := k3_exact_dd_recovery w1_Q_isSymm w1_s
    (fun i => by fin_cases i <;> norm_num [w1_s]) 0 0
  have hrec' : Matrix.diagonal (fun i => ((w1_s i) ^ 2)⁻¹) *
      Matrix.of (fun a b => k3Exp (fun u =>
        dotProduct (fun i => w1_s i * u i) (w1_Q.mulVec (fun i => w1_s i * u i)) *
          ((w1_s a * u a) * (w1_s b * u b) - if a = b then (w1_s a) ^ 2 else 0))) *
      Matrix.diagonal (fun i => ((w1_s i) ^ 2)⁻¹) = (2 : ℝ) • w1_Q := by
    simpa [dotProduct] using hrec
  refine ⟨h5, h14, card_quadIdx_strictMono (by norm_num),
    fun a => k3_linear_blind_spot w1_Q a, ?_, ?_, ?_, ?_, ?_, hrec'⟩
  · have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [w1_P_pca, Matrix.mul_apply, Fin.sum_univ_four, hv3]
  · have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [w1_P_opt, Matrix.mul_apply, Fin.sum_univ_four, hv3]
  · have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    simp [frobSq, w1_Q, w1_P_pca, Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, Fin.sum_univ_four, Fin.sum_univ_two, hv3]
    norm_num
  · have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    simp [frobSq, w1_Q, w1_P_opt, Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, Fin.sum_univ_four, Fin.sum_univ_two, hv3]
  · intro x
    rw [phi2_projected_recovers_quad w1_Q_isSymm w1_P_opt x]
    have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    have hmat : (w1_P_optᵀ * w1_P_opt) * w1_Q * (w1_P_optᵀ * w1_P_opt) = w1_Q := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [w1_Q, w1_P_opt, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
          Fin.sum_univ_four, Fin.sum_univ_two, hv3]
    rw [hmat]

def w2_Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![3, 2, 1]
def w2_P : Matrix (Fin 1) (Fin 3) ℝ := fun _ j => if j = 0 then 1 else 0

theorem witness_sharp_sandwich :
    let Pi := w2_Pᵀ * w2_P
    w2_P * w2_Pᵀ = 1 ∧
    Matrix.trace ((1 - Pi) * (w2_Q * w2_Q)) = 5 ∧
    frobSq (w2_Q - Pi * w2_Q * Pi) = 5 ∧
    2 * Matrix.trace ((1 - Pi) * (w2_Q * w2_Q)) = 10 := by
  intro Pi
  have htr : Matrix.trace ((1 - Pi) * (w2_Q * w2_Q)) = 5 := by
    simp [Pi, w2_P, w2_Q, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_three]
    norm_num
  have hfr : frobSq (w2_Q - Pi * w2_Q * Pi) = 5 := by
    simp [frobSq, Pi, w2_P, w2_Q, Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, Fin.sum_univ_three]
    norm_num
  refine ⟨?_, htr, hfr, by linarith⟩
  ext a b; fin_cases a; fin_cases b
  simp [w2_P, Matrix.mul_apply, Fin.sum_univ_three]

theorem projected_quad_address_main :
    (∀ d : ℕ, 2 * Fintype.card (QuadIdx d) = d * (d + 3)) ∧
    (∀ {k d : ℕ}, k < d → Fintype.card (QuadIdx k) < Fintype.card (QuadIdx d)) ∧
    (∀ {m d k : ℕ} (Q : Fin m → Matrix (Fin d) (Fin d) ℝ) (hQ : ∀ j, (Q j).IsSymm)
      (_hkd : k ≤ d),
      let hM := quadEnergy_isHermitian Q hQ
      let P := optProj hM k
      P * Pᵀ = 1 ∧ Matrix.rank P ≤ k ∧
      ∀ x : Fin d → ℝ,
        ∑ j : Fin m,
          (dotProduct x ((Q j).mulVec x) -
            ∑ α : QuadIdx k, coeffOfSymm (P * Q j * Pᵀ) α * phi2 k (P.mulVec x) α) ^ 2 ≤
          2 * (∑ i : Fin d, (x i) ^ 2) ^ 2 * tailSum hM k) ∧
    (∀ {d k : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm) (_hkd : k ≤ d),
      let hH : Q.IsHermitian := hQ
      let Popt := optProjAbs hH k
      Popt * Poptᵀ = 1 ∧ Matrix.rank Popt ≤ k ∧
      frobSq (Q - (Poptᵀ * Popt) * Q * (Poptᵀ * Popt)) = sqTailSum hH k ∧
      ∀ P : Matrix (Fin k) (Fin d) ℝ, P * Pᵀ = 1 →
        sqTailSum hH k ≤ frobSq (Q - (Pᵀ * P) * Q * (Pᵀ * P))) :=
  ⟨two_mul_card_quadIdx, fun h => card_quadIdx_strictMono h,
   fun Q hQ hkd => projected_quad_spectral_bound Q hQ hkd,
   fun hQ hkd => single_quad_optProj_global_min hQ hkd⟩

#print axioms projected_quad_address_main
#print axioms k3_exact_dd_recovery
#print axioms witness_beats_linear_and_pca
#print axioms witness_sharp_sandwich

end ProjectedQuadAddress
