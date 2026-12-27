# Metric-Aligned Projected Degree-2 Addressing: Derivation

Lean: `ProjectedQuadAddress.lean`. Python check: `numeric_check.py`.

## 1. Exact Dimension Formula & Representation

Define `QuadIdx d := Fin d ⊕ { p : Fin d × Fin d // p.1 ≤ p.2 }` and
`phi2 d x = (x_i ; x_i x_j)_{i ≤ j}`.

- `two_mul_card_quadIdx`: `2 * |QuadIdx d| = d * (d + 3)` (exact induction on `d`).
- `card_quadIdx_eq`: `|QuadIdx d| = d + d * (d + 1) / 2` (`525,824` at `d = 1024`, `2,144` at `k = 64` — a `245.3×` reduction).
- `card_quadIdx_strictMono`: `k < d → |QuadIdx k| < |QuadIdx d|`.
- `phi2_recovers_quad`: for any symmetric `Q`, `coeffOfSymm Q` (`0` on linear terms, `Q_ii` on diagonal, `2 Q_ij` on `i < j`) satisfies `∑ α, coeffOfSymm Q α * phi2 k z α = zᵀ Q z` exactly.
- `phi2_projected_recovers_quad`: for any `P ∈ ℝ^{k × d}` with `Π = Pᵀ P`, `phi2 k (P x)` exactly evaluates `xᵀ (Π Q Π) x`.

## 2. Two-Sided Sandwich & Closed-Form Subspace Selection

For any symmetric idempotent `Π` (`Πᵀ = Π`, `Π² = Π`) and symmetric `Q`, decompose
`Q - Π Q Π = (1 - Π) Q Π + Π Q (1 - Π) + (1 - Π) Q (1 - Π)`. The three blocks are pairwise
Frobenius-orthogonal (`quad_proj_block_decomp`), giving:

    ‖Q - Π Q Π‖_F² = 2 ‖Π Q (1 - Π)‖_F² + ‖(1 - Π) Q (1 - Π)‖_F²
    ‖(1 - Π) Q‖_F² =   ‖Π Q (1 - Π)‖_F² + ‖(1 - Π) Q (1 - Π)‖_F² = tr((1 - Π) Q²)

yielding the exact two-sided sandwich (`quad_proj_sandwich`):

    tr((1 - Π) Q²) ≤ ‖Q - Π Q Π‖_F² ≤ 2 · tr((1 - Π) Q²).

- **Multi-output family `{Q_j}` (`projected_quad_spectral_bound`):** let `M_Q = ∑_j Q_j²` (PSD) and
  `P* = optProj hM k` (top `k` eigenvectors of `M_Q`). Then `P* P*ᵀ = I_k`, `rank P* ≤ k`, and for
  every `x ∈ ℝ^d`:

      ∑_j (xᵀ Q_j x - r̃_j(P* x))² ≤ 2 ‖x‖₂⁴ · ∑_{i ≥ k} λ_i(M_Q).

  When `tailSum hM k = 0`, recovery is exact for every `x` (`projected_quad_exact_of_tail_zero`).
- **Single symmetric `Q` (`single_quad_optProj_global_min`):** sorting eigenvectors of `Q` directly
  by `λ_i(Q)²` descending (`optProjAbs hQ k`) guarantees `Poptᵀ Popt` commutes with `Q` even when
  `+λ` and `-λ` share the same squared eigenvalue, eliminating the off-diagonal block and attaining
  the exact global minimum `∑_{i ≥ k} λ_i(Q)²` over **all** `P ∈ ℝ^{k × d}` with `P Pᵀ = I_k`
  (via Ky Fan).

## 3. Exact `d × d` Kurtosis-3 Recovery (Zero `d² × d²` Matrix)

On the finite 3-point product law `{-√3, 0, +√3}^d` with weights `(1/6, 2/3, 1/6)` (`k3Exp`), the
moments match Gaussian moments through order 4 exactly (`k3Exp_coord_1`..`k3Exp_coord_4`):
`E[u_a] = 0`, `E[u_a u_b] = δ_{ab}`, `E[u_a u_b u_c] = 0`,
`E[u_a u_b u_p u_q] = δ_{ap} δ_{bq} + δ_{aq} δ_{bp} + δ_{ab} δ_{pq}`.

- `k3_linear_blind_spot`: `E[(uᵀ Q u) u_a] = 0` for every `Q`.
- `k3_exact_dd_recovery`: for `x = diag(s) u` (`s_i ≠ 0`), `Σ = diag(s²)`, any constant `c`, any
  linear drift `l`, and any symmetric `Q`, with `y(x) = c + lᵀ x + xᵀ Q x`, the `d × d` matrix
  `H_{ab} = E[y(x)(x_a x_b - δ_{ab} s_a²)]` satisfies `Σ⁻¹ H Σ⁻¹ = 2 Q` identically.

## 4. Concrete Witnesses

- `witness_beats_linear_and_pca`: `d = 4, k = 2` (`|QuadIdx 2| = 5 < 14 = |QuadIdx 4|`),
  `Σ = diag(100, 100, 1, 1)`, `Q = diag(0, 0, 1, 2)`. Linear cross-covariance is `0`; variance PCA
  selects `span(e₀, e₁)` with error `5`; `Σ⁻¹ H Σ⁻¹ = 2 Q` recovers `Q` identically and
  `P_opt = [e₂; e₃]` achieves error `0` on all `x ∈ ℝ⁴`.
- `witness_sharp_sandwich`: `d = 3, k = 1`, `Q = diag(3, 2, 1)`, `P = [e₀]`. Gives
  `tr((1 - Π) Q²) = 5`, `‖Q - Π Q Π‖_F² = 5`, `2 · tr((1 - Π) Q²) = 10` (`5 ≤ 5 ≤ 10`, sharp).

## 5. Build & Axiom Audit

Verified with Lean 4.16.0 and Mathlib `v4.16.0` (exit code `0`, zero warnings, zero
`sorry`/`admit`/`native_decide`/custom axioms):

```text
'ProjectedQuadAddress.projected_quad_address_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProjectedQuadAddress.k3_exact_dd_recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProjectedQuadAddress.witness_beats_linear_and_pca' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProjectedQuadAddress.witness_sharp_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound]
```
