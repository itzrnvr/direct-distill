# Problem: Metric-Aligned Projected Degree-2 Addressing (`projected-quad-address`)

In `smooth-table`, the full degree-2 feature lift `φ₂(x) = (x_i ; x_i x_j)_{i ≤ j}` solves the
linear addressing blind spot on even/quadratic rules, but its dimension grows quadratically:
for `d = 1024`, `|φ₂(ℝ^d)| = 1024 + 1024 · 1025 / 2 = 525,824`, dwarfing a compact `8M` core.

We seek a strictly closed-form projection `x ↦ P x ∈ ℝ^k` (`P Pᵀ = I_k`, `k ≤ d`) applied **before**
degree-2 lifting (`φ₂(P x) ∈ ℝ^{k(k+3)/2}`) that eliminates the `O(d²)` blow-up while preserving
quadratic interactions and avoiding the linear blind spot.

## Requirements & Hard Anti-Shortcut Constraints

1. **Exact dimension identity & strict reduction:** Prove `2 · |QuadIdx d| = d(d + 3)`,
   `|QuadIdx d| = d + d(d + 1)/2`, strict monotonicity for `k < d`, and exact linear recovery of
   every symmetric quadratic form `zᵀ Q z` from `φ₂(z)` (and `xᵀ (Pᵀ P Q Pᵀ P) x` from `φ₂(P x)`).
2. **Closed-form spectral subspace selection (no iteration):** For any finite family of symmetric
   quadratic matrices `{Q_j}_{j=1}^m`, prove the two-sided sandwich
   `tr((1 - Π) Q_j²) ≤ ‖Q_j - Π Q_j Π‖_F² ≤ 2 · tr((1 - Π) Q_j²)`, construct `P*` from the top `k`
   eigenvectors of `M_Q = ∑_j Q_j²`, prove the pointwise bound
   `∑_j (xᵀ Q_j x - r̃_j(P* x))² ≤ 2 ‖x‖₂⁴ · tailSum(M_Q, k)` (and exact zero error when the tail
   vanishes), and prove that for a single symmetric `Q`, sorting eigenvectors of `Q` by `|λ_i(Q)|`
   attains the exact global minimum `∑_{i ≥ k} λ_i(Q)²` over **all** `P` with `P Pᵀ = I_k`
   (handling `±λ` eigenvalue degeneracy cleanly).
3. **`d × d` kurtosis-3 exact recovery (no `d² × d²` lifting):** On the finite 3-point kurtosis-3
   product law `{-√3, 0, +√3}^d` with weights `(1/6, 2/3, 1/6)` scaled by any nonzero diagonal
   `s` (`Σ = diag(s²)`), prove for every `y(x) = c + lᵀ x + xᵀ Q x`:
   - linear cross-covariance is blind to `Q` (`E[(xᵀ Q x) x] = 0`);
   - the `d × d` matrix `H = E[y(x)(x xᵀ - Σ)]` satisfies `Σ⁻¹ H Σ⁻¹ = 2 Q` identically, ignoring
     both `c` and `lᵀ x`.
4. **Non-degenerate witnesses:**
   - `d = 4, k = 2` (`dim 5 < 14`), `Σ = diag(100, 100, 1, 1)`, `Q = diag(0, 0, 1, 2)`: strictly
     beats both linear cross-covariance (blind) and variance PCA (error `5 > 0`), attaining error `0`.
   - `d = 3, k = 1`, `Q = diag(3, 2, 1)`: non-zero spectral tail `5` proving the sandwich `5 ≤ 5 ≤ 10`
     is sharp and non-vacuous.
5. **Hard proof constraints:** Concrete Mathlib definitions only, zero iterative solvers, zero query
   oracle, explicit `P Pᵀ = 1` and `Matrix.rank P ≤ k`, zero `sorry`/`admit`/`native_decide`/custom
   axioms, verified via `#print axioms`.
