# Problem: Certified Data-Free Weight-LUT Fallback & Spherical-Cone `lm_head` (`certified-weight-lut`)

`smooth-table` fits a continuous, collision-safe lookup table from finite samples `(X, Y, H)` and
proves `no_universal_win` on unseen distributions. Moreover, in real `0.8B` models, the vocabulary
output projection `lm_head` (~`254M` parameters) dominates parameter count and dense FLOPs, and
SwiGLU activations (`silu(gᵀ x) (uᵀ x)`) are non-sparse (unlike ReLU).

We seek a **data-free**, **oracle-free**, mathematically certified fallback mechanism operating
directly on exact teacher weights `(g_i, u_i, v_i)` and vocabulary matrix `E`, valid for **every**
query `x ∈ ℝ^d` (including completely out-of-distribution inputs), plus a clean two-tier switch
compatible with `smooth-table`.

## Requirements & Hard Anti-Shortcut Constraints

1. **Exact computable `SiLU` interval maximum (no `Classical.choose` oracle):**
   Prove the bracketed global minimum `t* ∈ (-128/100, -12/10)` of real `silu(t) = t / (1 + e^{-t})`
   with `silu t* > -28/100`, `StrictAntiOn silu (Iic t*)`, `StrictMonoOn silu (Ici t*)`, and prove
   `∀ t ∈ [a, b], |silu t| ≤ siluIntervalMax a b` (with zero slack outside `[-128/100, -12/10]`).
2. **Exact orthogonal-projection interval pruning for SwiGLU (per-neuron & tile-level):**
   For any orthonormal routing matrix `Q` (`Q Qᵀ = I_k`), prove exact Pythagorean splitting
   `‖x^⊥‖₂² = ‖x‖₂² - ‖x^∥‖₂²`, exact Cauchy–Schwarz pre-activation intervals from `(x^∥, ‖x^⊥‖₂)`
   only (without loading `g_i^⊥, u_i^⊥, v_i`), per-neuron omitted-tail bound, and O(M) tile-level
   partition pruning bound valid for **every** `x ∈ ℝ^d` and **every** subset `keptTiles`.
3. **Exact spherical-cone `lm_head` branch-and-bound + softmax tail & reverse-KL bounds:**
   - Purely algebraic spherical triangle inequality `spherical_cone_dot_le` (no inverse trig).
   - Norm-aware upper bound `coneLogitUB` selecting `rMax` when `u_c ≥ 0` and `rMin` when `u_c < 0`.
   - Exact greedy argmax certification `cone_argmax_certified`.
   - Exact omitted probability mass `Z_full - Z_vis ≤ δ`, total variation bound
     `TV(p, p̂) ≤ δ / (Z_vis + δ)`, and reverse KL bound `KL(p̂ ‖ p) = log(Z_full / Z_vis) ≤ δ / Z_vis`.
4. **Certified two-tier hybrid switch:** Prove `∀ x ∈ ℝ^d, ‖F(x) - F_hybrid(x)‖₂ ≤ τ` without
   inspecting `F(x)` to select skipped tiles (explicitly consistent with `no_universal_win`).
5. **Non-degenerate concrete witnesses:**
   - SwiGLU tile pruning (`d = 3, k = 1, m = 3` in 2 tiles, `x^⊥ ≠ 0`, `g^⊥ ≠ 0`, negative lobe
     crossing `t*`, strictly positive certified error `< 1/50`).
   - Spherical-cone `lm_head` argmax (`d = 3, V = 4`, 2 cones, `rMin < rMax`, `θ > 0`, including a
     negative-cosine cone with bound `-3/5`).
6. **Hard proof constraints:** Real `Real.exp` `SiLU`, concrete `Matrix`/`Finset`/`Real.sqrt`/
   `Real.log`, zero query oracle, zero `sorry`/`admit`/`native_decide`/custom axioms, verified via
   `#print axioms`.
