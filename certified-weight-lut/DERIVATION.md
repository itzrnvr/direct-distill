# Certified Data-Free Weight-LUT Fallback & Spherical-Cone `lm_head`: Derivation

Lean: `CertifiedWeightLut.lean`. Python check: `numeric_check.py`.

## 1. Computable `SiLU` Unimodal Interval Maximum (Zero Oracle)

Define `sigmoid t = (1 + exp(-t))⁻¹`, `silu t = t * sigmoid t`, and `siluDeriv t = sigmoid t * (1 + t * (1 - sigmoid t))` over Mathlib's `Real.exp`.

- `silu_unique_global_min`: proves there exists a unique global minimizer `t* ∈ (-128/100, -12/10)` satisfying `t* + 1 + exp t* = 0`, `silu t* = t* + 1 > -28/100`, `StrictAntiOn silu (Iic t*)`, `StrictMonoOn silu (Ici t*)`, and `∀ t, silu t* ≤ silu t`.
- `siluIntervalMax a b`:
  - `max |silu a| (max |silu b| (28/100))` when `a ≤ -12/10 ∧ -128/100 ≤ b`
  - `max |silu a| |silu b|` otherwise (zero slack strictly outside `[-128/100, -12/10]`).
- `silu_abs_le_intervalMax`: `∀ t ∈ [a, b], |silu t| ≤ siluIntervalMax a b` with no `Classical.choose` in `siluIntervalMax`.
- `siluIntervalMax_mono_valid`: nesting `[a, b] ⊆ [a', b']` preserves validity.

## 2. Exact Orthogonal-Projection Pruning for SwiGLU (Neuron- & Tile-Level)

For any orthonormal routing matrix `Q ∈ ℝ^{k × d}` (`Q Qᵀ = I_k`) and any vector `x ∈ ℝ^d`, write `x^∥ = Q x` and `x^⊥ = (I - Qᵀ Q) x`.

- `ortho_split_pythagoras`: `‖x^⊥‖₂² = ‖x‖₂² - ‖x^∥‖₂²` (exact).
- `ortho_dot_interval`: for any weight vector `w ∈ ℝ^d`,
  `|w · x - (Q w) · x^∥| ≤ ‖w^⊥‖₂ · √(‖x‖₂² - ‖x^∥‖₂²)`, computed from `(x^∥, ‖x‖₂)` alone without loading `w^⊥`.
- `swiglu_neuron_pruning_bound`: applies `siluIntervalMax` to the exact gate interval and Cauchy–Schwarz to the up-projection interval, bounding the Euclidean contribution `‖silu(g_i · x) (u_i · x) v_i‖₂` of any omitted neuron `i` without accessing `g_i^⊥`, `u_i^⊥`, or `v_i`.
- `swiglu_tile_bound_valid` & `swiglu_partition_tile_pruning`: for any disjoint covering partition `part : Fin M → Finset (Fin m)` with fixed tile records `SwigluTile k` (`ḡ, ū, ρ_g, ρ_u, ρ_{g⊥}, ρ_{u⊥}, s_v`) satisfying `TileValid`:

      ‖F_all(x) - F_{keptTiles}(x)‖₂ ≤ ∑_{t ∉ keptTiles} tileBound (T t) x^∥ r^⊥

  valid for every `x ∈ ℝ^d` and every `keptTiles : Finset (Fin M)` using `O(M)` tile summaries.

## 3. Spherical-Cone `lm_head` Branch-and-Bound & Softmax Bounds

Define the purely algebraic cosine bound (zero inverse trig):

    coneCosUB α cθ sθ = if cθ ≤ α then 1 else α * cθ + √(1 - α²) * sθ.

- `spherical_cone_dot_le`: for unit vectors `e, μ, h ∈ ℝ^d`, `cθ² + sθ² = 1`, `0 ≤ sθ`, and `cθ ≤ e · μ`, proves `e · h ≤ coneCosUB (h · μ) cθ sθ` by exact algebra.
- `coneLogitUB`: multiplies by `‖h‖₂` and selects `rMax` when `u ≥ 0` and `rMin` when `u < 0` so negative-cosine cones stay tight (note `rMin ≤ rMax` with `0 ≤ rMin`).
- `cone_logit_le`: certifies `E_v · h ≤ coneLogitUB h C.μ C.cθ C.sθ C.rMin C.rMax` for every `v ∈ tokens` (including zero-norm rows `r = 0`).
- `cone_argmax_certified`: certifies exact greedy argmax over all `v : Fin V` once every unexpanded cone's `coneLogitUB` is `≤` the best evaluated logit.
- `cone_softmax_tail_tv_kl`: for any nonempty expanded set `vis`, shift `shift`, unnormalized weights `w_v = exp(E_v · h - shift)`, `Z_vis = ∑_{v ∈ vis} w_v`, `Z_full = ∑_v w_v`, and tail upper bound `δ = ∑_{c ∉ expanded} |clusters c| * exp(coneLogitUB_c - shift)`:
  1. `0 < Z_vis ≤ Z_full` and `Z_full - Z_vis ≤ δ`;
  2. `TV(p, p̂) = (1/2) ∑_v |p_v - p̂_v| ≤ δ / (Z_vis + δ)`;
  3. `KL(p̂ ‖ p) = ∑_{v ∈ vis} p̂_v log(p̂_v / p_v) = log(Z_full / Z_vis) ≤ δ / Z_vis`.

## 4. Certified Two-Tier Hybrid Switch (Consistent with `no_universal_win`)

`certifiedHybrid F_fast F_cert certOk x = if certOk x then F_fast x else F_cert x`.
Whenever `certOk x → ‖F(x) - F_fast(x)‖₂ ≤ τ` and `∀ x, ‖F(x) - F_cert(x)‖₂ ≤ τ`,
`certified_hybrid_bound` yields `∀ x ∈ ℝ^d, ‖F(x) - certifiedHybrid(x)‖₂ ≤ τ` without inspecting
`F(x)` to select skipped tiles or requiring any training/calibration distribution. This preserves
`smooth-table`'s `no_universal_win`: speedups occur only where `certOk x` triggers, while worst-case
accuracy holds globally.

## 5. Concrete Non-Degenerate Witnesses

- `witness_swiglu_tile_pruning`: `d = 3, k = 1, m = 3` in 2 tiles (`{0, 1}` and `{2}`), `Q = [1, 0, 0]`, `x = [1, 1, 0]` (`x^⊥ ≠ 0`), `g_2 = [-10, 1/10, 0]` (`g_2^⊥ ≠ 0`), `u_2 = [1, 1/10, 0]`, `v_2 = [1, 0]`, `T_1 = ⟨[-10], [1], 0, 0, 1/10, 1/10, 1⟩`. Proves `Q Qᵀ = 1`, `TileValid`, and `0 < ‖F_{tile 1}(x)‖_bd < 1/50` while dominating the true tile norm.
- `witness_cone_argmax_exact`: `d = 3, V = 4`, 2 cones `C_0 = ⟨[1, 0, 0], 3/5, 4/5, 5, 10⟩`, `C_1 = ⟨[-1, 0, 0], 3/5, 4/5, 1, 2⟩`, `h = [1, 0, 0]`. Proves `ConeValid`, `rMin < rMax` on `C_1`, negative-cosine upper bound `coneLogitUB = -3/5`, and exact argmax `v = 0` across all `v : Fin 4`.

## 6. Build & Axiom Audit

Verified with Lean 4.16.0 and Mathlib `v4.16.0` (exit code `0`, zero warnings, zero
`sorry`/`admit`/`native_decide`/custom axioms):

```text
'CertifiedWeightLut.certified_weight_lut_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'CertifiedWeightLut.cone_softmax_tail_tv_kl' depends on axioms: [propext, Classical.choice, Quot.sound]
'CertifiedWeightLut.spherical_cone_dot_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'CertifiedWeightLut.witness_swiglu_tile_pruning' depends on axioms: [propext, Classical.choice, Quot.sound]
'CertifiedWeightLut.witness_cone_argmax_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
```
