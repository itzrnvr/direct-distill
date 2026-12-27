# Closed-form second-order curvature-coupled error cancellation

Lean names are in `code`. Files:
- `CurvComp.lean`: general `C³` Taylor bounds, concrete bounds for `psi2 t = t² / (1 + t²)` and `Real.arctan`, general `(n, r, N)` closed-form curvature-coupled MM update and strict dominance theorem on `outputLoss`, and exact closed-form `2 × 2` rank-1 reduced-rank regression (`closedFormRRR2`, `closedFormCurvUpdate2`).
- `Witness.lean`: concrete `n = 2, r = 1, N = 3` witness verified with pure-kernel fixed-point integer enclosures `QIv` (`D = 10¹⁵`) and `#print axioms`.
- `gen_witness_fast.py`: generator that emits `Witness.lean` with outward-rounded integer certificates.
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`: pinned to Lean 4 / Mathlib4 `v4.16.0`.

## 1. Setup and first-order baseline

For `i ∈ Fin N` and `k ∈ Fin n`, let `y_i = ψ₁(A₁ x_i)`, `yt_i = ψ₁(Ã₁ x_i) = y_i + δ_i`, `u_i = A₂ y_i + b₂`, and `preAct A b v = A *ᵥ v + b`.

The pre-nonlinearity objective decomposes cleanly (`weightedFullLoss_decomp`) into centered regression plus bias mismatch:

    L_pre(Ã₂, b̃₂) = weightedCenteredLoss (fun _ => 1) u yt Ã₂ + N · ∑_k (optBias u yt Ã₂ k - b̃₂ k)²

So the optimal first-order cross-covariant alignment (`IsFirstOrderAligned`, `isFirstOrderAligned_global_min`) is:

    Ã₂_first = [A₂ Σ_{y,yt} Σ_{yt,yt}^{+1/2}]_r · Σ_{yt,yt}^{+1/2},    b̃₂_first = ū - Ã₂_first · ȳt.

Its residual decomposes exactly in terms of the drift `δ_i = yt_i - y_i` (`res0_eq_drift_decomp`, `res0_cov_expansion`):

    e⁰_i = (Ã₂_first - A₂)(yt_i - ȳt) + A₂(δ_i - δ̄),
    (1/N) ∑_i (e⁰_{i,k})² = (E Σ_{yt,yt} Eᵀ + 2 E Σ_{yt,δ} A₂ᵀ + A₂ Σ_{δδ} A₂ᵀ)_{k,k},   E = Ã₂_first - A₂.

## 2. Concrete C³ Taylor bounds

From global derivative bounds via monotonicity (`taylor1_remainder_bound`, `taylor2_remainder_bound`), `HasTaylorBounds ψ dψ d2ψ M₂ M₃` bundles:

- `|ψ(u + h) - ψ(u) - dψ(u) h| ≤ (M₂ / 2) h²`
- `|dψ(u + h) - dψ(u) - d2ψ(u) h| ≤ (M₃ / 2) h²`
- `|ψ(u + h) - ψ(u) - dψ(u) h - (1/2) d2ψ(u) h²| ≤ (M₃ / 6) |h|³`

Concrete instantiations:
- `psi2 t = t² / (1 + t²)`: `psi2_d2 0 = 2`, global `|psi2_d1| ≤ 1`, `|psi2_d2| ≤ 2`, `|psi2_d3| ≤ 6`, so `psi2_hasTaylorBounds` holds with `M₂ = 2, M₃ = 6` (`psi2_taylor2_bound`: remainder `≤ |h|³`). Also proves the exact rational remainder identity (`psi2_taylor2_exact`):
  `psi2(u + h) - psi2(u) - psi2_d1(u) h - (1/2) psi2_d2(u) h² = h³ (4u³ + 3u²h - 4u - h) / ((1 + u²)³ (1 + (u + h)²))`.
- `Real.arctan`: global `|arctan_d2| ≤ 1`, `|arctan_d3| ≤ 2`, so `arctan_hasTaylorBounds` holds with `M₂ = 1, M₃ = 2` (`arctan_taylor2_bound`: remainder `≤ (1/3) |h|³`).

## 3. Closed-form second-order curvature-coupled update

Let `g_{i,k} = dψ(u_{i,k})`, `h_{i,k} = d2ψ(u_{i,k})`, and `ũ⁰_i = preAct Ã₂_first b̃₂_first yt_i`. Define:

    s_{i,k}  = g_{i,k} + h_{i,k} e⁰_{i,k}                          (effSlope)
    r⁰_{i,k} = g_{i,k} e⁰_{i,k} + (1/2) h_{i,k} (e⁰_{i,k})²        (secondOrderRes)
    W_k      = max_i |s_{i,k}|  (or 1 if all 0)                    (channelWeightMax)
    t_{i,k}  = ũ⁰_{i,k} - s_{i,k} r⁰_{i,k} / W_k²                  (curvTarget)

The bias numerator `G_k = ∑_i s_{i,k} r⁰_{i,k}` decomposes exactly (`curvBiasNum_decomp`):

    G_k = (∑_i g_{i,k}² e⁰_{i,k}) + (3/2) (∑_i g_{i,k} h_{i,k} (e⁰_{i,k})²) + (1/2) (∑_i h_{i,k}² (e⁰_{i,k})³).

The `3/2` factor captures both the mean curvature bias `(1/2) h σ²` and the slope–error covariance `g h σ²` (when `Ã₂` is held fixed, `curvBiasShift` sets `Δb_k = -G_k / ∑_i s_{i,k}²` with exact quadratic gain `G_k² / ∑_i s_{i,k}²`, `bias_only_quadLoss_gain`).

The full joint closed-form update (`IsCurvatureAligned`) takes the single-step rank-`≤ r` weighted RRR solution on `t` with diagonal weights `D_W = diag(W)`:

    Ã₂_curv = D_W⁻¹ · [D_W T_c Qᵀ]_r · Σ_{yt,yt}^{+1/2},    b̃₂_curv = t̄ - Ã₂_curv · ȳt,

where `Q = (1/√N) Σ_{yt,yt}^{+1/2} Yt_c`. Since `D_W⁻¹` is invertible, `Matrix.rank Ã₂_curv ≤ r`.

For `n = 2, r = 1` with positive-definite `Σ_{yt,yt}`, `closedFormRRR2` and `closedFormCurvUpdate2` evaluate this strictly in closed form using the Cayley–Hamilton inverse square root (`invSqrt2`) and the exact `2 × 2` rank-1 SVD (`bestRank1Approx2`). `closedFormRRR2_isRankLeROpt` proves `rank ≤ 1` and global optimality over **all** `B : Matrix (Fin 2) (Fin 2) ℝ` with `B.rank ≤ 1`.

## 4. Strict dominance theorem on true `L_out`

Because `|s_{i,k}| ≤ W_k`, completing the square produces an exact spectral majorizer (`majorizer_eq_const_add_weightedFullLoss`) yielding the exact second-order output loss reduction (`quadLoss_gain_eq`):

    quadLoss(first) - quadLoss(curv) = Γ := biasGain + matGain + slackGain,
      biasGain  = ∑_k G_k² / (N W_k²) ≥ 0,
      matGain   = weightedCenteredLoss W t yt Ã₂_first - weightedCenteredLoss W t yt Ã₂_curv ≥ 0,
      slackGain = ∑_{i,k} (W_k² - s_{i,k}²) d_{i,k}² ≥ 0,     d_{i,k} = ũ_{i,k} - ũ⁰_{i,k}.

Transferring to the true nonlinear output loss (`outputLoss_diff_ge`, `strict_dominance_theorem`):

    L_out(Ã₂_first, b̃₂_first) - L_out(Ã₂_curv, b̃₂_curv) ≥ Γ - R,

where `R = taylorRemBound` sums `2 |s d| ηᴮ + 2 |r⁰ + s d| ξᴮ + 2 ηᴮ ξᴮ + (ξᴮ)²` with `ηᴮ = (M₃/6)|e⁰|³` and `ξᴮ = (M₃/2)(e⁰)²|d| + (M₂/2)d²` (so `Γ = Θ(ε⁴)` while `R = O(ε⁵)` as `e⁰ = O(ε), d = O(ε²)`). Whenever `R < Γ`, `Ã₂_first.rank ≤ r`, `Ã₂_curv.rank ≤ r`, and `L_out(Ã₂_curv, b̃₂_curv) < L_out(Ã₂_first, b̃₂_first)` strictly.

## 5. Concrete witness (`n = 2, r = 1, N = 3`)

- `ψ₁ = ψ₂ = t² / (1 + t²)`
- `A₁ = [[1, 0], [1/2, 1/50]]` (`rank = 2`), `Ã₁ = [[1, 0], [1/2, 0]]` (`rank ≤ 1`, nonzero)
- `A₂ = [[1, 1], [1, -1]]` (`rank = 2`), `b₂ = [4/5, 1]`, `x = {[1,1], [2,-1], [3,1]}`

Verified properties in `Witness.lean`:
- Nonzero drift `δ_i ≠ 0` for all `i` (`δ_{i,1} ≈ -0.0128, +0.0101, -0.0056`).
- High curvature `|psi2_d2 (wU i k)| ≥ 1/10` everywhere (actual range `[0.1057, 0.4563]`).
- Full-rank covariance `det Σ_{yt,yt} ≈ 2.84e-5 > 0`, `tr Σ_{yt,yt} ≈ 0.0699 > 0`, and genuine rank-2 → rank-1 truncation (`lam2Of2 wM0 > 1.317e-3 > 0`, `σ₂ ≈ 0.0363`).
- Distinct fixed rank-1 parameters:
  - `Ã₂_first ≈ [[0.5612, 1.3442], [-0.0446, -0.1068]]`, `b̃₂_first ≈ [0.9648, 1.3487]`
  - `Ã₂_curv  ≈ [[0.3856, 1.4932], [-0.0328, -0.1270]]`, `b̃₂_curv  ≈ [1.0242, 1.3487]`
- Kernel-certified margin (`D = 10¹⁵`): `Γ_lo ≈ 5.415e-6 > R_hi ≈ 1.895e-6` (`2.86×`). Exact 50-digit check: `Γ ≈ 1.056e-5`, `R ≈ 1.156e-6` (`9.13×`), with `biasGain = 2.84e-7`, `matGain = 6.37e-6`, `slackGain = 3.90e-6`.
- Loss check (50-digit): `L_pre` increases from `3.9520e-3` to `4.0274e-3`, while true `L_out` strictly decreases from `5.4817e-4` to `5.3756e-4` (`-1.0613e-5`, `-1.94%`).

## 6. Build & axioms

```sh
lake exe cache get
lake build CurvComp Witness
```

Lean 4.16.0 verified both `CurvComp.lean` and `Witness.lean` with exit code `0`, zero errors, zero warnings, zero `sorry`/`admit`/`native_decide`/custom axioms. Every audited theorem depends only on `[propext, Classical.choice, Quot.sound]`:

```
'CurvComp.psi2_taylor2_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CurvComp.arctan_taylor2_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CurvComp.curvBiasNum_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'CurvComp.res0_cov_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
'CurvComp.strict_dominance_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'CurvComp.closedFormRRR2_isRankLeROpt' depends on axioms: [propext, Classical.choice, Quot.sound]
'CurvComp.closedFormCurvUpdate2_dominates' depends on axioms: [propext, Classical.choice, Quot.sound]
'CurvComp.Witness.witness_curv_rank_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'CurvComp.Witness.witness_first_aligned' depends on axioms: [propext, Classical.choice, Quot.sound]
'CurvComp.Witness.witness_drift_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
'CurvComp.Witness.witness_high_curvature' depends on axioms: [propext, Classical.choice, Quot.sound]
'CurvComp.Witness.witness_second_singular_value_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'CurvComp.Witness.witness_A_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'CurvComp.Witness.witness_b_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'CurvComp.Witness.witness_strict_improvement' depends on axioms: [propext, Classical.choice, Quot.sound]
```
