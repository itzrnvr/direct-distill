# Decoupled low-rank core + continuous, collision-safe lookup table

    F̃(x) = L* x + Δ_safe(φ(x)),      φ(x) = (x_i ; x_i x_j for i ≤ j)

Everything is fitted once, in closed form, from the training data (X, Y) and the bucket matrix H. No query
needs its true target. ‖·‖ is the Frobenius or Euclidean norm. Lean names are in `code`; the combined statement is
`smooth_table_main` in `SmoothTable.lean`.

## 0. Four points where the problem statement needed correcting

1. **A gate cannot win on the samples the table was fitted on.** There the bucket mean is already the
   least-squares optimum, so any α ≠ 1 is strictly worse, by exactly n‖t‖²(1−α)² (`insample_ungated_optimal`).
   "Gated beats un-gated" can only be a held-out statement, and the witness is evaluated on held-out samples.
2. **Diverging disagreement does not by itself send Δ_safe to 0.** If the rules grow while they disagree, ‖μ‖ grows
   too and the correction stays large (`divergence_needs_bounded_mean`: V_dis → ∞ while ‖Δ_safe‖ ≥ 0.3). It is true
   when ‖μ‖ stays bounded (`safe_tendsto_zero`), and it is true for diverging collision variance with fixed rules.
3. **The readout is C⁰, not C¹.** Each weight has a cone point at its prototype (`weights_not_C1`). The swapping
   prototype itself enters and leaves with zero slope, but for K ≥ 2 the cutoff d_(K+1) has a kink at a swap, and
   that kink reaches the other weights. (The last sentence is an argument, not a Lean theorem.)
4. **The gate formula uses the wrong variance for large buckets.** The optimum uses the variance of the *stored
   mean*, σ²/n. With the raw σ² the gate beats the un-gated table iff n < 2 + σ²/‖m‖² (`raw_variance_gate`). The
   formula allows any stored σ_j² ≥ 0, so the fix is to store σ_j²/n_j. The witness keeps the raw variance, as specified.

## 1. Part A: the decoupled split

P = Hᵀ(HHᵀ)⁻¹H averages within buckets; P^⊥ = I − P removes bucket means. HHᵀ is the diagonal matrix of bucket
sizes, so it is invertible (`IsPartition.gram`). B < N forces two samples into one bucket (`IsPartition.collision`).

**Splitting** (`jointErr_split`). H P^⊥ = 0, so projecting the residual with P^⊥ and P gives, for every L and T,

    ‖Y − LX − TH‖² = ‖YP^⊥ − L·XP^⊥‖² + ‖(T − T(L))H‖²,        T(L) = (Y − LX)Hᵀ(HHᵀ)⁻¹.

The second term is 0 exactly at T = T(L), which is therefore the unique best table for L (`table_unique`). The first
term no longer contains T. It is a reduced-rank regression, solved by one spectral truncation. With Ỹ = YP^⊥,
X̃ = XP^⊥, R = ỸX̃ᵀ(X̃X̃ᵀ)⁺ and G = R X̃ Ỹᵀ:

    L* = Π_r(G) R,    Π_r = projection on the r leading eigenvectors of G,    T* = T(L*)
    minimum = ‖Ỹ‖² − Σ_{j≤r} λ_j(G)                                        (`decoupled_optimal`)

**Against sequential fitting.** L_seq is any best rank-≤ r fit of the raw data and T_seq = T(L_seq).

* Always E(L*, T*) ≤ E(L_seq, T_seq) (`decoupled_le_seq`).
* Strict **iff** L_seq X̃ is not of the form Q·RX̃ with Q an orthogonal projection of rank ≤ r that captures the top r
  eigenvalues of G (`decoupled_lt_iff`). Ties between eigenvalues are covered.
* A direct leakage test, sufficient for strictness (`decoupled_lt_of_leakage`):

      T_seq H (L_seq X)ᵀ ≠ 0     or     L_seqᵀ T_seq H Xᵀ ≠ 0.

  In words: the table still correlates with what the core outputs, or with the inputs the core reads.
* If the rank bound is not active, the test T_seq H Xᵀ ≠ 0 is exact (`decoupled_lt_iff_full`).

## 2. Local rules

With R_j, Z_j the within-bucket deviations of residual and lifted input, W_j minimises
‖R_j − W Z_j‖² + λ‖W‖² over rank W ≤ 1. Appending √λ·I to the inputs and 0 to the targets turns this into a
reduced-rank regression, so the same closed form applies (`localSlope`, `localSlope_optimal`,
`rank_localSlope_le`). Comparing with W = 0 gives λ‖W_j‖² ≤ ‖R_j‖², so W_j → 0 as λ → ∞ (`localSlope_shrinks`).

**Linear blind spot** (`even_rule_invisible`). If the ensemble is symmetric and the rule is even, the terms of RXᵀ
cancel in pairs, so the cross-covariance and the linear fit are both 0. This is why addresses use φ.

## 3. Part B: the readout

* **Sparsity** (`sparsity`). Distinct prototypes and K ≥ 1 give d_(K+1)(a) > 0 everywhere. Fewer than K+1 prototypes
  are strictly closer than d_(K+1), and all others have weight 0.
* **Continuity** (`global_continuity`). If every distance changes by at most e, so does the (K+1)-th smallest
  (`kth_le_add`); hence d_(K+1) is 1-Lipschitz in a. The cutoff is therefore continuous and positive, and every
  denominator is bounded below (by ε, η, ρ). So w_j, μ, α, Δ_safe are continuous on all of (a, z), swaps included. At a
  swap both tied prototypes have weight exactly 0 (`wt_eq_zero_of_dnext_le`), so exchanging them changes nothing.
* **Trust region** (`trust_region`). ‖Δ_safe‖ = ρ‖Δ‖/√(‖Δ‖²+ρ²) < ρ.
* **Fade-out.** If all prototypes are at distance ≥ R_max − t, then ‖Δ_safe‖ ≤ (t/R_max)²/ε · Σ_j‖r̂_j(z)‖
  (`safe_far_rate`): it vanishes quadratically at the boundary and is exactly 0 beyond it (`safe_eq_zero_of_far`).
  Also ‖Δ_safe‖ ≤ ‖μ‖³/(‖μ‖² + V_dis + σ̄² + η) (`safe_le`), which gives the bounded-‖μ‖ limit of section 0.

## 4. The gate

**One bucket, fixed stored vector t, held-out residuals r_i with mean r̄.** The error of αt is a parabola in α with
vertex α° = ⟨t, r̄⟩/‖t‖². So (`gate_beats_both_iff`, `exists_gate_iff`):

* a gate α ∈ (0,1) strictly beats both the pure core and the un-gated table iff 2α° − 1 < α < 2α°;
* some gate in [0,1] does so iff 0 < α° < 1, that is 0 < ⟨t, r̄⟩ < ‖t‖².

**In expectation.** The n stored samples and the query are independent draws from any finite distribution with mean
m and variance σ² (`risk_gate`):

    E‖r − α r̄‖² = σ² + (1−α)²‖m‖² + α²σ²/n,        best gate  α° = ‖m‖² / (‖m‖² + σ²/n).

This gate is never worse than any other α. It strictly beats both alternatives iff m ≠ 0 and σ² > 0
(`wiener_optimal`).

**No universal win** (`no_universal_win`). For any rule g that turns training samples into a prediction, there is a
distribution with σ² > 0 (mean zero) on which the pure core is at least as good, and there is a distribution
(σ² = 0) on which the un-gated table is at least as good. A distribution-free version: for any nonzero correction c
and any truth r, c is strictly worse than the core for r or for −r (`sign_no_free_lunch`).
James–Stein (1961) dominates the un-gated mean alone for Gaussian noise in dimension ≥ 3. That does not contradict
this result, and it is not proved here.

## 5. Witnesses

**1. Blind spot** (`blind_spot`). x ∈ {−2,…,2}, r = x². The slope is 0 and a linear map through the origin leaves all of ‖r‖² = 34. On
(x, x²) the closed form returns (0, 1) with error 0.

**2. Main ensemble** (n = d = 2, r = 1, N = 9, B = 4). The rule is F(x) = (2x₁, x₁² + x₂²), plus a spike of +20 on
output 2 that sometimes occurs at x = (1,0).

| bucket | training inputs | stored mean (output 2) | stored variance |
|---|---|---|---|
| 0 | (±3, 0) | 9 | 0 |
| 1 | (0, ±1), (0, ±3) | 5, with slope 64/65 on x₂² | 16/4225 |
| 2 | (1, 0) twice, one with the spike | 11 | 100 |
| 3 | (−1, 0) | 1 | 0 |

L* is exactly 2e₁e₁ᵀ. Every sequential core absorbs part of the spike and is strictly worse (`w_decoupled_beats_seq`).
Numerically the training error is 264 against 282, with L_seq = [[2,0],[1,0]].

Held-out set: four fresh draws at (1,0), one of them with the spike, then (−1,0), (±3,0), and two inputs (0, ±5/3) that are not in
the training data. Parameters: K = 2, R_max = 7/2, ε = η = 10⁻⁴, ρ = 100, λ = 1.

| predictor | held-out error | proved in Lean |
|---|---|---|
| gated table | 309.19 | < 310 |
| any affine map of φ(x), even one fitted on the held-out set | ≥ 316.98 | > 316 |
| any linear map of x, of any rank | ≥ 316.98 | > 316 |
| the core L* alone | 622.43 | > 316 |
| un-gated (α = 1), with / without the norm cap | 348.81 / 349.95 | > 345 |

300 of each total is the spread of the four draws at (1,0), which no function of x can remove. The gate also wins
on the colliding bucket alone (`w_bucket_err`: < 310 against > 345).

**3. Swap** (`anti_jump`). Prototypes (0,0), (−1,0), (1,0), K = 2, query (t,0) through t = 0, where d₂ = d₃ = 1. The Top-2
softmax weight of (1,0) has left limit 0 and right limit e^{−β}/(1+e^{−β}) > 0 for every β, so no tie-breaking
rule repairs it. The bump weights are continuous there for every choice of parameters.

## 6. What this does not show

* The held-out win is for one explicit data set, chosen so that the spike is rarer than in training. Section 4 says
  exactly when such a win occurs and that it cannot always occur.
* The partition H is given. Nothing here says how to choose buckets, K, R_max or λ well.
* The risk formula of section 4 is for one bucket with a constant rule. The full readout also has blending, the
  local slope, V_dis, η and the cap; for it, only the witness proves a win.

## 7. Checking

Compiled with Lean 4.37.1 and Mathlib v4.37.1 (commit 58f6e1ab). From a Mathlib checkout (40 s to 4 min on the test machine):

    lake env lean /path/to/smooth-table/SmoothTable.lean

Expected: no errors or warnings, and 16 `#print axioms` lines, each listing only propext, Classical.choice, Quot.sound.
`leanchecker` (Lean's separate kernel replay) also accepts the compiled file. The file contains no `sorry`,
`admit`, `native_decide` or custom axiom. `python numeric_check.py` reproduces the decimals above in floating point; it
is not part of the proof.

Sections 1–3 of the Lean file (Ky Fan, Eckart–Young, reduced-rank regression) are adapted from
`../joint-lowrank/JointLowRank.lean`.
