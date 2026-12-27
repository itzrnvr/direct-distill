# Closed-Form Joint Low-Rank Compression for Real SwiGLU (`SiLU`) Blocks: Derivation

Lean: `SiluJointLowRank.lean`. Python check: `numeric_check.py`.

## 1. Exact Real Calculus of `SiLU`

Define `sigmoid t = (1 + exp(-t))⁻¹`, `silu t = t * sigmoid t`, and
`siluDeriv t = sigmoid t * (1 + t * (1 - sigmoid t))` directly over Mathlib's `Real.exp`.

- `hasDerivAt_sigmoid`, `hasDerivAt_silu`, `hasDerivAt_siluDeriv`: exact first and second derivatives.
- `siluDeriv_neg`: exact reflection identity `siluDeriv (-t) = 1 - siluDeriv t`.
- `abs_siluDeriv_le` & `abs_silu_sub_le`: via `eleven_lt_exp_twelve_fifths` (`11 < exp(12/5)`) and
  `siluDeriv_neg`, proves `∀ t, |siluDeriv t| ≤ 11 / 10` and the global Lipschitz bound
  `∀ a b, |silu a - silu b| ≤ (11 / 10) * |a - b|`.
- `silu_linear_rem_le`: exact global quadratic remainder `∀ t, |silu t - t / 2| ≤ t² / 4`.
- `silu_quad_rem_le`: exact global quartic remainder `∀ t, |silu t - (t / 2 + t² / 4)| ≤ t⁴ / 48`.
- `silu_not_saturating`: explicit counterexample (`a = 10, b = 11`) proving
  `(2 / √(1 + a²)) * |a - b| < |silu a - silu b|` — refuting `joint-lowrank`'s saturating-odd
  bound for real `SiLU`.
- `silu_unique_global_min`: proves existence and uniqueness of `t* ∈ (-13/10, -12/10)` solving
  `t* + 1 + exp t* = 0`, with `silu t* = t* + 1 > -28/100`, `StrictAntiOn silu (Iic t*)`,
  `StrictMonoOn silu (Ici t*)`, and `∀ t, silu t* ≤ silu t`.

## 2. Spectral Truncation & Closed-Form Rank-`≤ r` Output Refit

Using the descending spectral decomposition (`eigU`, `lamS`) of real symmetric matrices:

- `topPinv hK r`, `topProj hK r`, `symPinv hK`: exact rank-`≤ r` truncated pseudoinverse,
  orthogonal projector, and Moore–Penrose pseudoinverse (`topProj_rank_le`, `topPinv_rank_le`,
  `topPinv_mul_self`, `topProj_idem`, `topProj_isSymm`).
- `lsqR Y Φ = Y Φᵀ (Φ Φᵀ)⁺` and `refitW Y Φ r = topProj (R Φ Yᵀ) r * R`: exact closed-form
  optimal rank-`≤ r` output readout.
- `refitW_rank_le` & `refitW_le_any`: proves `Matrix.rank (refitW Y Φ r) ≤ r` and global optimality
  `‖Y - refitW Y Φ r * Φ‖_F² ≤ ‖Y - W * Φ‖_F²` over **every** `W` with `Matrix.rank W ≤ r`
  (via projection Pythagorean decomposition and Ky Fan's variational inequality).

## 3. Closed-Form Joint Solver, All-Scale Perturbation & Bilinear Remainder

- `truncRow F X M hM r = F X (Xᵀ M X)⁺ᵣ Xᵀ M`, proven `Matrix.rank ≤ r` (`truncRow_rank_le`).
- `modeGramU`, `modeGramV`: mode-Gram matrices `Uᵀ ((Wᵀ W) ⊙ (V (X Xᵀ) Vᵀ)) U` and symmetric
  partner for the leading-order bilinear tensor `(1/2) W (U x ⊙ V x)`, defining `jointStudent`.
- `unitInfluence`, `unitDiagV`, `unitDiagU`, `unitStudent`: all-scale diagonal-metric student using
  the exact global Lipschitz constant `11 / 10` (no small-radius Taylor restriction).
- `refitStudent` & `refitStudent_le`: implements the closed-form rank-`≤ r` optimal output refit
  (`refitW`) on any student `(Ut, Vt, Wt)`, preserving `rank ≤ r` and never increasing loss.
  *(Note: `SiluJointLowRank.lean` formally proves this closed-form output refit `refitStudent`
  rather than the optional 2-step `V` row/col polish.)*
- `solver`: picks the best (by exact `swigluLoss`) among `seqStudent`, `jointStudent`, and
  `unitStudent` (each with exact `refitW`).
- `solver_le_seq`: guarantees `rank Ũ ≤ r`, `rank Ṽ ≤ r`, `rank W̃ ≤ r`, and
  `swigluLoss (solver) ≤ swigluLoss (seqStudent)`.
- `solver_lt_seq_iff`: exact iff characterization of strict improvement over `seqStudent`.
- `silu_perturbation_bound`: all-scale Frobenius bound valid for every activation magnitude
  (using `11 / 10`, with zero saturation assumption):

      swigluLoss Y X Ut Vt (refitW Y Φ r) ≤
        2 ‖W‖_F² (‖silu(U X)‖_F² ‖ΔV‖_F² + (11/10)² ‖ΔU‖_F² ‖Vt X‖_F²).

- `swiglu_tensor_rem_le`: exact global leading-order bilinear remainder bound:

      ‖swiglu U V W X - (1/2) W ((U X) ⊙ (V X))‖_F² ≤ (1/16) ‖W‖_F² ‖U X‖_F⁴ ‖V X‖_F².

## 4. Concrete Non-Degenerate Witness (`n = m = N = 2, r = 1`)

`witness_silu_joint_beats_seq`: for invertible `U = V = diag(2, 1)`, `W = diag(1/20, 1)`, and
`X = diag(1/10, 1/10)` (`det ≠ 0` on all four matrices), the rank-`≤ 1` candidate keeping
coordinate 1 (`wCandU = wCandV = wCandW = diag(0, 1)`) achieves strictly lower exact real-`SiLU`
squared loss `((1/20) * silu(1/5) * (1/5))² ≤ (1/500)²` than the coordinate-0 sequential truncation
`diag(2, 0), diag(2, 0), diag(1/20, 0)` whose loss is `(silu(1/10) * (1/10))² ≥ (1/200)²`.

## 5. Build & Axiom Audit

Verified with Lean 4.16.0 and Mathlib `v4.16.0` (exit code `0`, zero warnings, zero
`sorry`/`admit`/`native_decide`/custom axioms):

```text
'SiluJointLowRank.silu_joint_lowrank_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'SiluJointLowRank.silu_unique_global_min' depends on axioms: [propext, Classical.choice, Quot.sound]
'SiluJointLowRank.silu_perturbation_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SiluJointLowRank.swiglu_tensor_rem_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'SiluJointLowRank.witness_silu_joint_beats_seq' depends on axioms: [propext, Classical.choice, Quot.sound]
```
