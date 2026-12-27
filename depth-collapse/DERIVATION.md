# Closed-form 2-to-1 collapse: derivation

Lean: `DepthCollapse.lean`. Names in `code` are the Lean names.

## Setting

- σ(t) = t/(1+t²), F(x) = B₂σ(A₂B₁σ(A₁x)), and μ is a probability measure on ‖x‖ ≤ R.
- L = B₂A₂B₁A₁ is the linear part of F.
- c(x) = B₂[A₂B₁(A₁x)^∘3 + (A₂B₁A₁x)^∘3] is the cubic part, so F = L − c + O(‖x‖⁵).
- Lower-case a₁, b₁, a₂, b₂ are spectral norms.
- κ = b₂(a₂b₁a₁³ + (a₂b₁a₁)³) (`kap`) and s = b₂a₂b₁a₁ (`gain`).

## 1. The operator (`collapseA`, `collapseB`)

1. **Directions.** K = L 𝔼[xxᵀ] Lᵀ, with sorted eigenpairs (λᵢ, uᵢ). Keep u₁…u_k. Ridge j is
   ℓⱼ(x) = uⱼᵀLx.
2. **Scales.** Along ridge j, σ(αℓ)/α = ℓ − α²ℓ³ + …, so the least-squares match to the cubic part is
   τⱼ = 𝔼[(uⱼᵀc) ℓⱼ³] / 𝔼[ℓⱼ⁶]. Set αⱼ = √max(τⱼ, δ). The floor δ > 0 is needed because no real
   scale produces negative curvature.
3. **Input matrix.** Ã = diag(α) U_kᵀ L.
4. **Readout.** With ψ = σ(Ãx), B̃ = 𝔼[Fψᵀ] 𝔼[ψψᵀ]⁺.

Steps 1–3 use moments of μ up to order 6. Step 4 uses second moments of the features ψ and F, which
are finite sums for an ensemble. The readout B₀ = U_k diag(α)⁻¹ (`momB`) uses only the
polynomial moments, and the upper bound below already holds for it.

"Closed form" here includes a symmetric eigendecomposition, the finite-dimensional functional SVD.
There is no optimisation loop, but eigenvalues of a general matrix have no radical formula for n ≥ 5.

## 2. Upper bound (`collapse_upper`)

    ‖F − G‖ ≤ (Σ_{i≥k} λᵢ)^{1/2} + 2κR³ + δ(sR)³      (norms in L²(μ), i counted from 0)

Split F − B₀σ(Ãx) into three parts:

- **F − L.** |σ(t) − t| ≤ |t|³ and σ is 1-Lipschitz, which gives κR³.
- **L − U_kU_kᵀL.** Its L² norm is exactly the spectral tail.
- **U_k(ℓ − σ(αℓ)/α).** This is at most ‖(αⱼ²ℓⱼ³)ⱼ‖. Cauchy–Schwarz gives
  |τⱼ|·‖ℓⱼ³‖ ≤ ‖uⱼᵀc‖, and Bessel over j gives ‖c‖ ≤ κR³ with no factor of √k. The floor adds δ(sR)³.

Replacing B₀ by B̃ can only lower the error, by exactly 𝔼‖(B̃ − B₀)ψ‖² in the square
(`lsqB_pythagoras`). This needs no invertibility of the Gram matrix.

## 3. Lower bounds for every width-k map

Take any G' = B'σ(A'x) with k columns in B'. Project onto the orthogonal complement of range B', which has
dimension at least n − k. That removes G', and Ky Fan's inequality bounds what is left of F:

- `single_stage_lower`: ‖F − G'‖ ≥ (Σ_{i≥k} λᵢ(𝔼[FFᵀ]))^{1/2}.
- `single_stage_lower_lin`: ‖F − G'‖ ≥ (Σ_{i≥k} λᵢ(K))^{1/2} − κR³, the same tail as the upper bound.
- `collapse_near_optimal`: ‖F − G‖ ≤ ‖F − G'‖ + 3κR³ + δ(sR)³ for every competitor G'.

## 4. The explicit instance (n = p = 2)

    A₁ = [1 2; 2 1]   B₁ = [½ −½; −1 0]   A₂ = [5 0; 1 1]   B₂ = [0 −2; 1 0]

All four matrices and A₂B₁ are invertible.

**Beats naive collapses** (`beats_naive`). μ₄ is uniform on (¼,½), (½,¼), (¼,¼), (½,½), with k = 1 and 0 < δ ≤ ½.

| Map | Width | Proved | Numerical |
|---|---|---|---|
| closed form G | 1 | ≤ 1/6 | 0.067 |
| inner σ linearised, B₂σ(A₂B₁A₁x) | 2 | > 3/8 | 0.387 |
| drop F₂ | 2 | > 9/10 | 0.920 |
| fully linearised, Lx | – | > 8/5 | 1.630 |
| drop F₁ | 2 | > 7/4 | 1.766 |

**Exact width-1 gap** (`width_one_gap`). For μ₂ uniform on {½e₁, e₁}, F takes the values (360/481, ∓4/17).
The minimum error over all Ã ∈ ℝ^{1×2}, B̃ ∈ ℝ^{2×1} is exactly 4/17. It is attained at
Ã = (√2, 0), so the lower bound of section 3 is sharp.

**No width is exact** (`no_exact_collapse`). For every R > 0 and every k, no width-k map equals F on the ball.
Along e₁ the second output is σ(5/2·(σ(t) − σ(2t))), which has a pole at t = (1+i)/2. Any
Σ βⱼσ(αⱼt) with real αⱼ has poles only on the imaginary axis. This covers k = p = 2, where the rank
bound of section 3 says nothing.

## 5. Removing the small-radius restriction (`globalG`)

Sections 1–3 expand around 0, so they only say something for small R. The construction below does not
expand at all.

**Dictionary.** Candidate rows for Ã are:

- the rows of A₁, A₂B₁A₁ and A₂;
- the Taylor rows of section 1;
- *rational-fit rows* (`ratA`). Take a principal output component f = uⱼᵀF, where uⱼ is an eigenvector of 𝔼[FFᵀ], and the
  regression direction s = ℓᵀx with ℓ = 𝔼[xxᵀ]⁺𝔼[f x]. If f = βσ(αs) then f(1 + α²s²) = βαs, which is
  linear in (α², βα). Its least-squares solution is a ratio of moments (`ratScale`), and it
  recovers α² exactly at any radius when f is such a ridge and the moment determinant is non-zero (`ratScale_exact`);
- a dyadic grid with entries in [−2^N, 2^N] and spacing 2^−N.

**Selection.** For each choice of k rows, the best readout is the Gram pseudo-inverse formula, and its error is
the closed form 𝔼‖F‖² − 𝔼‖B̃ψ‖² (`fitErr_sq`). Keep the smallest. This is a finite minimum of explicit
formulas; nothing is iterated.

**Guarantees, at every radius:**

| Lean name | Statement |
|---|---|
| `global_near_optimal` | ‖F − G_N‖ ≤ ‖F − B'σ(A'x)‖ + ‖B'‖√(kn)·R·2^−N for every B' and every A' with entries in [−2^N, 2^N] |
| `global_tendsto_optimal` | ‖F − G_N‖ → the infimum over all width-k maps |
| `global_certificate` | ‖F − G_N‖² ≤ Σ_{i≥k} λᵢ(𝔼[FFᵀ]) + Σⱼ 𝔼(fⱼ − βⱼσ(ãⱼ·x))², for any β, with ãⱼ the rational-fit rows |
| `global_suboptimality` | the squared excess over any width-k competitor is at most that second sum |
| `global_cap` | ‖F − G_N‖ ≤ b₂√p/2, independent of R |
| `global_le_collapse` | never worse than section 1, so the bounds of section 2 still apply |
| `global_le_naive` | for k = p and *every* instance, never worse than dropping F₁ or F₂, or linearising the inner σ |

**Numerical comparison** (instance of section 4; "optimum" is a multi-start search):

| Data | k | section 1 | G₀ | optimum | best naive |
|---|---|---|---|---|---|
| four points μ₄ | 1 | 0.067 | 0.0237 | 0.0227 | 0.387 |
| disc, R = 1 | 1 | 0.335 | 0.3042 | 0.3041 | 0.402 |
| disc, R = 1 | 2 | 0.297 | 0.1497 | 0.1462 | 0.402 |
| disc, R = 3 | 1 | 0.438 | 0.3516 | 0.3516 | 0.576 |
| disc, R = 3 | 2 | 0.437 | 0.1767 | 0.1741 | 0.576 |

On μ₄, `witness_near_optimal` proves error ≤ 1/40 for G₁ and ≥ 1/47 for every width-1 map.

## 6. A positive gap for every width

**Along e₁** (`axis_gap`). Let f(t) = σ(5/2(σ(t) − σ(2t))) = t·N_f(s)/D_f(s) with s = t², deg N_f = 3, deg D_f = 4 and
D_f(i/2) = 0. A width-k map gives g(t) = t·N(s)/D(s) with D = Πⱼ(1 + αⱼ²s)/(1 + αⱼ²).

- W = N·D_f − D·N_f has degree ≤ k + 3, so its values at k + 4 nodes determine it.
- At a node with t ≤ 1, |W(tᵢ²)| ≤ (D_f(tᵢ²)/tᵢ)·|g(tᵢ) − f(tᵢ)|, because 0 ≤ D ≤ 1 there.
- At s = i/2, |W| = |D|·|N_f| ≥ 8·5^{−k/2}, because each factor has modulus at least 1/√5 for every real αⱼ.

Lagrange interpolation gives 8·5^{−k/2} ≤ Σᵢ wᵢ|g(tᵢ) − f(tᵢ)| with explicit weights wᵢ, whatever α and β are.

**Consequences:**

- `every_width_gap`: on k + 4 equispaced points of (0, ρ]·e₁, every width-k map has L² error at least
  γ_k/√(k+4) > 0, with γ_k (`gapC`) explicit.
- `measure_gap`, `uniformBall_gap`: the same holds with one positive constant per (R, k) for any probability
  measure with density bounded below on the ball, in particular the uniform one. Restricted to a ray {t·d}, a
  width-k map is again a sum of k ridges in t, so the bound along e₁ applies on *every* ray, and F is Lipschitz, so it
  survives on an open cone around e₁. Integrating over the cone gives the L² bound.

The constant is not sharp. On the equispaced points with ρ = 1 it gives 3.1·10⁻³, 4.2·10⁻⁴, 5.4·10⁻⁵ for
k = 1, 2, 3, against 0.17, 0.0070, 0.0037 found numerically for the second output.

## 7. Measures

`Mean` is an expectation functional. Two instances are constructed: `Mean.ensemble` (weighted finite
ensembles) and `Mean.ofMeasure` (∫ · dμ for any probability measure carried by the ball). `err_ofMeasure`
confirms that the error is then √(∫‖F − G‖² dμ), so every theorem above applies to ordinary integrals.

## 8. What remains

- The grid has (2·4^N + 1)^n rows, and the selection tries every k-tuple of dictionary rows, so the convergence
  guarantee costs time exponential in kn. The dictionary without the grid is cheap, but its accuracy is
  covered by `global_certificate`, not by the 2^−N rate.
- The table in section 5 is for the one instance of section 4. On random n = p = 3 instances, a similar
  dictionary without the A₂ and grid rows was less tight: the ratio of its error to the best error found by search
  had median 1.09 (k = 1) and 1.31 (k = 2), and worst case 1.24 and 1.86.
- The gap constant of section 6 decays like 5^{−k/2} or faster and is loose. For the ball the constant is proved
  to exist; its value is not stated.
- σ is t/(1+t²) throughout. The pole argument is specific to it; tanh and t/√(1+t²) are not treated.

## 9. Checking the Lean file

Compiled with Lean 4.37.1 and Mathlib v4.37.1: exit code 0, no warnings. The file contains no `sorry`, `admit`,
custom `axiom` or `native_decide`. `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for both
`depth_collapse_main` (small radius and the concrete instance) and `depth_collapse_global` (sections 5–7).

It needs a Mathlib build that includes the measure-theory modules listed in its imports. From such a checkout,
run `lake env lean <path to DepthCollapse.lean>`.
