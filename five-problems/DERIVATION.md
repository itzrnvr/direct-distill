# Five formalised problems: statements, corrections and proofs

The original statement is in [PROBLEM.md](PROBLEM.md), unchanged. Section 0 lists the claims in it that turned out to be
false; "the brief" below means that statement.

One Lean file per problem, each self-contained, ending in one main theorem. Lean names are in `code`.

| File | Main theorem |
|---|---|
| `P1_MarginBudget.lean` | `problem1_main` |
| `P2_GaugeFactor.lean` | `problem2_main` |
| `P3_BilinearSketch.lean` | `problem3_main` |
| `P4_SelectiveGate.lean` | `problem4_main` |
| `P5_TreeCoupling.lean` | `problem5_main` |

## 0. Where the brief was false or incomplete

Each correction is proved, and the first three false claims have a Lean counterexample.

| Claim in the brief | What is true | Lean |
|---|---|---|
| **P1 A.1** argmax is kept iff ⟨ĥ − h, e_i* − e_k⟩ < Δ_k | The sign is reversed: it needs ⟨h − ĥ, e_i* − e_k⟩ < Δ_k. As written it fails in both directions | `argmax_iff`, `stated_criterion_false` |
| **P3 A.2** the spectral bound is strictly tighter whenever ‖D‖_op < c√s | False for sparse coefficients: with one nonzero coefficient and orthonormal columns the bounds are equal. True, as an iff, when the coefficients share one magnitude | `stated_tightness_false`, `spectral_lt_triangle_iff` |
| **P3 B.2** holds for any isotropic input | Isotropy fixes second moments only. An isotropic four-point input has sketch error 0 and Frobenius residual 2. The result needs Gaussian fourth moments | `isotropy_insufficient`, `sketch_sandwich` |
| **P3 B.2** constants [1, 2] | The error is between 2 and 3 times the Frobenius residual, so [1, 3/2] after dividing by 2. The [1, 2] range is correct between the Frobenius residual and the trace objective | `sketch_sandwich` |
| **P3 A.2** tight frames tighten by √(s/d) to √s | For a tight frame with equal-magnitude coefficients the factor is exactly √d (d when squared) | `tight_frame_factor` |
| **P4 C.1** speedup above 5× at δ = 0.01 | At those numbers π* = 1/4 and the speedup is 100/29 ≈ 3.45. At δ = 0.03 it is 100/19 ≈ 5.26 | `witness_pareto` |
| **P4 A.1** k* exists for all δ ∈ [0, R₀] | It exists, uniquely, for 0 ≤ δ < R₀. At δ = R₀ the optimum is to escalate nothing | `critical_existsUnique`, `minRate_of_ge` |
| **P2 A.3** a functional bound for any σ | σ must be Lipschitz with σ(0) = 0. ReLU qualifies with L = 1 | `functional_bound`, `relu_lipschitz` |

**P3 B.2, "optimal".** The top eigenvectors of M minimise the *trace objective* exactly. For the sketch error
itself they are proved to be within a factor 2 of the best subspace, not to be the exact minimiser.

## 1. Margins and depth budget

- **Largest inscribed set.** The ellipsoid {h + Tw : ‖w‖ < r} lies in the decision cone iff
  r‖Tᵀ(e_i* − e_k)‖ ≤ Δ_k for every k (`ellipsoid_iff`). T = I gives the ball of radius
  min_k Δ_k/‖e_i* − e_k‖ (`ball_radius`). T = J_{L←l+1} gives the per-step set.
- **Transport.** u_{l+1} = A_l u_l + δ_l sums to Σ J_{L←l+1} δ_l (`transport`).
- **Divergence.** With v = βEu and p the Gibbs law, KL = log Σ p e^v − Σ p v (`kl_eq`).
  - Its second-order part is ½uᵀF_βu. The remainder is at most 4M³ when every |v_i| ≤ M ≤ ¼, which gives
    O(‖u‖³) (`cumulant_second_order`, `kl_second_order`).
  - Globally KL ≤ (β²/2)‖Eu‖². The Hessian of log-sum-exp is a variance, at most ‖v‖², and is integrated twice
    along s ↦ sv (`hessQ_le`, `cumulant_le`, `kl_le`).
- **Budget.** ε*_l = ε_tot (κ_l/τ_l)^{1/(γ+1)}/S with S = Σ τ_s(κ_s/τ_s)^{1/(γ+1)}. The minimum cost is
  S^{γ+1}/ε_tot^γ. The proof uses the tangent line of x^{−γ}, strict away from contact, plus the KKT identity.
  Uniqueness and the strict gain over uniform follow (`optBudget_optimal`, `optBudget_cost`,
  `uniform_suboptimal`).

Witnesses: an error of length 10 with zero divergence; a shorter error that flips the decision while a longer
one keeps it; τ = (16, 4, 1), cost 49 against 63.

## 2. Gauge alignment and bit cost

- **Invariance** holds for every σ and every x (`gauge_invariance`).
- **Balanced gauge.** The energy is Σ 2‖u_j‖‖d_j‖ + Σ(λ_j‖u_j‖ − ‖d_j‖/λ_j)², so λ*_j = √(‖d_j‖/‖u_j‖) is the
  unique minimiser (`lam_optimal`).
- **Signature.** (g_j, λ*u_j, d_j/λ*) is unchanged by scaling and only permuted by permutation (`sig_gauge`). So
  gauge-equivalent maps align with zero residual (`exact_recovery`), and alignment in general is exactly a
  linear assignment problem (`alignment_iff_assignment`).
- **Functional bound.** ‖F₁(x) − F₂(x)‖ ≤ L‖x‖²(‖V₁‖_F² + ‖V₂‖_F²)·‖V₁ − ΠV₂‖_F for every Π. It is linear in the
  misalignment; I do not claim the constant is the best possible.
- **Truncation** to r shared elements leaves error exactly Σ_{s>r} σ_s² (`truncate_error`).
- **Bits.** Assume a block of energy A stored at b bits has guaranteed error χ·A·4^{−b}. `quantiser` proves that a
  concrete b-bit code reaches this for bounded entries; χ is the block's peak-to-average ratio, taken as equal
  for both representations. At equal error the shared basis is cheaper iff

      Σ_{s>r} σ_s²  <  4^{−ρ} Σ_s σ_s²,     ρ = r·b_bas/E + r·b_coef/(3md)      (`bits_iff`)

  Bit rates are real numbers here, so whole-bit formats need rounding.

Witnesses: rank 3 before alignment and rank 1 after; energy 17 → 8; 364 bits against 450.

## 3. Tail bounds and sketches

- **Tail.** ‖F − F_S‖² = aᵀ(DᵀD)a ≤ ‖D‖²_op Σa_j² ≤ L²‖D‖²_op Σ⟨g_j,x⟩²⟨u_j,x⟩² (`tail_bound`). ‖·‖_op is Mathlib's
  norm of the continuous linear map.
- **Against the triangle bound.** For coefficients of one magnitude, strict iff ‖D‖_op < c√s and equal iff
  ‖D‖_op = c√s. For *all* coefficient vectors at once, never worse iff ‖D‖_op ≤ c.
- **Sketch error.** For symmetric R and Gaussian fourth moments, E[(xᵀRx)²] = 2‖R‖_F² + (tr R)²
  (`second_moment`). With T = tr((I − P)M):

      T ≤ Σ‖Q_j − PQ_jP‖_F² ≤ 2T,      2T ≤ error ≤ 4T      (`sketch_sandwich`)

- **Subspace.** By Ky Fan's inequality the top r eigenvectors of M = ΣQ_j² minimise T (`topCols_optimal`).
- **Not vacuous.** For every n an explicit finite ensemble (independent three-point coordinates) has the required
  moments (`gauss_exists`).
- **Reads.** With s numbers per code, the sketch saves reads iff rn + ms < (m − k)(2n + d). The factored code needs
  s = 2r; the brief's count r(n + m) corresponds to s = r (`sketch_factored`, `reads_iff`).
- **No oracle.** The selector is a function of the sketch values alone (`exists_selector`).

Witnesses: bounds 8 against 16; G-only sketch residual 100 and the wrong top term, joint sketch residual 9/100 and the
right one; (n, d, m, r, k) = (2, 2, 4, 1, 1) reads 16 instead of 24 with error ≤ 3/100 on the unit ball.

## 4. Selective gate

- **Optimality.** For any gate g and the threshold gate g*,

      η_k*·(π(g) − π(g*)) = Σ q_k(g_k − g*_k)(η_k* − η_k) + (δ − R(g))

  and every term is nonnegative (`dual`, `gate_optimal`). Equality forces g_k = 1 above η_k*, g_k = 0 below, and the
  whole risk budget spent (`gate_unique`).
- **Against coin flips.** Random gating is feasible, so π* ≤ 1 − δ/R₀. By uniqueness it is optimal only if η is
  constant (`minRate_lt_random`).
- **Speedup.** κ* ≥ κ iff π* ≤ 1/κ − C₀/C₁ (`speedup_ge_iff`).
- **Certificate.** P(R̂ + t ≤ R) ≤ exp(−2mt²) for a fixed threshold. Hoeffding's lemma is proved from scratch. Choosing
  the threshold from a finite grid Θ on the same sample costs a factor |Θ| (`gate_certificate`,
  `gate_certificate_grid`).
- **Observable only.** Gates are functions `Fin M → ℝ` of the score bucket. `risk_space` and `esc_space` connect them
  to the probability space.

## 5. Tree coupling

- **Coupling.** α = 1 − TV, the rejection probability is exactly TV, and the output law equals P at every symbol,
  including Q(y) = 0 and P = Q (`outLaw_eq`). With history-dependent kernels, every word keeps its exact
  probability (`pathLaw_eq`).
- **Yield.** (1 − α^{N+1})/(1 − α), derived from N independent tests rather than assumed (`chainYield_eq`).
- **Union.** Monotone, submodular, between k and min(M, Nk), and strictly below Nk when two nodes share an element.
- **Throughput.** The exact step condition, unimodality, limit 0, and a finite best N* ≥ 1 (`Phi_step_iff`,
  `Phi_unimodal`, `Phi_exists_max`). "Best" is among N ≥ 1; for poor acceptance N = 0 can beat it.
- **Star against chain.** The star wins iff α₁ + α₁α₂ < α⁽¹⁾ + α⁽²⁾. With the same first candidate, iff the
  runner-up is likelier than the whole depth-2 path (`star2_beats_chain2_iff`).

Witnesses: exact output law on three symbols; a proposal with worse KL and better acceptance; shared resources, star
beating chain, and N* = 2 as the exact optimum.

## 6. Checking

Checked with Lean 4.37.1 and Mathlib `v4.37.1`. In this folder:

    lake exe cache get
    lake build

Each file ends with `#print axioms` for its main theorem. There is no `sorry`, `admit`, `native_decide` or custom
axiom, and every printed theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. All five files also
pass `leanchecker`, Lean's separate kernel replay.
