### Problem: Closed-Form Decoupled Low-Rank + C^0/C^1-Smooth Collision-Safe Local-Rule Lookup Approximation in Lean 4

Let X = [x_1, ..., x_N] ∈ ℝ^(n×N) be a finite ensemble of input state vectors and Y = [y_1, ..., y_N] ∈ ℝ^(d×N) be target vectors representing a map y_i = F(x_i) composed of:
1. A globally smooth low-rank linear trend L x, plus
2. A localized, nonlinear residual r(x) containing both polynomial/even interactions (such as coordinate squares) and high-amplitude localized spikes.

We seek a strictly closed-form hybrid approximator of the form:

    F̃(x) = L x + Δ_safe(x)

where L ∈ ℝ^(d×n) is a fixed matrix with rank(L) ≤ r < min(d, n), and Δ_safe(x) is retrieved from a finite external prototype/bucket dictionary using a fixed parameter-free nonlinear feature lift φ : ℝ^n → ℝ^p (specifically including degree-2 coordinates: linear terms, squares x_j^2, and pairwise products x_j x_l).

### Four Failure Modes to Solve Algebraically
1. **Sequential Leakage:** Computing L first via plain SVD on (X, Y) and storing residuals (Y - L X) in a bucket table allows localized high-amplitude spikes to corrupt the top-r singular subspace of L.
2. **Linear Addressing Blind Spot:** Computing linear cross-covariance R X^T to organize prototype addresses completely misses symmetric/even deterministic rules (e.g., r(x) = x^2 on symmetric ensembles gives zero linear slope).
3. **Top-K Neighbor-Swap Discontinuity:** Standard Top-K kernel / softmax interpolation over the K nearest prototypes jumps discontinuously whenever the K-th and (K+1)-th nearest prototypes exchange order (d_K = d_{K+1}).
4. **Collision Poisoning & Overfitting:** When bucket/prototype count B < N (unavoidable collisions), naive un-gated lookup (or unregularized local linear fits) can produce strictly WORSE squared error than pure low-rank approximation or a pure closed-form lifted linear predictor (no table).

### Your Task

#### Part A: Closed-Form Decoupled Core–Table Split (Frisch–Waugh–Lovell)
Given a fixed partition / bucket indicator matrix H ∈ {0, 1}^(B×N) with B < N (every column has one 1, every bucket nonempty, so collisions occur), define the orthogonal projection P_H = H^T (H H^T)^(-1) H onto the piecewise-constant bucket subspace and its complement P_H^⊥ = I_N - P_H.
1. Derive in closed form the decoupled rank-≤-r core L* minimizing the joint objective ||Y - L X - T H||_F^2 over (rank(L) ≤ r, T ∈ ℝ^(d×B)) by projecting through P_H^⊥ first (single closed-form SVD / reduced-rank regression on (X P_H^⊥, Y P_H^⊥), no iterative ADMM/ALS), and recover the exact optimal bucket table T* = (Y - L* X) H^T (H H^T)^(-1).
2. Prove that (L*, T*) achieves squared error strictly less than or equal to sequential SVD-then-table (L_seq, T_seq) always, and give exact algebraic conditions for strict improvement (<).

#### Part B: Globally Continuous Top-K Truncated-Bump Readout + Collision-Safe Gating
Let {p_1, ..., p_M} ⊂ ℝ^k be M pairwise distinct prototype addresses (with M ≥ K + 1, K ≥ 1), each storing:
- A shrunk local affine rule (or constant vector as the λ_loc → ∞ limit): r̂_j(z) = r̄_j + W_j (z - z̄_j) with rank(W_j) ≤ 1 (ridge-regularized so sparse/noisy buckets shrink toward r̄_j), and
- A nonnegative stored empirical collision variance σ_j^2 ≥ 0.

For any query address a ∈ ℝ^k, let d_j(a) = ||a - p_j||_2 and let d_{(K+1)}(a) be the (K+1)-th smallest distance among {d_1(a), ..., d_M(a)}. For fixed R_max > 0, ε > 0, η > 0, ρ > 0, define the cutoff radius ρ_cut(a) = min(d_{(K+1)}(a), R_max), unnormalized quadratic bump weights:

    w̃_j(a) = max(0, 1 - d_j(a) / ρ_cut(a))^2,      w_j(a) = w̃_j(a) / (ε + ∑_{l=1}^M w̃_l(a))

and the gated, norm-capped readout:

    μ(a, z) = ∑_{j=1}^M w_j(a) r̂_j(z)
    V_dis(a, z) = ∑_{j=1}^M w_j(a) ||r̂_j(z) - μ(a, z)||_2^2
    σ̄^2(a) = ∑_{j=1}^M w_j(a) σ_j^2
    α(a, z) = ||μ(a, z)||_2^2 / (||μ(a, z)||_2^2 + V_dis(a, z) + σ̄^2(a) + η)
    Δ(a, z) = α(a, z) μ(a, z)
    Δ_safe(a, z) = Δ(a, z) * (ρ / sqrt(||Δ(a, z)||_2^2 + ρ^2))

Prove rigorously:
1. **Strict Sparsity:** For every a ∈ ℝ^k, at most K terms have w_j(a) > 0 (since pairwise distinctness implies d_{(K+1)}(a) > 0 everywhere, and any j with d_j(a) ≥ d_{(K+1)}(a) has w̃_j(a) = 0).
2. **Global Continuity Across Neighbor Swaps:** Prove that w_j(a), μ(a, z), α(a, z), and Δ_safe(a, z) are **globally continuous** on ℝ^k (specifically across every K ↔ K+1 tie hyperplane where d_K(a) = d_{K+1}(a)), AND exhibit a concrete proof that standard Top-K softmax weighting is **discontinuous** at such a tie.
3. **Exact Trust-Region Bound:** Prove ||Δ_safe(a, z)||_2 < ρ globally for all (a, z), and ||Δ_safe(a, z)||_2 → 0 smoothly when all prototypes lie beyond R_max or when disagreement/collision variance diverges.
4. **Collision-Safe Shrinkage Optimality (Non-Harm):** Under bucket collisions with empirical within-bucket mean r̄_b and variance σ_b^2 (or held-out collision noise variance), derive the exact Wiener/James-Stein scalar gate α_b ∈ [0, 1] and prove exact algebraic conditions under which the gated table strictly beats BOTH pure core (α_b = 0) AND un-gated lookup (α_b = 1), AND prove whether any universal strict win is possible across all unseen distributions (just as in statistical estimation).

#### Part C: Lean 4 Formalization (Mathlib) & Concrete Non-Degenerate Witnesses
Formalize Parts A and B in Lean 4 using Mathlib, including **three explicit concrete witnesses**:
1. **Quadratic Blind-Spot Witness:** A concrete symmetric ensemble (e.g., x ∈ {-2, -1, 0, 1, 2}, r(x) = x^2) proving linear least-squares slope is identically 0, while degree-2 feature lifting φ(x) = (x, x^2) achieves exact separation / zero error.
2. **Anti-Leakage & Beats-Baseline-B Witness:** An explicit finite ensemble (e.g., n = 2, d = 2, r = 1, N ≥ 4, B < N with genuine collisions and a localized spike) proving:
   - `Matrix.rank L* ≤ r`,
   - FWL decoupled (L*, T*) strictly beats sequential SVD-then-table,
   - Gated lookup strictly beats BOTH (i) pure low-rank core (no table), (ii) closed-form degree-2 lifted linear predictor alone WITHOUT a lookup table (Baseline B), and (iii) un-gated lookup (α = 1) on a colliding bucket.
3. **Anti-Jump Continuity Witness:** Explicit proof that the K+1 truncated bump weight function is continuous at a concrete neighbor-swap point d_K(a_0) = d_{K+1}(a_0), whereas standard Top-K softmax has a strictly positive jump discontinuity at the exact same point.

### Hard Anti-Shortcut Constraints
- **No iterative solvers:** Every formula (L*, T*, local shrunk rank-1 rules W_j, gates α_b) must be strictly closed-form finite linear algebra (no ADMM, ALS, SGD, or iterative optimization loops).
- **Fixed parameters & no query oracle:** L*, T*, W_j, and bucket/prototype statistics σ_j^2 must be fixed after fitting and MUST NOT depend on knowing the true target y(x) at query time.
- **Strict rank & collision constraints:** Explicitly prove `Matrix.rank L* ≤ r`, `Matrix.rank W_j ≤ 1`, and `B < N` (non-injective partition).
- **Beat Baseline B explicitly:** You must show the external lookup table genuinely reduces error beyond a closed-form lifted linear predictor on the same lifted features φ(x).
- **Concrete Mathlib definitions only:** Use actual Mathlib `Matrix`, `Matrix.rank`, `Real.sqrt`, `Continuous`, `EuclideanSpace`, and Frobenius inner product—no opaque stubs.
- **Zero proof exploits:** Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms. End with `#print axioms <main_theorem_name>` showing only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
