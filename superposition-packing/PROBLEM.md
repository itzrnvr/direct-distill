### Problem: Exact High-Superposition Operator Packing and Multi-Step Iterative Interference Cancellation in Lean 4

Consider compressing K target linear operators W_1, ..., W_K ∈ ℝ^(m×n) (or an overcomplete family of N ≫ d rank-1 feature directions {φ_1, ..., φ_N} ⊂ S^(d-1)) into a single shared low-dimensional space (a K× or (N/d)× superposition factor, with zero external table) by exploiting near-orthogonality (superposition) coupled with iterated nonlinear thresholding (interference cancellation):

1. **Vector-Space Superposition (Φ ∈ ℝ^(d×N), N > d):** Pack N unit vectors φ_1, ..., φ_N ∈ S^(d-1) into dimension d < N with small mutual coherence:

       μ(Φ) := max_{i ≠ j} |⟨φ_i, φ_j⟩|.

   An s-sparse coefficient vector z ∈ ℝ^N (||z||_0 ≤ s) is encoded into ℝ^d as y = Φ z and recovered via T iterations of thresholded residual cancellation:

       z^(0) = 0,    z^(t+1) = T_{τ_t}(z^(t) + Φ^T (y - Φ z^(t))).

2. **Operator-Space Superposition (S ∈ ℝ^(m×n), K ≫ 1):** Superimpose K matrices W_1, ..., W_K ∈ ℝ^(m×n) into ONE matrix S ∈ ℝ^(m×n) via fixed diagonal sign/orthogonal binding maps C_k = diag(c_k) (c_k ∈ {±1}^n):

       S := ∑_{k=1}^K W_k C_k,    ỹ_l(x) := S (C_l x) = W_l x + ∑_{k ≠ l} W_k (C_k C_l x).

### Four Mathematical Obstructions to Solve Rigorously
1. **Orthogonal Dimension Ceiling:** Standard orthogonal bases in ℝ^d hold at most d non-interfering directions (N ≤ d). Exceeding N > d inevitably introduces nonzero pairwise inner products governed by the Welch Bound.
2. **Loud-Signal Tail Drowning (1-Step Failure):** In a single linear projection Φ^T y = z + (Φ^T Φ - I_N) z, a large active component |z_1| ≫ |z_2| generates cross-talk μ |z_1| that can strictly exceed a small active tail component |z_2|, causing any 1-step linear or single-threshold readout to miss z_2 completely.
3. **Dense Matrix Superposition SNR Collapse:** Superimposing K arbitrary unstructured dense matrices into one m×n matrix S = ∑_{k=1}^K W_k C_k yields cross-talk variance scaling linearly with K - 1, collapsing SNR to 1 / (K - 1) unless structure (sparsity / low rank / iterative cancellation) is exploited.
4. **Smooth-Activation Cross-Talk Leakage:** Smooth non-zero-deadzone nonlinearities (such as t ↦ t / (1 + e^(-t))) fail to annihilate small cross-talk perturbations |η_i| < τ, allowing interference to accumulate across iterations instead of vanishing cleanly to 0.

### Your Task

#### Part A: Welch Bound & Exact Multi-Step Iterative Interference Cancellation (Recovering Drowned-Out Tails)
1. **Welch Bound (Exact Packing Limit):** For any N > d unit vectors φ_1, ..., φ_N ∈ S^(d-1) arranged as columns of Φ ∈ ℝ^(d×N), prove algebraically:

       μ(Φ) ≥ sqrt((N - d) / (d (N - 1))).

2. **1-Step Support Recovery vs. Multi-Step Iterative Cancellation ("Peeling" Loud Signals):** Let y = Φ z with ||z||\_0 ≤ s, support S* = supp(z), sorted magnitudes |z_{i_1}| ≥ ... ≥ |z_{i_s}| > 0, and coherence μ = μ(Φ).
   - Prove the exact 1-step thresholding failure condition whenever |z_{i_s}| ≤ μ ∑_{r=1}^{s-1} |z_{i_r}| (loud components drown out the tail).
   - Prove the **Exact s-Step Iterative Peeling / Cancellation Theorem**: Under the dynamic-range-independent condition (2s - 1) μ(Φ) < 1 (or exact greedy dominance |z_{i_t}| > (μ / (1 - (s - t) μ)) ∑_{r > t} |z_{i_r}|), each step identifies the largest remaining active coordinate i_t, subtracts its exact contribution from the residual r^(t) = y - Φ_{S_t} ẑ_{S_t}, and after at most s iterations recovers ALL s coordinates — including arbitrarily small tail entries |z_{i_s}| ≪ μ |z_{i_1}| — with EXACT ZERO ERROR.

#### Part B: Operator Superposition Unbiasedness, Exact SNR, and Maximum Superposition Factor K_max
1. **Exact Rademacher Unbiasedness & Variance Law:** For S = ∑_{k=1}^K W_k C_k averaged over all 2^(Kn) sign assignments c_k ∈ {±1}^n, prove algebraically:

       E[S C_l x] = W_l x,      E[||S C_l x - W_l x||_2^2] = ∑_{k ≠ l} ∑_{j=1}^n ||(W_k)_{·,j}||_2^2 x_j^2,

   proving exact SNR = 1 / (K - 1) for equal-energy unstructured matrices.
2. **Exact Escape via Sparse Superposition + Iterative Cancellation (Deriving K_max):** Suppose each operator has s active atoms per evaluation in an incoherent dictionary Φ ∈ ℝ^(d×N) and we perform T iterations of thresholded cancellation. Derive the exact closed-form maximum packing ratio N_max / d (from Welch + (2s - 1) μ < 1 and exponential packing N ~ exp(c μ^2 d)) and state the exact condition on (d, s) required to achieve 100× superposition (N / d ≥ 100) with exact zero interference error after T ≤ s iterations.

#### Part C: Lean 4 Formalization (Mathlib) & Three Concrete Non-Degenerate Witnesses
Formalize Parts A and B in Lean 4 using Mathlib, including three explicit concrete witnesses:
1. **Superposition Exceeding Ambient Dimension (N > d) Witness:** Concrete equiangular frame Φ ∈ ℝ^(2×3) (N = 3 > d = 2, exact μ = 1/2 saturating the Welch bound) or Φ ∈ ℝ^(3×6) (N = 6 = 2d, μ = 1/sqrt(5) < 1/2) proving Welch-bound tightness AND exact zero-error recovery of every 1-sparse vector in ℝ^N from ℝ^d.
2. **Multi-Step Cancellation Rescuing a Drowned-Out Tail Witness:** Concrete 2-sparse vector z with loud entry z_1 = 10 and small tail z_2 = 1 through a concrete frame Φ (N > d) proving rigorously that 1-step thresholding FAILS to isolate z_2, yet 2-step iterative interference cancellation removes φ_1 z_1 and recovers z_2 = 1 with strictly 0 error.
3. **Operator Superposition Unbiasedness & Sparse Escape Witness:** Concrete K = 2 matrices W_1, W_2 ∈ ℝ^(2×2) proving exact finite-sum Rademacher unbiasedness, exact variance equality, AND an explicit sparse-support case where iterative thresholding recovers W_1 x with 0 error from the single superposed matrix S.

### Hard Anti-Shortcut Constraints
- **No external tables:** Every recovery operator must use ONLY the superposed matrix/frame (Φ or S) and fixed small binding vectors c_k ∈ {±1}^n — zero external lookup tables.
- **No target oracle:** Thresholding and iterative peeling steps must operate strictly on the encoded vector y = Φ z (or S C_l x), NEVER peeking at true support S* or true z.
- **Exact finite algebra & real arithmetic:** Prove the Welch bound, peeling recovery, and Rademacher expectations using concrete Mathlib `Matrix`, `Finset.sum`, `Real.sqrt`, `abs` — no opaque stubs.
- **Zero proof exploits:** Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms. End with `#print axioms <main_theorem_name>` showing only `[propext, Classical.choice, Quot.sound]`.
