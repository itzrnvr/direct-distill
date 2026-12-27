### Problem: Simultaneous Closed-Form Low-Rank Decomposition of Coupled Bilinear-Nonlinear Operators in Lean 4

Let U, V ∈ ℝ^(m×n) and W ∈ ℝ^(n×m) be fixed real matrices, and let g : ℝ → ℝ be a concrete C^2 scalar function applied coordinate-wise with g(0) = 0, g'(0) ≠ 0, and bounded derivatives (specifically, take g(t) = t / sqrt(1 + t^2) or g(t) = Real.arctan t). Define the nonlinear operator H : ℝ^n → ℝ^n by:

    H(x) = W ( g(U x) ⊙ (V x) )

where ⊙ denotes the coordinate-wise Hadamard product. Let X = [x_1, ..., x_N] ∈ ℝ^(n×N) be a finite ensemble of input vectors with Gram matrix Σ = X X^T.

We seek fixed low-rank matrices Ũ, Ṽ ∈ ℝ^(m×n) and W̃ ∈ ℝ^(n×m) satisfying rank(Ũ) ≤ r, rank(Ṽ) ≤ r, rank(W̃) ≤ r (with r < min(m, n)) to minimize the ensemble reconstruction error:

    E(Ũ, Ṽ, W̃) = ∑_{i=1}^N || H(x_i) - W̃ ( g(Ũ x_i) ⊙ (Ṽ x_i) ) ||_2^2

### Baseline to Beat (Sequential Truncation + Optimal Stage-2 Refit)
Define the standard sequential baseline (Ũ_seq, Ṽ_seq, W̃_seq) as:
1. Compute Ũ_seq and Ṽ_seq independently as the Σ-weighted best rank-r approximations of U and V (minimizing ||(U - Ũ)X||_F^2 and ||(V - Ṽ)X||_F^2).
2. Compute W̃_seq as the exact closed-form rank-≤-r minimizer of ∑_i ||H(x_i) - W̃ (g(Ũ_seq x_i) ⊙ (Ṽ_seq x_i))||_2^2.

### Your Task
1. **Simultaneous Closed-Form Solver:** Derive a strictly non-iterative algebraic method (e.g., via leading-order symmetric 3rd-order tensor / bilinear contraction W(Ux ⊙ Vx) coupled with Taylor remainder control, generalized SVD, or joint subspace projection) that computes (Ũ, Ṽ, W̃) jointly using only finite matrix/tensor factorizations and linear solves.
2. **Error Bound & Strict Improvement:** Prove a concrete upper bound on E(Ũ, Ṽ, W̃) including the nonlinear remainder of g, and prove exact algebraic conditions under which your joint construction achieves E(Ũ, Ṽ, W̃) < E(Ũ_seq, Ṽ_seq, W̃_seq) strictly.
3. **Lean 4 Formalization (Mathlib):** Formalize H, the concrete nonlinear function g, the rank constraints, the sequential baseline, and the main theorem in Lean 4.

### Hard Anti-Shortcut Constraints
- **No iterative solvers:** Every step must be closed-form algebraic operations (no gradient-based methods, alternating least squares loops, or numerical optimization routines).
- **Fixed matrices only:** Ũ, Ṽ, W̃ must be fixed matrices independent of individual columns x_i.
- **Strict rank preservation:** Explicitly prove `Matrix.rank Ũ ≤ r`, `Matrix.rank Ṽ ≤ r`, and `Matrix.rank W̃ ≤ r` in Lean.
- **Concrete nonlinear g:** Do NOT replace g with a linear map g(t) = c*t or an opaque stub; prove all derivative/remainder bounds directly for your concrete Mathlib function.
- **Non-degenerate witness:** Provide an explicit low-dimensional witness (e.g., n = m = 2 or 3, r = 1) proving all hypotheses are satisfiable and E(Ũ, Ṽ, W̃) < E(Ũ_seq, Ṽ_seq, W̃_seq) strictly.
- **Zero proof exploits:** Zero `sorry`, zero `admit`, zero custom axioms. End with `#print axioms <main_theorem_name>` showing only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
