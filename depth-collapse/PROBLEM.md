### Problem: Closed-Form 2-to-1 Functional Collapse of Composed Nonlinear Ridge Maps and Exact Obstruction Bounds in Lean 4

Let σ : ℝ → ℝ be a concrete non-affine smooth scalar function applied coordinate-wise (specifically, take σ(t) = Real.tanh t, or σ(t) = t / sqrt(1 + t^2), or for an exact algebraic core, the quadratic-rational saturation σ(t) = t / (1 + t^2)).

Consider a 2-stage composition of nonlinear maps F = F_2 ∘ F_1 on ℝ^n:

    F_1(x) = B_1 σ(A_1 x)
    F_2(y) = B_2 σ(A_2 y)

where A_1 ∈ ℝ^(p×n), B_1 ∈ ℝ^(n×p), A_2 ∈ ℝ^(p×n), B_2 ∈ ℝ^(n×p).

We wish to collapse the 2-stage composition F_2 ∘ F_1 into a SINGLE-stage nonlinear map of strictly bounded inner width k (with k ≤ p):

    G(x) = B̃ σ(Ã x),    Ã ∈ ℝ^(k×n),  B̃ ∈ ℝ^(n×k)

over a compactly supported domain K ⊂ ℝ^n with probability measure μ (or finite ensemble {x_i}_{i=1}^N), using ONLY closed-form algebraic operations.

### Your Task
1. **Constructive Closed-Form 2-to-1 Collapse Operator:** Derive a strictly non-iterative algebraic construction (e.g., via truncated orthogonal polynomial / Taylor composition of σ ∘ (A_2 B_1 σ), Carleman linearization followed by closed-form projection back onto k ridge directions, or functional SVD over L^2(μ)) that maps (A_1, B_1, A_2, B_2) and finite moments of μ to fixed matrices (Ã, B̃) of inner width k.
2. **Quantitative Collapse Error Bound:** Prove an explicit upper bound on the L^2(μ) error ||(F_2 ∘ F_1) - G||_{L^2(μ)} in terms of the domain radius R, spectral norms of (A_1, B_1, A_2, B_2), and the tail energy dropped by truncating to width k.
3. **Matching Structural Lower Bound (Obstruction Theorem):** Prove a concrete lower bound showing that there exist explicit (A_1, B_1, A_2, B_2) where NO single-stage map G(x) = B̃ σ(Ã x) of width k can achieve zero error (quantifying the exact irreducible depth-collapse gap).
4. **Lean 4 Formalization (Mathlib):** Formalize σ concretely in Mathlib, define both F_2 ∘ F_1 and your closed-form collapsed map G, prove the explicit upper bound theorem, and prove the concrete obstruction lower bound.

### Hard Anti-Shortcut Constraints
- **No iterative solvers:** (Ã, B̃) must be computed via closed-form algebraic formulas only.
- **Fixed matrices only:** Ã ∈ ℝ^(k×n) and B̃ ∈ ℝ^(n×k) must be fixed matrices independent of x.
- **No linear-map cheat:** Do NOT choose σ(t) = c*t, do NOT assume A_2 B_1 = 0, and do NOT trivialize the composition by assuming F_1 or F_2 is the identity.
- **Beat naive depth dropping:** Include a concrete witness (e.g., n = 2, p = 2, k = 2 or 1) proving your closed-form collapsed map G achieves strictly smaller error than naive single-stage truncation (e.g., dropping F_2 or linearizing σ to its derivative at 0).
- **Zero proof exploits:** Zero `sorry`, zero `admit`, zero custom axioms. End with `#print axioms <main_theorem_name>` showing only standard Lean axioms.
