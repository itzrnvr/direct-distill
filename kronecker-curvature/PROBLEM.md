### Problem: Well-Conditioned Non-Separable Kronecker-Sum Curvature Estimation Under Sample Starvation in Lean 4

Let (G_i, A_i)_{i=1}^N be paired positive semi-definite matrices with G_i ∈ ℝ^(m×m) and A_i ∈ ℝ^(n×n), representing N samples from a joint distribution where G and A are statistically dependent—specifically, the true fourth-order/operator curvature matrix

    H_true = 𝔼[ G ⊗ A ] ∈ ℝ^(mn × mn)

is NOT separable (i.e., H_true ≠ 𝔼[G] ⊗ 𝔼[A]).

In the sample-starved regime where N ≪ m * n:
1. The raw empirical estimator H_emp = (1/N) ∑_{i=1}^N (G_i ⊗ A_i) is severely rank-deficient (rank ≤ N * max_i rank(G_i) rank(A_i) ≪ mn) and ill-conditioned.
2. The standard separable Kronecker proxy H_sep = Ḡ ⊗ Ā (where Ḡ = (1/N) ∑ G_i and Ā = (1/N) ∑ A_i) has non-vanishing structural approximation error ||H_true - H_sep||_F > 0 even at N → ∞ whenever G and A co-vary.

### Your Task
1. **Closed-Form Non-Separable Estimator:** Construct a closed-form, strictly positive definite, low-storage operator estimator of the form:

    H_est = ∑_{j=1}^q (U_j ⊗ V_j) + γ I_(mn)

   with q ≪ min(m^2, n^2) and γ > 0, derived algebraically via closed-form spectral decomposition of the empirical cross-mode covariance operator (rearranged Kronecker SVD / Van Loan–Pitsianis rearrangement + analytical shrinkage) without forming or storing the dense (mn × mn) matrix.
2. **Exact Guarantees:** Prove:
   - (a) Strict positive definiteness (explicit lower bound on minimum eigenvalue λ_min(H_est) ≥ c > 0) for all N ≥ 1, guaranteeing invertibility and bounded condition number.
   - (b) Exact Frobenius optimality of the q-term rearranged Kronecker truncation over all rank-≤-q Kronecker sums, and strict improvement ||H_true - H_est||_F < ||H_true - H_sep||_F whenever the centered cross-mode correlation matrix is nonzero.
   - (c) Perturbation bound showing how accurately H_est preserves the top-r weighted singular subspace of a target matrix W ∈ ℝ^(m×n) compared to H_sep.
3. **Lean 4 Formalization (Mathlib):** Formalize the Kronecker product (`Matrix.kronecker`), the Van Loan rearrangement isomorphism, the positive-definiteness theorem, and the strict Frobenius dominance over H_sep in Lean 4.

### Hard Anti-Shortcut Constraints
- **No dense (mn × mn) cheat:** The estimator must be explicitly represented as a q-term Kronecker sum plus isotropic shift with explicit bound q < min(m^2, n^2) (specifically nontrivial for q = 2 vs q = 1).
- **True non-separability:** Do NOT assume G_i and A_i are independent or that H_true is rank-1 in Kronecker space.
- **Concrete witness:** Exhibit an explicit low-dimensional witness (e.g., m = n = 2, q = 2, N = 2) where H_emp is singular (not PosDef), H_sep has strictly larger Frobenius error than H_est, and H_est is proved `Matrix.PosDef`.
- **Concrete Mathlib definitions only:** Use Mathlib's actual `Matrix.kronecker`, `Matrix.PosDef`, and Frobenius inner product; no opaque stubs.
- **Zero proof exploits:** Zero `sorry`, zero `admit`, zero custom axioms. End with `#print axioms <main_theorem_name>` showing only standard Lean axioms.
