# Closed-Form Second-Order Curvature-Coupled Error Cancellation in Composed \(C^2\) Maps

Consider a 2-step composition of smooth nonlinear maps on \(\mathbb{R}^n\):

\[
y = F_1(x) = \psi_1(A_1 x), \qquad z = F_2(y) = \psi_2(A_2 y + b_2)
\]

where \(A_1, A_2 \in \mathbb{R}^{n \times n}\), \(b_2 \in \mathbb{R}^n\), and \(\psi_1, \psi_2 : \mathbb{R} \to \mathbb{R}\) are concrete \(C^2\) scalar functions applied coordinate-wise with nonzero second derivative (e.g., \(\psi_2(t) = \arctan t\) or \(\psi_2(t) = t^2 / (1 + t^2)\)).

Suppose \(x\) is drawn from a finite ensemble \(\{x_i\}_{i=1}^N\), and \(A_1\) is replaced by a fixed rank-\(\le\)-\(r\) approximation \(\tilde A_1\), producing perturbed intermediate states \(\tilde y_i = \psi_1(\tilde A_1 x_i) = y_i + \delta_i\) with nonzero drift \(\delta_i \ne 0\).

Replacing \((A_2, b_2)\) with fixed compressed parameters \((\tilde A_2, \tilde b_2)\) subject to \(\mathrm{rank}(\tilde A_2) \le r\), standard first-order cross-covariant alignment minimizes only the pre-nonlinearity linear mismatch \(\sum_i \|(A_2 y_i + b_2) - (\tilde A_2 \tilde y_i + \tilde b_2)\|_2^2\), ignoring the nonlinear curvature distortion

\[
F_2(y + \delta) - F_2(y) \approx D\psi_2(A_2 y + b_2) \odot (A_2 \delta) + \tfrac{1}{2} D^2\psi_2(A_2 y + b_2) \odot (A_2 \delta)^{\odot 2}
\]

in the true post-nonlinearity output objective

\[
L_{\mathrm{out}}(\tilde A_2, \tilde b_2) = \sum_{i=1}^N \|\psi_2(A_2 y_i + b_2) - \psi_2(\tilde A_2 \tilde y_i + \tilde b_2)\|_2^2.
\]

## Requirements & Anti-Shortcut Constraints

1. **Closed-form second-order compensation:** Strictly closed-form algebraic update computing fixed \((\tilde A_2, \tilde b_2)\) with \(\mathrm{rank}(\tilde A_2) \le r\) incorporating both \(D\psi_2\) and the second-order curvature/bias correction induced by \(D^2\psi_2\) and the residual covariance of \(\delta_i\), without iterative solvers.
2. **Strict dominance over first-order alignment:** Explicit quantitative theorem showing exact conditions under which the curvature-coupled update strictly outperforms optimal first-order cross-covariant alignment on the true nonlinear objective \(L_{\mathrm{out}}\).
3. **Lean 4 formalization (Mathlib):** Concrete \(\psi_2\), exact Taylor expansion and second-order remainder bound, both the first-order baseline and second-order closed-form update, and proof of the strict improvement theorem.
4. **Hard constraints:** Fixed parameters independent of \(x_i\); explicit `Matrix.rank Ã_2 ≤ r` proof; strict inequality on true \(L_{\mathrm{out}}\); concrete finite witness (`n = 2, r = 1`, \(\delta_i \ne 0\), high curvature); zero `sorry`, zero `admit`, zero custom axioms, ending with `#print axioms`.
