# Five Pure Mathematical Problems for Lean 4 (Mathlib) Formalization

Each problem below is completely self-contained, purely mathematical (linear algebra, optimization, spectral theory, probability, and Lean 4 / Mathlib), and enforces strict closed-form & anti-shortcut constraints.

---

## Problem 1: Adjoint-Weighted Decision-Margin Equivalence Cone & Optimal Depth-Budget Allocation for Composed Residual Maps in Lean 4

Let $h_0 \in \mathbb{R}^d$ be an initial state, and consider an $L$-step discrete residual dynamical system:

$$h_{l+1} = h_l + f_l(h_l), \qquad l = 0, \dots, L-1,$$

followed by a fixed linear readout map $z(h_L) = E h_L \in \mathbb{R}^V$ with rows $e_1^\top, \dots, e_V^\top \in \mathbb{R}^d$ ($V \gg d$). Let a perturbed system $\hat{h}_{l+1} = \hat{h}_l + f_l(\hat{h}_l) + \delta_l(\hat{h}_l)$ produce final state $\hat{h}_L$ and readout $\hat{z} = E \hat{h}_L$.

Define:
- The discrete argmax decision $i^*(h_L) = \arg\max_{i \in \{1,\dots,V\}} (E h_L)_i$ and competing margins $\Delta_k(h_L) = \langle h_L, e_{i^*} - e_k \rangle > 0$ ($k \ne i^*$).
- The Gibbs distribution $p_\beta(z)_i = \frac{\exp(\beta z_i)}{\sum_{j=1}^V \exp(\beta z_j)}$ at inverse temperature $\beta > 0$ and Kullback–Leibler divergence $D_{\mathrm{KL}}(p_\beta(z) \,\|\, p_\beta(\hat{z}))$.

### Four Failure Modes to Solve Algebraically
1. **Worst-Case Grönwall Explosion:** Bounding $\|\hat{h}_L - h_L\|_2$ via uniform spectral-norm products $\prod_{l=0}^{L-1}(1 + L_l)$ ignores the actual tangent-space pullback $J_{L \leftarrow l+1} = \prod_{s=l+1}^{L-1} (I + Df_s(h_s))$ and inflates error bounds by orders of magnitude.
2. **Isotropic Frobenius Blindness:** Measuring step error uniformly via $\|\delta_l\|_2^2$ wastes error tolerance along directions orthogonal to the adjoint margin subspace $\operatorname{span}\{J_{L \leftarrow l+1}^\top (e_{i^*} - e_k)\}$.
3. **Close-Margin Flip Sensitivity:** A small isotropic error $\|\hat{h}_L - h_L\|_2$ still flips $\arg\max$ whenever $|\langle \hat{h}_L - h_L, e_{i^*} - e_k \rangle| \ge \Delta_k(h_L)$ on a razor-thin competing coordinate $k$.
4. **Uniform Step-Budget Suboptimality:** Allocating equal per-step error tolerances $\varepsilon_l = \varepsilon/L$ is strictly suboptimal when the adjoint sensitivity traces $\tau_l = \operatorname{tr}(G_l)$ vary dramatically with $l$.

### Your Task

#### Part A: Exact Margin Equivalence Cone & Adjoint Pullback Metric
1. Prove the **Exact Margin Equivalence Criterion**: $\arg\max_i (E \hat{h}_L)_i = i^*$ holds iff for every $k \ne i^*$,
   $$\langle \hat{h}_L - h_L,\; e_{i^*} - e_k \rangle < \Delta_k(h_L),$$
   and derive the exact Euclidean-radius largest inscribed ellipsoid / ball inside this polyhedral cone.
2. For first-order perturbations $\hat{h}_L - h_L = \sum_{l=0}^{L-1} J_{L \leftarrow l+1} \delta_l$, define the Gibbs curvature (Fisher) metric $F_\beta(z) = \beta^2 E^\top (\operatorname{diag}(p_\beta) - p_\beta p_\beta^\top) E \succeq 0$ and per-step pullback metric $G_l = J_{L \leftarrow l+1}^\top F_\beta(z) J_{L \leftarrow l+1}$.
   - Prove the exact second-order divergence identity $D_{\mathrm{KL}}(p_\beta(z) \,\|\, p_\beta(z + E u)) = \frac{1}{2} u^\top F_\beta(z) u + O(\|u\|_2^3)$ and establish a **global** (non-asymptotic) upper bound on $D_{\mathrm{KL}}(p_\beta(z) \,\|\, p_\beta(z + E u))$ using the uniform log-sum-exp Hessian bound $\|H_{\mathrm{lse}}\|_{\mathrm{op}} \le 1$.
3. Given per-step compression cost functions $c_l(\varepsilon_l) = \kappa_l \varepsilon_l^{-\gamma}$ ($\kappa_l > 0, \gamma > 0$) and total weighted divergence constraint $\sum_{l=0}^{L-1} \tau_l \varepsilon_l \le \varepsilon_{\mathrm{tot}}$ ($\tau_l > 0$), derive in **strict closed form** (via Hölder / KKT) the unique globally optimal budget allocation $\varepsilon_l^*$ minimizing $\sum_{l=0}^{L-1} c_l(\varepsilon_l)$, and prove it strictly beats uniform allocation $\varepsilon_l = \varepsilon_{\mathrm{tot}} / (\sum_s \tau_s)$ whenever $\tau_l / \kappa_l$ is non-constant.

#### Part B: Lean 4 Formalization (Mathlib) & Concrete Non-Degenerate Witnesses
Formalize Part A in Lean 4 using Mathlib, including **three explicit concrete witnesses**:
1. **Null-Space Equivalence Witness:** Concrete $E \in \mathbb{R}^{3 \times 2}$, $h_L, \hat{h}_L \in \mathbb{R}^2$ with $\|\hat{h}_L - h_L\|_2 \ge 10$ (arbitrarily large isotropic error!) yet **exact identical** $\arg\max$ and $D_{\mathrm{KL}} = 0$ because $\hat{h}_L - h_L \in \ker(E)$ (or orthogonal to all $e_i - e_j$).
2. **Close-Margin Flip vs. Directional Alignment Witness:** Concrete vectors $u_{\mathrm{iso}}, u_{\mathrm{align}}$ with $\|u_{\mathrm{iso}}\|_2 < \|u_{\mathrm{align}}\|_2$ where the smaller isotropic perturbation $u_{\mathrm{iso}}$ **flips** $\arg\max$ while the larger margin-aligned perturbation $u_{\mathrm{align}}$ **preserves** $\arg\max$ strictly.
3. **Non-Uniform Depth Allocation Witness:** Concrete $L = 3$ sensitivity profile (e.g., $\tau = (16, 4, 1)$) proving closed-form optimal $\varepsilon^*$ achieves strictly smaller total cost than uniform allocation at identical total divergence $\varepsilon_{\mathrm{tot}}$.

### Hard Anti-Shortcut Constraints
- **Strictly closed-form:** No iterative optimization loops; KKT / Hölder solution must be proved globally optimal algebraically.
- **No vacuous bounds:** Global KL bound must use real Mathlib `Real.exp`, `Real.log`, and `Finset.sum` (no opaque stubs).
- **Zero proof exploits:** Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms. End with `#print axioms <main_theorem_name>` showing only `[propext, Classical.choice, Quot.sound]`.

---

## Problem 2: Gauge-Aligned Cross-Fiber Bilinear Tensor Factorization Under Bit-Complexity Constraints in Lean 4

Consider a finite family of $E$ smooth bilinear-gated maps $F_e : \mathbb{R}^d \to \mathbb{R}^d$ ($e = 1, \dots, E$) acting on a common space $\mathbb{R}^d$:

$$F_e(x) = D_e \big( \sigma(G_e x) \odot (U_e x) \big), \qquad G_e, U_e \in \mathbb{R}^{m \times d},\;\; D_e \in \mathbb{R}^{d \times m},$$

where $\odot$ denotes entrywise Hadamard product and $\sigma : \mathbb{R} \to \mathbb{R}$ is a fixed scalar map (such as $\sigma(t) = t / (1 + e^{-t})$ or $\sigma(t) = \max(0, t)$).

Observe that for every permutation matrix $\Pi_e \in S_m$ and every strictly positive diagonal matrix $\Lambda_e = \operatorname{diag}(\lambda_{e,1}, \dots, \lambda_{e,m})$ ($\lambda_{e,j} > 0$), the gauge transformation:

$$(G_e, U_e, D_e) \;\longmapsto\; \big(\Pi_e G_e,\;\; \Pi_e \Lambda_e U_e,\;\; D_e \Lambda_e^{-1} \Pi_e^\top\big)$$

leaves the function $F_e(x)$ **identically invariant** for all $x \in \mathbb{R}^d$.

### Four Failure Modes to Solve Algebraically
1. **Gauge-Induced Rank Explosion:** Stacking unaligned triples $\{(G_e, U_e, D_e)\}_{e=1}^E$ into a 3-way tensor along index $e$ produces apparent rank up to $\min(E, md)$ even when every $F_e$ is functionally identical (or a tiny perturbation of a single map $F_0$).
2. **Unbalanced Diagonal Scaling Distortion:** Arbitrary positive scalings $\lambda_{e,j}$ leave $F_e$ unchanged while blowing up $\|U_e\|_F^2 + \|D_e\|_F^2$ arbitrarily, destroying low-rank truncation and uniform quantization error bounds.
3. **Uncoupled Factor Alignment Failure:** Permuting or scaling $G_e$, $U_e$, and $D_e$ independently violates the invariant column-row coupling $(g_{e,j}, u_{e,j}, d_{e,j})$ and corrupts $F_e$.
4. **Storage-Complexity Illusion:** Decomposing $W_e = \sum_{s=1}^r c_{e,s} B_s + R_e$ with a shared basis $\{B_s\}$ and residual $R_e$ only achieves genuine compression when total description length (basis + coefficients + residuals) is strictly smaller than independent $b$-bit quantization of each $W_e$ at equal worst-case or ensemble functional error $\varepsilon$.

### Your Task

#### Part A: Exact Functional Gauge Invariance & Unique Balanced Diagonal Canonical Form
1. **Gauge Invariance Theorem:** Prove that for all $\Pi \in S_m$ and $\Lambda = \operatorname{diag}(\lambda_1, \dots, \lambda_m)$ with $\lambda_j > 0$, the transformed triple $(\Pi G, \Pi \Lambda U, D \Lambda^{-1} \Pi^\top)$ defines the **exact same function** $F(x)$ for every $x \in \mathbb{R}^d$ and every scalar function $\sigma : \mathbb{R} \to \mathbb{R}$.
2. **Unique Balanced Diagonal Gauge (Closed-Form AM–GM Optimality):** Assuming every active coordinate $j$ has $\|u_j\|_2 > 0$ and $\|d_j\|_2 > 0$, prove in closed form that the unique scaling minimizing $\| \Lambda U \|_F^2 + \| D \Lambda^{-1} \|_F^2$ is:
   $$\lambda_j^* = \sqrt{\frac{\|d_j\|_2}{\|u_j\|_2}},$$
   giving balanced columns/rows $\|\lambda_j^* u_j\|_2 = \|(\lambda_j^*)^{-1} d_j\|_2 = \sqrt{\|u_j\|_2 \|d_j\|_2}$ and strictly lowering the Frobenius objective whenever $\|u_j\|_2 \ne \|d_j\|_2$.
3. **Gauge-Invariant Signature & Exact Permutation Recovery:** Define the joint coupled feature vector $v_{e,j} = (g_{e,j},\; \lambda_{e,j}^* u_{e,j},\; (\lambda_{e,j}^*)^{-1} d_{e,j}) \in \mathbb{R}^{3d}$ (invariant under diagonal gauge!). For two maps $F_1, F_2$ with balanced representations $V_1, V_2 \in \mathbb{R}^{m \times 3d}$, prove that minimizing the aligned distance $\min_{\Pi \in S_m} \|V_1 - \Pi V_2\|_F^2$ is equivalent to the exact linear assignment problem $\max_{\Pi \in S_m} \operatorname{tr}(\Pi^\top V_1 V_2^\top)$, and prove a tight functional perturbation bound $\|F_1(x) - F_2(x)\|_2 \le C(x) \|V_1 - \Pi V_2\|_F$ for any $\Pi \in S_m$.

#### Part B: Cross-Fiber Spectral Rank Reduction & Bit-Complexity Dominance Condition
1. Given balanced, permutation-aligned tensors $\tilde{V} \in \mathbb{R}^{E \times 3md}$ (flattened per fiber $e$) with singular values $\sigma_1 \ge \dots \ge \sigma_q \ge 0$, prove that truncating to a rank-$r$ shared basis $\tilde{V}_r = \sum_{s=1}^r c_s \otimes b_s$ achieves total aligned Frobenius error $\sum_{s > r} \sigma_s^2$.
2. Compare two representations at equal error tolerance $\varepsilon^2$:
   - **Independent $b$-bit per-block quantization** of all $E$ fibers: cost $B_{\mathrm{ind}} = E \cdot (3md) \cdot b_{\mathrm{ind}}$.
   - **Gauge-aligned rank-$r$ shared basis + $b_{\mathrm{res}}$-bit residual**: cost $B_{\mathrm{alg}} = r(3md) b_{\mathrm{bas}} + E r b_{\mathrm{coef}} + E (3md) b_{\mathrm{res}}$.
   Derive the **exact algebraic spectral-decay condition** on $\sum_{s > r} \sigma_s^2$ guaranteeing $B_{\mathrm{alg}} < B_{\mathrm{ind}}$ strictly at equal error $\varepsilon^2$.

#### Part C: Lean 4 Formalization (Mathlib) & Concrete Non-Degenerate Witnesses
Formalize Parts A and B in Lean 4 using Mathlib, including **three explicit concrete witnesses**:
1. **Gauge-Collapse Witness (Full Rank $\to$ Rank 1):** Concrete family of $E = 3$ bilinear maps ($d = 2, m = 3$) whose unaligned stacked matrix has `Matrix.rank = 3` (full rank), yet after exact permutation + balanced diagonal gauge alignment $(\Pi_e^*, \Lambda_e^*)$, the aligned stacked matrix has `Matrix.rank = 1` with **exact `0` functional error** on all $x \in \mathbb{R}^2$!
2. **Diagonal Imbalance Witness:** Concrete $(u, d)$ with $\|u\|_2 \ne \|d\|_2$ proving $\lambda^*$ achieves strictly smaller Frobenius energy than $\lambda = 1$ while preserving $F(x)$ identically.
3. **Bit-Complexity Dominance Witness:** Concrete finite spectrum $(\sigma_1, \dots, \sigma_E)$ proving $B_{\mathrm{alg}} < B_{\mathrm{ind}}$ strictly at equal error bound.

### Hard Anti-Shortcut Constraints
- **Exact functional invariance:** Gauge invariance must be proved universally (`∀ x : Fin d → ℝ`), not on a finite sample.
- **No iterative heuristics in proofs:** Optimal $\lambda_j^*$ and assignment reduction must be strictly algebraic.
- **Concrete Mathlib definitions only:** Use `Matrix`, `Equiv.Perm`, `Matrix.rank`, `Real.sqrt`, Frobenius norm.
- **Zero proof exploits:** Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms. End with `#print axioms <main_theorem_name>` showing only `[propext, Classical.choice, Quot.sound]`.

---

## Problem 3: Closed-Form Bilinear Rank-$r$ Active-Support Sketching & Gram-Tight Tail Bounds for Hadamard-Gated Sums in Lean 4

Let $F : \mathbb{R}^n \to \mathbb{R}^d$ be a finite Hadamard-gated sum of $m$ rank-1 terms:

$$F(x) = \sum_{j=1}^m \sigma(\langle g_j, x\rangle)\, \langle u_j, x\rangle\, d_j, \qquad g_j, u_j \in \mathbb{R}^n,\;\; d_j \in \mathbb{R}^d,$$

where $|\sigma(t)| \le L_\sigma |t|$ for all $t \in \mathbb{R}$ (with $L_\sigma > 0$, e.g., $L_\sigma = 11/10$ for $t/(1+e^{-t})$ or $L_\sigma = 1$ for $\max(0, t)$). For any subset $S \subseteq \{1, \dots, m\}$, define the sparse evaluation $F_S(x) = \sum_{j \in S} a_j(x) d_j$, where $a_j(x) := \sigma(\langle g_j, x\rangle)\langle u_j, x\rangle$.

### Four Failure Modes to Solve Algebraically
1. **Triangle-Inequality Vacuity:** Bounding $\|F(x) - F_S(x)\|_2 \le \sum_{j \notin S} |a_j(x)| \|d_j\|_2$ ignores directional cancellation among $\{d_j\}_{j \notin S}$ and can overestimate the true residual norm by a factor up to $\sqrt{m - |S|}$ (or worse when vectors cancel).
2. **Single-Factor Projection Blindness:** Selecting $S(x)$ via a low-rank approximation of $G = [g_1, \dots, g_m]^\top$ alone ignores both $\langle u_j, x\rangle$ and $\|d_j\|_2$, causing catastrophic misranking when $|\langle g_j, x\rangle|$ is moderate while $|\langle u_j, x\rangle|\|d_j\|_2$ is large.
3. **Bilinear Form Asymmetry:** The quadratic magnitude envelope $q_j(x) := \langle g_j, x\rangle \langle u_j, x\rangle \|d_j\|_2$ is governed by the symmetrized rank-$\le 2$ bilinear matrix $A_j = \frac{\|d_j\|_2}{2}(g_j u_j^\top + u_j g_j^\top)$, NOT by $g_j$ or $u_j$ separately.
4. **Sketch-Cost Inversion:** A support selector $S(x)$ only reduces total coordinate reads if its sketch dimension $r$ satisfies $r(n + m) + |S|(2n + d) < m(2n + d)$.

### Your Task

#### Part A: Tight Gram / Spectral-Norm Tail Bound Strictly Beating Triangle Inequality
Let $D_{\bar S} \in \mathbb{R}^{d \times |\bar S|}$ be the matrix with columns $\{d_j : j \notin S\}$ and $a_{\bar S}(x) \in \mathbb{R}^{|\bar S|}$ be the vector of dropped scalar coefficients.
1. Prove the **Exact Gram Tail Identity & Spectral-Norm Bound**:
   $$\|F(x) - F_S(x)\|_2^2 = a_{\bar S}(x)^\top (D_{\bar S}^\top D_{\bar S}) a_{\bar S}(x) \;\le\; \|D_{\bar S}\|_{\mathrm{op}}^2 \sum_{j \notin S} a_j(x)^2 \;\le\; L_\sigma^2 \|D_{\bar S}\|_{\mathrm{op}}^2 \sum_{j \notin S} \langle g_j, x\rangle^2 \langle u_j, x\rangle^2.$$
2. Prove that whenever all columns have equal norm $\|d_j\|_2 = c > 0$, the spectral-norm $\ell_2$ bound is **strictly tighter** than the triangle-inequality $\ell_1$ bound $\left(\sum_{j \notin S} |a_j| \|d_j\|_2\right)^2$ whenever $\|D_{\bar S}\|_{\mathrm{op}} < c \sqrt{|\bar S|}$ (e.g., for orthogonal or tight-frame columns in $\mathbb{R}^d$, achieving a $\sqrt{|\bar S|/d}$ to $\sqrt{|\bar S|}$ strict tightening!), and give exact equality conditions.

#### Part B: Closed-Form Joint Bilinear Subspace Sketch for Active-Support Selection
1. Define the joint weighted bilinear tensor $Q_j = \frac{\|d_j\|_2}{2}(g_j u_j^\top + u_j g_j^\top) \in \mathrm{Sym}_n(\mathbb{R})$ ($j = 1, \dots, m$). Given an orthogonal projection $P = U_r U_r^\top$ ($U_r \in \mathbb{R}^{n \times r}$, $U_r^\top U_r = I_r$), define the compressed bilinear sketch:
   $$\hat{q}_j(x) := (U_r^\top x)^\top \big(U_r^\top Q_j U_r\big) (U_r^\top x),$$
   which costs only $O(rn + m r^2)$ (or $O(rn + m r)$ when factored) instead of $O(mn)$.
2. **Closed-Form Optimal Subspace Theorem:** For an isotropic (or whitened) input distribution with $\mathbb{E}[x] = 0$, $\mathbb{E}[x x^\top] = I_n$, prove that the ensemble squared sketch error $\sum_{j=1}^m \mathbb{E}\big[(x^\top Q_j x - \hat{q}_j(x))^2\big]$ is tightly controlled (within exact universal constants $[1, 2]$) by the Frobenius residual $\sum_{j=1}^m \|Q_j - P Q_j P\|_F^2$, which is sandwiched by the trace objective $\operatorname{tr}((I_n - P) M)$ where
   $$M = \sum_{j=1}^m Q_j^2 \succeq 0.$$
   Hence the top-$r$ eigenvectors of $M = \sum_{j=1}^m Q_j^2$ yield a **strictly closed-form** optimal bilinear sketch subspace $U_r^*$.
3. **Exact Read-Reduction Condition:** Derive the exact inequality on $(r, k, n, d, m)$ under which evaluating $\hat{q}_j(x)$ and keeping the top-$k$ indices $S(x)$ reads strictly fewer scalar coordinates than dense evaluation of $F(x)$.

#### Part C: Lean 4 Formalization (Mathlib) & Concrete Non-Degenerate Witnesses
Formalize Parts A and B in Lean 4 using Mathlib, including **three explicit concrete witnesses**:
1. **Gram vs. Triangle-Inequality Witness:** Concrete orthonormal (or tight-frame) $\{d_j\}$ ($d = 2, m = 4$) and active coefficients proving the spectral-norm $\ell_2$ tail bound is strictly smaller than the $\ell_1$ triangle bound by an exact explicit factor ($> 1$).
2. **Joint Bilinear Sketch Beats $G$-Only SVD Witness:** Concrete ensemble $(g_j, u_j, d_j)$ in $\mathbb{R}^2$ ($r = 1$) where the top-1 singular vector of $G$ alone yields **zero** overlap with the dominant term's $u_j$ (misranking the true top-1 term!), whereas the top-1 eigenvector of $M = \sum_j Q_j^2$ recovers the exact top-1 term with strictly smaller sketch error.
3. **Net Coordinate-Read Reduction Witness:** Concrete integer tuple $(n, d, m, r, k)$ proving strict read savings simultaneously with error bound $\le \varepsilon$.

### Hard Anti-Shortcut Constraints
- **Strictly closed-form:** $U_r^*$ must be computed from a single symmetric eigendecomposition of $M = \sum_j Q_j^2$ (no iterative optimization).
- **No query oracle:** $S(x)$ must depend ONLY on $\hat{q}_j(x)$ computed from the fixed sketch $U_r^*$, never on true $a_j(x)$ or $F(x)$.
- **Zero proof exploits:** Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms. End with `#print axioms <main_theorem_name>` showing only `[propext, Classical.choice, Quot.sound]`.

---

## Problem 4: Exact Neyman–Pearson Optimal Selective-Escalation Gate & Finite-Sample Calibration Certificate for Asymmetric-Cost Hybrid Maps in Lean 4

Let $\Omega$ be a finite probability space with probability measure $\mathbb{P}$ (or weights $w_\omega > 0$, $\sum_\omega w_\omega = 1$). Consider two fixed maps:
- A high-cost exact target decision function $y_1 : \Omega \to \Sigma$ (evaluation cost $C_1 > 0$),
- A low-cost approximate decision function $y_0 : \Omega \to \Sigma$ (evaluation cost $C_0 > 0$, $C_0 \ll C_1$) together with a query-time observable score $s : \Omega \to \mathbb{R}$ computed at zero extra cost alongside $y_0$.

A **measurable selective gate** $c : \mathbb{R} \to \{0, 1\}$ (depending ONLY on the observable $s(\omega)$, never on $y_1(\omega)$!) defines the hybrid decision:

$$\hat{y}_c(\omega) = \begin{cases} y_0(\omega) & \text{if } c(s(\omega)) = 0, \\ y_1(\omega) & \text{if } c(s(\omega)) = 1, \end{cases}$$

with:
- **Escalation rate:** $\pi(c) := \mathbb{P}(c(s(\omega)) = 1) \in [0, 1]$,
- **Expected evaluation cost:** $\mathcal{C}(c) := C_0 + C_1 \cdot \pi(c)$,
- **Decision error risk:** $\mathcal{R}(c) := \mathbb{P}(\hat{y}_c(\omega) \ne y_1(\omega)) = \mathbb{P}(y_0(\omega) \ne y_1(\omega) \;\land\; c(s(\omega)) = 0)$.

### Four Failure Modes to Solve Algebraically
1. **Oracle Circularity:** Allowing $c$ to inspect $y_1(\omega)$ violates causal feasibility; $c$ must factor strictly through $s(\omega)$.
2. **Random-Gating Dominance Barrier:** Independent coin-flip gating with probability $\pi$ yields $\mathcal{R}_{\mathrm{rand}}(\pi) = (1 - \pi) R_0$ (where $R_0 = \mathbb{P}(y_0 \ne y_1)$), forcing $\pi \ge 1 - \delta / R_0$ to hit risk $\delta$.
3. **Suboptimal Score Thresholding:** Without monotonicity in the conditional error rate $\eta(u) := \mathbb{P}(y_0 \ne y_1 \mid s = u)$, naive thresholding on $s$ can perform strictly worse than optimal posterior-risk sorting.
4. **Unquantified Speedup Ceiling:** Without an exact closed-form relation between target risk $\delta$, baseline error $R_0$, separation quality of $\eta(s)$, and cost ratio $C_1 / C_0$, one cannot prove whether a target speedup factor $\kappa = C_1 / \mathcal{C}(c)$ is achievable.

### Your Task

#### Part A: Exact Neyman–Pearson Optimality & Pareto Frontier
Let the observable $s$ take finite distinct values $\{u_1, \dots, u_M\}$ with marginal probabilities $q_k = \mathbb{P}(s = u_k) > 0$ and conditional error rates $\eta_k = \mathbb{P}(y_0 \ne y_1 \mid s = u_k) \in [0, 1]$, ordered without loss of generality so that $\eta_1 \ge \eta_2 \ge \dots \ge \eta_M$. Allow randomized gates $g_k \in [0, 1]$ (where $g_k = \mathbb{P}(\text{escalate} \mid s = u_k)$).
1. **Neyman–Pearson Optimal Gate Theorem:** For any target risk tolerance $\delta \in [0, R_0]$, prove rigorously that minimizing escalation rate $\pi(g) = \sum_{k=1}^M q_k g_k$ subject to $\mathcal{R}(g) = \sum_{k=1}^M q_k \eta_k (1 - g_k) \le \delta$ and $g_k \in [0, 1]$ is **uniquely** achieved (up to ties in $\eta_k$) by the exact threshold gate:
   $$g_k^* = \begin{cases} 1 & k < k^*, \\ \theta^* \in [0, 1] & k = k^*, \\ 0 & k > k^*, \end{cases}$$
   with closed-form index $k^*$ and $\theta^*$ determined by the cumulative unescalated risk tail $\sum_{k > k^*} q_k \eta_k \le \delta < \sum_{k \ge k^*} q_k \eta_k$.
2. **Strict Dominance Over Random Gating (Chebyshev / Rearrangement Inequality):** Prove that $\pi^*(\delta) \le 1 - \delta / R_0$ ALWAYS, with **strict inequality** ($\pi^*(\delta) < 1 - \delta / R_0$) whenever $\eta_k$ is not constant across $\{1, \dots, M\}$ and $0 < \delta < R_0$.
3. **Exact Maximum Speedup Formula:** Prove the exact speedup ratio $\kappa^*(\delta) = \frac{C_1}{C_0 + C_1 \pi^*(\delta)}$ and prove the exact necessary and sufficient condition on $\pi^*(\delta)$ for $\kappa^*(\delta) \ge \kappa_{\mathrm{target}}$.

#### Part B: Exact Finite-Sample Calibration Bound (Exchangeability / Hoeffding Risk Control)
Given a fixed threshold gate $c_\tau(s) = \mathbf{1}[s < \tau]$ calibrated on $m$ independent samples from the same distribution with empirical risk $\hat{R}_m(\tau)$, prove a clean non-asymptotic finite-sample generalization inequality bounding $\mathcal{R}(c_\tau)$ in terms of $\hat{R}_m(\tau)$ and $m$ (or exact finite-population without-replacement conformal upper bound $\frac{k + 1}{m + 1}$ under exchangeability!).

#### Part C: Lean 4 Formalization (Mathlib) & Concrete Non-Degenerate Witnesses
Formalize Parts A and B in Lean 4 using Mathlib, including **three explicit concrete witnesses**:
1. **Strict Pareto Dominance Witness:** Concrete finite space ($M = 3$, e.g., $q = (0.1, 0.2, 0.7)$, $\eta = (0.9, 0.2, 0.0)$ so $R_0 = 0.13$) at $\delta = 0.01$ proving optimal $\pi^*(\delta)$ is **strictly smaller** than random gating $1 - \delta/R_0$ AND achieves speedup $\kappa^* > 5\times$ when $C_1 / C_0 = 25$.
2. **Zero-Error Separation Witness:** Concrete case where $\eta_k \in \{0, 1\}$ (perfect error localization with $R_0 = 0.10$) proving exact $\mathcal{R}(g^*) = 0$ at $\pi^* = 0.10$ (versus random gating requiring $\pi = 1.00$ for zero error!).
3. **Non-Oracle Feasibility Proof:** Explicitly prove that the optimal gate $g^*(s(\omega))$ is a deterministic/measurable function of $s(\omega)$ alone (independent of $y_1(\omega)$ at query time).

### Hard Anti-Shortcut Constraints
- **Strict measurability in $s$:** Gate $g$ MUST be parameterized as `Fin M → ℝ` (indexed by observable score bucket $s$), NEVER by $\omega$ or $y_1(\omega)$.
- **Closed-form linear-program optimality:** Prove optimality directly via algebraic duality / rearrangement inequality (no external LP solver axioms).
- **Zero proof exploits:** Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms. End with `#print axioms <main_theorem_name>` showing only `[propext, Classical.choice, Quot.sound]`.

---

## Problem 5: Exact Distribution-Preserving Parallel Tree-Coupling Under Submodular Set-Union Verification Cost in Lean 4

Let $\Sigma$ be a finite nonempty alphabet, let $P$ and $Q$ be probability distributions on $\Sigma$ (representing a high-cost exact target kernel and a low-cost proposal kernel at a given state). Consider a **coupled parallel verification process** over a rooted proposal tree $\mathcal{T}$ of $N = |\mathcal{T}| \ge 1$ nodes:
- Each node $v \in \mathcal{T}$ has an associated finite active-resource subset $E(v) \subseteq \{1, \dots, M\}$ of cardinality $|E(v)| = k$.
- Evaluating $P$ in parallel across all $N$ nodes of $\mathcal{T}$ incurs total **set-union verification cost**:
  $$C_{\mathrm{ver}}(\mathcal{T}) = C_{\mathrm{base}} + c_0 \cdot \left|\bigcup_{v \in \mathcal{T}} E(v)\right|,$$
  while generating $\mathcal{T}$ with $Q$ incurs cost $N \cdot C_Q$.

### Four Failure Modes to Solve Algebraically
1. **Distribution Bias Under Greedy/Heuristic Acceptance:** Ad-hoc acceptance criteria change the output probability law away from exact $P$.
2. **KL-vs-TV Alignment Mismatch:** Minimizing $D_{\mathrm{KL}}(P \| Q)$ does NOT maximize single-step acceptance probability $\alpha(P, Q)$; two proposals $Q_1, Q_2$ can satisfy $D_{\mathrm{KL}}(P \| Q_1) > D_{\mathrm{KL}}(P \| Q_2)$ while $\alpha(P, Q_1) > \alpha(P, Q_2)$.
3. **Constant-Cost Fallacy Under Set-Union Growth:** Assuming $C_{\mathrm{ver}}(\mathcal{T})$ is independent of $|\mathcal{T}|$ fails when $\left|\bigcup_{v \in \mathcal{T}} E(v)\right|$ grows with $N$, causing oversized trees to **decrease** net throughput $\mathbb{E}[L(\mathcal{T})] / (N C_Q + C_{\mathrm{ver}}(\mathcal{T}))$.
4. **Chain Suboptimality:** A linear chain of length $N$ suffers geometric acceptance decay $\alpha^t$ along depth $t$, whereas a shallow branching tree of the same size $N$ strictly increases expected accepted path length $\mathbb{E}[L(\mathcal{T})]$ whenever $\alpha$ is moderate and $Q$ distributes mass across multiple top candidates.

### Your Task

#### Part A: Exact Distribution-Preserving Single-Step & Multi-Step Coupling Theorem
Define the acceptance probability $\alpha(P, Q) := \sum_{y \in \Sigma} \min(P(y), Q(y))$ and total variation distance $\operatorname{TV}(P, Q) := \frac{1}{2} \sum_{y \in \Sigma} |P(y) - Q(y)|$.
1. **Exact TV–Acceptance Identity:** Prove algebraically for ALL probability distributions $P, Q$ on finite $\Sigma$:
   $$\alpha(P, Q) = 1 - \operatorname{TV}(P, Q).$$
2. **Exact Lossless Redistribution Theorem:** Consider the coupled procedure: draw $y \sim Q$; accept $y$ with probability $\min\!\big(1, \frac{P(y)}{Q(y)}\big)$ (0 if $Q(y) = 0$); if rejected (which occurs with probability $1 - \alpha(P, Q) = \operatorname{TV}(P, Q)$), draw $y' \sim P_{\mathrm{res}}$ where $P_{\mathrm{res}}(y) = \frac{\max(0, P(y) - Q(y))}{\operatorname{TV}(P, Q)}$ (when $\operatorname{TV}(P, Q) > 0$). Prove that the resulting marginal probability of every outcome $y \in \Sigma$ is **identically equal to $P(y)$** (zero distortion!).
3. **Exact Expected Yield for Length-$N$ Chain:** Under i.i.d. step acceptance probability $\alpha \in (0, 1)$, prove the exact closed-form expected number of verified symbols produced per parallel verification call of a length-$N$ chain (including the guaranteed +1 corrected/bonus symbol):
   $$\mathbb{E}[L_{\mathrm{chain}}(N)] = \frac{1 - \alpha^{N+1}}{1 - \alpha}.$$

#### Part B: Submodular Set-Union Cost & Optimal Tree Size / Branching Dominance
1. **Submodularity & Diminishing Union Cost:** Prove that the set-union cardinality $U(\mathcal{T}) = \left|\bigcup_{v \in \mathcal{T}} E(v)\right|$ is monotone and submodular, and satisfies the exact bounds $k \le U(\mathcal{T}) \le \min(M, N k)$ with strict subadditivity $U(\mathcal{T}) < N k$ whenever any two nodes share an element.
2. **Throughput Unimodality & Finite Optimal $N^*$:** For expected yield $Y(N) = \frac{1 - \alpha^{N+1}}{1 - \alpha}$ and affine/concave cost $C(N) = C_0 + c_1 N$ ($C_0 > 0, c_1 > 0$), define throughput $\Phi(N) = Y(N) / C(N)$. Prove that $\Phi(N+1) > \Phi(N)$ iff:
   $$\alpha^{N+1} \big(C_0 + c_1 N\big) > c_1 \frac{1 - \alpha^{N+1}}{1 - \alpha},$$
   and prove that $\Phi(N)$ has a **finite global maximizer $N^* \ge 1$** (with $\lim_{N \to \infty} \Phi(N) = 0$ whenever $c_1 > 0$).
3. **Strict Branching-Tree Dominance Over Linear Chains:** Consider a fixed size $N = 2$ proposal budget (2 nodes evaluated in parallel):
   - **Chain of depth 2:** root proposes $y_1 \sim Q$, child proposes $y_2$ given $y_1$ (yield $1 + \alpha_1 + \alpha_1 \alpha_2$).
   - **Width-2 Star (depth 1, 2 distinct top candidates $y^{(1)}, y^{(2)}$ without replacement):** accepts if either $y^{(1)}$ or $y^{(2)}$ matches the target, yielding $1 + \alpha^{(1)} + \alpha^{(2)}$ (for deterministic/greedy or coupled top-2 acceptance).
   Derive the **exact algebraic inequality** on $(\alpha_1, \alpha_2, \alpha^{(1)}, \alpha^{(2)})$ under which the width-2 branching tree strictly beats the depth-2 chain at equal node count $N = 2$!

#### Part C: Lean 4 Formalization (Mathlib) & Concrete Non-Degenerate Witnesses
Formalize Parts A and B in Lean 4 using Mathlib, including **three explicit concrete witnesses**:
1. **Exact Lossless Distribution Preservation Witness:** Concrete $P, Q$ on $\Sigma = \mathrm{Fin}\, 3$ with $P \ne Q$ proving both $\alpha(P, Q) = 1 - \operatorname{TV}(P, Q)$ AND exact equality of the coupled output distribution to $P$ on every $y \in \mathrm{Fin}\, 3$.
2. **KL-vs-TV Inversion Witness:** Concrete target $P$ and two proposals $Q_1, Q_2$ on $\mathrm{Fin}\, 3$ proving rigorously that $D_{\mathrm{KL}}(P \| Q_1) > D_{\mathrm{KL}}(P \| Q_2)$ (strictly worse KL!) YET $\alpha(P, Q_1) > \alpha(P, Q_2)$ (strictly higher acceptance rate!).
3. **Branching Dominance & Submodular Union Witness:** Concrete probabilities and resource subsets $\{E(v)\}$ proving simultaneously: (i) $U(\mathcal{T}) < N k$ strictly, (ii) width-2 branching tree achieves strictly higher throughput than depth-2 chain, and (iii) exact finite optimum $N^*$ where $\Phi(N^*) > \Phi(N^* + 1)$.

### Hard Anti-Shortcut Constraints
- **Exact distribution equality:** Part A.2 must prove exact `=` (not approximate `≤ ε`) on every element of `Fin n`, for arbitrary valid probability simplices `P, Q`.
- **No asymptotic hand-waving:** Part B.2 throughput condition and unimodality must be proved with exact finite real arithmetic.
- **Concrete Mathlib definitions only:** Use `Finset.sum`, `Finset.biUnion`, `Real.log`, `min`, `max`, `abs`.
- **Zero proof exploits:** Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms. End with `#print axioms <main_theorem_name>` showing only `[propext, Classical.choice, Quot.sound]`.
