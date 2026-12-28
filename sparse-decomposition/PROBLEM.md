### Problem: Exact Decision-Preserving Decomposition of High-Complexity Composed Maps into a Low-Complexity Bi-Lipschitz Core and a Uniformly $`k`$-Sparse Compositional Partition in Lean 4

Let $`\mathcal{M} \subset \mathbb{R}^d`$ be a compact metric domain and let $`F_P : \mathcal{M} \to \mathbb{R}^d`$ be a target map depending on an arbitrarily large structural complexity parameter $`P \in \mathbb{N}`$ (e.g., a deep composition of $`L`$ residual maps $`h_{l+1} = h_l + f_l(h_l)`$), followed by a fixed linear functional readout $`z(x) = E F_P(x) \in \mathbb{R}^V`$ with row vectors $`e_1, \dots, e_V \in \mathbb{R}^d`$ and unique maximizing index:

```math
i^*(x) := \arg\max_{i \in \{1,\dots,V\}} \langle F_P(x), e_i \rangle, \qquad \Delta(x) := \min_{i \ne i^*(x)} \langle F_P(x),\; e_{i^*(x)} - e_i \rangle > 0.
```

We seek an exact decision-preserving hybrid decomposition of the form:

```math
H(x) = G(x) + \sum_{j \in \mathcal{I}} a_j(G(x))\, c_j \qquad \text{(single-stage)},
```

or, more generally, a $`B`$-stage compositional decomposition:

```math
h_0(x) = x, \qquad h_{b+1}(x) = g_b(h_b(x)) + \sum_{j \in \mathcal{I}_b} a_{b,j}(g_b(h_b(x)))\, c_{b,j} \quad (b = 0, \dots, B-1),
```

satisfying three strict mathematical conditions:

1. Low-Complexity Fixed Core: $`G`$ (or $`\{g_b\}_{b=0}^{B-1}`$) is a fixed operator independent of the index set cardinality $`|\mathcal{I}|`$.
2. Uniformly $`k`$-Sparse Evaluation Support (Strictly Independent of $`P`$ and $`|\mathcal{I}|`$): For every $`x \in \mathcal{M}`$, the selector $`a(G(x))`$ has support cardinality $`|\{j \in \mathcal{I} : a_j(G(x)) \ne 0\}| \le k`$ (or $`\le k_b`$ per stage, with total active support $`\sum_{b=0}^{B-1} k_b \le K`$), where $`k`$ (and $`K`$) is a fixed constant strictly independent of both $`P`$ and $`|\mathcal{I}|`$!
3. Exact Decision Preservation Everywhere on $`\mathcal{M}`$: For every $`x \in \mathcal{M}`$,

```math
\arg\max_{i \in \{1,\dots,V\}} \langle H(x), e_i \rangle = i^*(x).
```

### Four Mathematical Obstructions to Solve Rigorously

1. Unstructured Cardinality Obstruction: Over an arbitrary unstructured family $`\mathcal{W}`$ of maps on a finite domain $`\mathcal{X}`$, counting / pigeonhole bounds forbid exact simultaneous reconstruction of all $`F \in \mathcal{W}`$ using a fixed low-cardinality core and uniformly $`k`$-sparse evaluation unless $`|\mathcal{I}|`$ or $`k`$ grows with $`\log |\mathcal{W}|`$. We must prove the exact sharp counting inequality characterizing this barrier.
2. Non-Oracle Addressing Collapse: Because $`F_P(x)`$ is unavailable when choosing the active indices $`j \in \mathcal{I}`$, the selector $`a`$ MUST depend ONLY on $`G(x)`$ (never on $`F_P(x)`$ or $`i^*(x)`$). If $`G`$ maps two distant points $`x, y \in \mathcal{M}`$ with distinct residuals $`r(x) \ne r(y)`$ to the same value $`G(x) = G(y)`$, no function of $`G(x)`$ can separate them. Exact non-oracle addressing therefore requires a bi-Lipschitz separation condition on $`G`$.
3. Curse of Ambient Covering Dimension: Covering the ambient unit ball in $`\mathbb{R}^d`$ to radius $`\varepsilon`$ requires $`|\mathcal{I}| = \Theta((C/\varepsilon)^d)`$ centers. Reducing $`|\mathcal{I}|`$ from exponential in $`d`$ to tractable cardinality requires both (i) intrinsic metric entropy $`\mathcal{N}(\mathcal{M}, \varepsilon)`$ and (ii) compositional stage factoring across $`B`$ stages.
4. Stage-to-Stage Perturbation Amplification: In a $`B`$-stage compositional decomposition, a local residual error $`\eta_b`$ at stage $`b`$ propagates through subsequent maps $`g_{b+1}, \dots, g_{B-1}`$ and can flip the final argmax unless the per-stage covering radii $`\{\varepsilon_b\}_{b=0}^{B-1}`$ satisfy an exact coupled Lipschitz / adjoint margin inequality.

### Your Task

#### Part A: Sharp Cardinality Obstruction & Exact Non-Oracle Bi-Lipschitz Separation Theorem

1. Unstructured Cardinality Lower Bound: Let $`\mathcal{X}, \mathcal{Y}`$ be finite nonempty types, let $`\mathcal{G}`$ be a finite family of core maps, and suppose each map $`F \in \mathcal{W} \subseteq (\mathcal{X} \to \mathcal{Y})`$ is represented by choosing one core $`G \in \mathcal{G}`$ and, for each $`x \in \mathcal{X}`$, evaluating at most $`k`$ entries from a finite value alphabet $`\mathcal{C}`$ indexed by $`G(x)`$ (or by an index set of size $`M`$). Prove rigorously via `Fintype.card` that exact injectivity of the encoding on $`\mathcal{W}`$ requires:

```math
|\mathcal{W}| \;\le\; |\mathcal{G}| \cdot |\mathcal{C}|^{k |\mathcal{X}|}
```

(and state the exact sharpened bound when the indexed family has cardinality $`M`$ and is shared across all $`x \in \mathcal{X}`$: $`|\mathcal{W}| \le |\mathcal{G}| \cdot |\mathcal{C}|^M \cdot \binom{M}{\le k}^{|\mathcal{X}|}`$).

2. Exact $`1`$-Sparse Decision Preservation via Bi-Lipschitz Core Addressing: Let $`\mathcal{M} \subset \mathbb{R}^d`$ be covered by finite centers $`\{p_1, \dots, p_M\} \subset \mathcal{M}`$ such that for every $`x \in \mathcal{M}`$, $`\min_{j} \|G(x) - G(p_j)\|_2 \le \varepsilon_G`$. Assume:
   * Core Bi-Lipschitz Lower Bound: $`\|G(x) - G(y)\|_2 \ge \gamma \|x - y\|_2`$ for all $`x, y \in \mathcal{M}`$ ($`\gamma \gt 0`$),
   * Residual Lipschitz Regularity: The residual $`r(x) := F_P(x) - G(x)`$ satisfies $`\|r(x) - r(y)\|_2 \le L_r \|x - y\|_2`$ for all $`x, y \in \mathcal{M}`$,
   * Uniform Margin: $`\Delta(x) \ge \Delta_0 \gt 0`$ for all $`x \in \mathcal{M}`$, and let $`D_E := \max_{i \ne j} \|e_i - e_j\|_2`$.

Define the strictly non-oracle $`1`$-sparse ($`k = 1`$, independent of $`P`$ and $`M`$!) approximator:

```math
j^*(u) \in \arg\min_{j \in \{1,\dots,M\}} \|u - G(p_j)\|_2, \qquad H(x) := G(x) + r(p_{j^*(G(x))}).
```

Prove rigorously that for every $`x \in \mathcal{M}`$,

```math
\langle H(x), e_{i^*(x)} - e_i \rangle > 0 \quad \forall i \ne i^*(x) \qquad \text{(exact } \arg\max \text{ preservation!)}
```

whenever the covering radius in $`G`$-space satisfies:

```math
\varepsilon_G \;<\; \frac{\gamma\, \Delta_0}{L_r\, D_E}
```

(and derive the sharpened per-coordinate version $`\varepsilon_G \lt \frac{\gamma}{L_r} \inf_{x \in \mathcal{M}} \min_{i \ne i^*(x)} \frac{\Delta_i(x)}{\|e_{i^*(x)} - e_i\|_2}`$). Note carefully that the right-hand side is strictly independent of $`P`$ whenever $`L_r / \gamma`$ stays bounded!

#### Part B: Compositional Factoring (Exponential Cardinality Collapse) & $`s`$-Sparse Readout Corrections

1. Exponential Cardinality Collapse Across $`B`$ Stages: Suppose $`\mathcal{M} \subseteq \mathcal{M}_1 \times \dots \times \mathcal{M}_B`$ is a product of $`B`$ compact metric spaces (with product $`\ell_\infty`$ or $`\ell_2`$ metric) each having $`\varepsilon`$-covering number $`N_b(\varepsilon) \le (C / \varepsilon)^{d_0 / B}`$ (so the flat product covering number is $`\prod_{b=1}^B N_b(\varepsilon) = (C / \varepsilon)^{d_0}`$). Consider a separable/factored residual $`r(x_1, \dots, x_B) = \sum_{b=1}^B r_b(x_b)`$ where each $`r_b`$ is $`L_b`$-Lipschitz and each coordinate core $`g_b`$ is $`\gamma_b`$-bi-Lipschitz.
   * Prove that storing $`B`$ separate factor tables $`\{r_b(p_{b, j})\}_{j=1}^{N_b}`$ achieves exact $`\arg\max`$ preservation for all $`x \in \mathcal{M}`$ using:
      * Total table cardinality: $`M_{\mathrm{comp}} = \sum_{b=1}^B N_b(\varepsilon_b)`$ (exponentially smaller than $`\prod_{b=1}^B N_b(\varepsilon)`$ whenever $`B \ge 2`$ and $`N_b \ge 2`$!),
      * Active support per evaluation: exactly $`k = B`$ terms (strictly independent of $`P`$ and $`M_{\mathrm{comp}}`$!), provided $`\sum_{b=1}^B \frac{L_b}{\gamma_b} \varepsilon_b \lt \frac{\Delta_0}{D_E}`$.
2. Exact Multi-Stage Non-Separable Composition Bound (Discrete Grönwall Propagation): For a general (non-separable) $`B`$-stage residual composition $`h_{b+1} = g_b(h_b) + r_b(h_b)`$ approximated by $`\hat{h}_{b+1} = g_b(\hat{h}_b) + r_b(p_{b, j_b(\hat{h}_b)})`$ where each $`g_b + r_b`$ is $`K_b`$-Lipschitz (or $`g_b`$ is $`K_b`$-Lipschitz and $`r_b`$ has per-stage table error $`\le \eta_b`$):
   * Prove the exact closed-form induction bound on $`\|\hat{h}_B - h_B\|_2`$ in terms of $`\{\eta_b, K_b\}_{b=0}^{B-1}`$, and give the exact coupled inequality on $`\{\eta_b\}`$ guaranteeing $`\arg\max_i (E \hat{h}_B)_i = \arg\max_i (E h_B)_i`$ everywhere on $`\mathcal{M}`$.
3. $`s`$-Sparse Readout-Space Patching: Suppose $`G(x)`$ already places $`i^*(x)`$ among the top $`(s + 1)`$ coordinates of $`E G(x)`$. Prove that adding an $`s`$-sparse vector $`u_{j^*(G(x))} \in \mathbb{R}^V`$ ($`\|u_j\|_0 \le s`$, modifying only at most $`s`$ coordinates of $`E G(x)`$ instead of all $`d`$ coordinates of $`G(x)`$!) suffices to restore exact $`\arg\max`$ preservation across every covered cell.

#### Part C: Lean 4 Formalization (Mathlib) & Three Concrete Non-Degenerate Witnesses

Formalize Parts A and B in Lean 4 using Mathlib, including three explicit concrete witnesses:

1. Unstructured Cardinality Obstruction Witness: Concrete finite types $`\mathcal{X}, \mathcal{Y}, \mathcal{G}, \mathcal{C}`$ proving via `Fintype.card` that whenever $`|\mathcal{G}| \cdot |\mathcal{C}|^{k |\mathcal{X}|} \lt |\mathcal{Y}|^{|\mathcal{X}|}`$, there exists a function $`F : \mathcal{X} \to \mathcal{Y}`$ that CANNOT be represented exactly by any $`(G, a, c)`$ in the class.
2. Exact $`P`$-Independent $`1`$-Sparse Bi-Lipschitz Separation Witness: An explicit family of target maps $`F_P : [0, 1] \to \mathbb{R}^2`$ parameterized by arbitrary `P : ℕ` (with $`F_P`$ genuinely varying with `P`!), a fixed bi-Lipschitz core $`G`$ independent of `P`, a readout $`E \in \mathbb{R}^{2 \times 2}`$, and a finite partition $`\{p_j\}_{j=1}^M`$ proving for ALL `P : ℕ` and ALL `x ∈ Set.Icc (0 : ℝ) 1`:

```math
\arg\max_i \big(E (G(x) + r_P(p_{j^*(G(x))}))\big)_i = \arg\max_i \big(E F_P(x)\big)_i
```

with active support cardinality strictly equal to `1` (independent of `P` and `M`) and selector $`j^*(G(x))`$ depending strictly on $`G(x)`$ alone (zero oracle!).

3. Compositional Exponential Cardinality Collapse Witness: Explicit $`B = 2`$ (and general $`B \ge 2`$, $`m \ge 3`$) factored map on $`[0, 1]^B`$ proving strictly $`B \cdot m \lt m^B`$ (exponentially fewer total table entries than the product grid!) while achieving exact $`\arg\max`$ preservation across all of $`[0, 1]^B`$ with active support cardinality $`B`$.

### Hard Anti-Shortcut Constraints

* Strictly non-oracle addressing: The selector $`j^*`$ MUST be a function of $`G(x)`$ (or $`\hat{h}_b`$) alone — NEVER of $`F_P(x)`$, $`r(x)`$, or $`i^*(x)`$.
* Explicit universal quantification over `x` and `P`: Witness 2 must prove exact $`\arg\max`$ equality universally (`∀ P : ℕ, ∀ x ∈ Set.Icc 0 1, ...`), NOT on finitely many test points.
* Concrete Mathlib definitions only: Use `Fintype.card`, `Real`, `Set.Icc`, `Finset`, `Matrix`, Euclidean norm — no opaque stubs.
* Zero proof exploits: Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms. End with `#print axioms <main_theorem_name>` showing only `[propext, Classical.choice, Quot.sound]`.
