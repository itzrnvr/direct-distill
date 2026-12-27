# What the estimator can prove

The problem contains three different targets. Keeping them separate prevents an incorrect statistical conclusion from a correct matrix calculation.

1. The best $q$ products can approximate the **observed average** exactly as well as any other $q$ products.
2. A safety shift can guarantee **invertibility and a chosen condition limit**. The shift changes the approximation.
3. The **population average** is unknown. No formula based on the sample alone can guarantee a strict improvement over the separable baseline in every dependent population.

[The worked example](README.md) gives the numbers first. This note proves all three statements, derives a perturbation bound, and explains how to evaluate the result using small factors.

## 1. Reading the notation

| Notation | Read it this way |
|---|---|
| $m,n,N$ | Number of output rows, number of input columns, and number of paired observations |
| $d=mn$ | The total number of weights. If $m=2,n=3$, then $d=2\times3=6$ |
| $\mathbb R^{m\times n}$ | All grids with $m$ rows, $n$ columns and real entries |
| $i,j,k,l$ | Positions in a grid. Indices start at zero in the examples |
| $G_i,A_i$ | The two matrices from observation $i$. Each is positive semidefinite |
| $\sum_i$ and $\mathbb E$ | Add the indicated terms, and take a probability-weighted average, respectively |
| $\bar G,\bar A$ | Add all observed matrices on that side and divide by $N$ |
| $T,M,S$ | True population curvature, empirical curvature, product of the observed means |
| $B,E$ | Best raw $q$-term approximation to $M$, and the regularized estimate |
| $X^\top$ | Transpose. Exchange rows and columns |
| $I$ | Identity of the required size, with ones on the diagonal and zeros elsewhere |
| $\operatorname{vec}$ and $\operatorname{mat}$ | Flatten a grid in row order, and undo that operation |
| $\langle X,Y\rangle_F$ | Multiply matching entries and add, the Frobenius inner product |
| $\|X\|_F$ | Square every entry, add, and take the square root |
| $\|x\|_2$ | The same length rule for a vector, a list of numbers |
| $\|X\|_{\rm op}$ | Largest possible output length of $X$ over all unit-length inputs |
| $\operatorname{tr} X$ | The trace of a square matrix, the sum of its diagonal entries |
| $\lambda_{\min},\lambda_{\max}$ | Smallest and largest eigenvalues of a real symmetric matrix |
| $\sigma_j$ | The $j$-th largest singular value, a nonnegative scale factor |
| $\le,\ge,\ne,\iff$ | At most, at least, unequal, and “if and only if” |
| $\min,\max$ | Take the smaller or larger of the listed numbers |

An eigenvector is a nonzero direction that a matrix only scales. Its scale factor is its eigenvalue. For example, a diagonal matrix with entries $2,5$ sends $(1,0)$ to $(2,0)$ and $(0,1)$ to $(0,5)$. Its condition number is $5/2=2.5$. For a positive definite symmetric matrix the condition number is always the largest eigenvalue divided by the smallest.

A real symmetric matrix $H$ is **positive semidefinite** when $x^\top Hx\ge0$ for every vector $x$. This is the same as saying every eigenvalue is nonnegative. It is **positive definite** when the answer is positive for every nonzero vector. Such a matrix has an inverse. We write these properties as $H\succeq0$ and $H\succ0$. The rank of a matrix counts its independent output directions. A singular square matrix has fewer such directions than its size.

In Lean the Frobenius inner product is Mathlib's `Matrix.toMatrixInnerProductSpace` with identity weight. The project proves its equality to the sum of entry products and to the Euclidean inner product of the flattened arrays. The norm uses `Matrix.Norms.Frobenius`.

## 2. What a small sample does and does not imply

A Kronecker product $U\otimes V$ replaces each entry $U_{ij}$ by a block equal to $U_{ij}V$. Its entry at row $(i,k)$ and column $(j,l)$ is $U_{ij}V_{kl}$. For example, $U_{ij}=3$ and $V_{kl}=2$ give the entry $6$.

The curvature quantities are

$$
T=\mathbb E[G\otimes A],\qquad
M=\frac1N\sum_{i=1}^N G_i\otimes A_i,\qquad
S=\bar G\otimes\bar A.
$$

Read the three expressions as the true average of paired products, the observed average of paired products, and the product of the two observed averages. In a layer of a large language model, $G_i$ can measure output sensitivity while $A_i$ measures the input pattern. Multiplying the paired matrices preserves which pattern occurred with which sensitivity.

Each $G_i\otimes A_i$ is positive semidefinite. Its eigenvalues are pairwise products of the two sets of nonnegative eigenvalues. Its rank is the product of the two ranks. Adding matrices cannot give more independent directions than the sum of their individual ranks. Therefore

$$
\operatorname{rank} M
\le\sum_{i=1}^N \operatorname{rank}(G_i)\operatorname{rank}(A_i)
\le N\max_i\{\operatorname{rank}(G_i)\operatorname{rank}(A_i)\}.
$$

If each side has rank one, eight observations can measure at most eight directions. If the layer has a million weights, at least 999,992 directions remain unmeasured. Small $N$ alone does not imply singularity. Even one observation with both factors equal to identities gives $M=I$.

Likewise, statistical dependence alone need not produce nonzero cross covariance. For instance, take a scalar $X$ equally likely to be $-1,0,1$, and use $G=(2+X)I$, $A=X^2I$. They are dependent and nonnegative. The average coefficient of their product is $(1+0+3)/3=4/3$, the same as $2\times(2/3)$. The relevant assumption is a nonzero centered **matrix of cross moments**. With independent draws across observations and finite first and paired moments, the observed means converge to the population means. In that setting the limiting error of $S$ is the norm of this population cross moment.

In this problem “separable” can mean equality to the specific product of means or equality to some arbitrary single product. Those conditions differ. The counterexample below excludes **every** single product, even allowing an extra identity shift.

## 3. Closed form without a dense curvature matrix

### Rearrange entries

Define the transformation $\mathcal R$ by

$$
[\mathcal R(H)]_{(i,j),(k,l)}=H_{(i,k),(j,l)}.
$$

Read this as collecting the two indices belonging to the first mode on the left and the two indices from the second mode on the right. The transformation is a permutation of entries. Reversing the index move recovers $H$, and multiplying corresponding entries and summing gives the same result before and after the move. In particular, all Frobenius distances are preserved.

For one product,

$$
\mathcal R(U\otimes V)=\operatorname{vec}(U)\operatorname{vec}(V)^\top.
$$

The right side is an outer product. It multiplies every entry of one list by every entry of the other list. For the lists $(2,3)$ and $(4,5)$ the four entries are $8,10,12,15$. Each column is a multiple of the first list. Its rank is at most one. Conversely every rank-one matrix has this form. A sum of at most $q$ products corresponds exactly to a rearranged matrix of rank at most $q$. This is the [Van Loan–Pitsianis rearrangement](https://ecommons.cornell.edu/entities/publication/ad6a5c71-2632-4652-b33a-72016d7abc4d).

### Build the centered feature columns

Write $g_i=\operatorname{vec}(G_i)$ and $a_i=\operatorname{vec}(A_i)$. Bars denote their sample means. Define

$$
C=\frac1N\sum_i (g_i-\bar g)(a_i-\bar a)^\top,\qquad
\mathcal R(M)=\bar g\bar a^\top+C.
$$

Here $C$ measures which entries of the two factors vary together. To check the identity, expand each product. The two negative mixed sums each equal $-\bar g\bar a^\top$. The positive constant sum adds one copy back. The remaining term is the average outer product minus one mean product.

Use two tall, thin matrices of feature columns

$$
X=\left[\bar g,\frac{g_1-\bar g}{\sqrt N},\ldots,\frac{g_N-\bar g}{\sqrt N}\right],\qquad
Y=\left[\bar a,\frac{a_1-\bar a}{\sqrt N},\ldots,\frac{a_N-\bar a}{\sqrt N}\right].
$$

Read each bracket as putting the listed columns next to each other. The two divisions by $\sqrt N$ make the product divide by $N$. For $N=4$, each side divides by $2$, so their product divides by $4$. The mathematical identity is $XY^\top=\mathcal R(M)$. We never need to multiply these two wide sides together.

### Factor the small product

Use thin QR decompositions $X=L F$ and $Y=R J$. The columns of $L$ and $R$ are orthonormal, meaning unit length and mutually perpendicular. Thus $L^\top L=I$ and $R^\top R=I$. The matrices $F,J$ contain their coefficients. Zero or repeated columns are allowed.

Compute the SVD of only the small matrix $C_0=FJ^\top$.

$$
C_0=\sum_j \sigma_j u_j v_j^\top,\qquad
\sigma_1\ge\sigma_2\ge\cdots\ge0.
$$

This says that $C_0$ is a sum of simple products ordered from the largest scale to the smallest. Each list of vectors $u_j$ and $v_j$ is orthonormal. Equivalently, the squared scales are the eigenvalues of $C_0 C_0^\top$. Nothing requires a formula by radicals for an arbitrary polynomial. The closed form uses a finite spectral decomposition.

The full mathematical product is $L C_0 R^\top$. Because $L$ and $R$ preserve lengths, replacing $u_j$ by $L u_j$ and $v_j$ by $R v_j$ gives its nonzero singular components with the same scales. The raw factors are

$$
U_j=\operatorname{mat}_{m\times m}(\sqrt{\sigma_j}L u_j),\qquad
V_j=\operatorname{mat}_{n\times n}(\sqrt{\sigma_j}R v_j),\qquad
B=\sum_{j=1}^q U_j\otimes V_j.
$$

Each side receives a square root of the scale. Their product has the full scale. Use zero pairs for missing terms. Lean equivalently puts the entire scale in the right row. When singular values tie, different choices of basis can give equally good fits.

Every positive singular direction lies in the span of the feature columns on its side. These columns represent symmetric matrices. Hence the nonzero terms may be chosen with symmetric factors and $B$ is symmetric. The proof in Lean also establishes symmetry by averaging a candidate with its transpose and using optimality. Symmetric factors can have negative eigenvalues, so a separate positivity argument is essential.

Define two numbers using only the singular values.

$$
b=\sqrt{\sum_{j\le q}\sigma_j^2}=\|B\|_F,\qquad
\tau=\sqrt{\sum_{j>q}\sigma_j^2}=\|M-B\|_F.
$$

Read $b$ as the length kept and $\tau$ as the length discarded. With scales $3,2,1$ and $q=2$, the kept length is $\sqrt{3^2+2^2}=\sqrt{13}$ and the discarded length is $\sqrt{1^2}=1$.

### Shrink and shift

Choose a positive prior scale $s$ and a condition limit $K>1$. Treat the prior as one extra observation. Set

$$
\alpha=\frac{N}{N+1},\qquad
c=\max\left\{\frac{s}{N+1},\frac{\alpha(b+\tau)}{K-1}\right\},
\qquad \gamma=c+\alpha\tau.
$$

The sample weight $\alpha$ is between zero and one. The first candidate for $c$ ensures a strictly positive floor, even when all samples are zero. The second enforces the chosen limit on the largest-to-smallest eigenvalue ratio. The extra term $\alpha\tau$ covers negative curvature introduced by truncation.

The final answer is

$$
\boxed{E=\alpha B+\gamma I_d
       =\sum_{j=1}^q(\alpha U_j)\otimes V_j+\gamma I_d},
\qquad 0<q<\min(m^2,n^2).
$$

Here $I_d$ is the identity on all $d=mn$ entries. There is no admissible positive budget if either factor has dimension one. The method is designed for small $q$, such as two. The estimate need not be nonseparable on data that have no such information. The explicit example proves that two terms are genuinely needed on dependent data.

### Apply and store

For a weight grid $W$,

$$
\operatorname{mat}(E\operatorname{vec}W)
=\gamma W+\alpha\sum_{j=1}^q U_j W V_j^\top.
$$

This says to multiply the original grid on its left and right, add the results, rescale them and add the shifted original. For a single diagonal factor pair $U=\operatorname{diag}(2,3)$ and $V=\operatorname{diag}(4,5)$, the top-left entry of $W$ is multiplied by $2\times4=8$ and the bottom-right entry by $3\times5=15$. No four-by-four operator is needed.

The fitted storage grows as $q(m^2+n^2)$ real numbers, plus scalar diagnostics. Work to apply the result grows as $q(m^2n+mn^2)$. Fitting by thin QR uses temporary storage proportional to $(N+1)(m^2+n^2)+(N+1)^2$ in the sample-starved regime. The Python version packs only the symmetric upper triangle, multiplying each off-diagonal entry by $\sqrt2$ because it occurs twice in the inner product. The small matrix has at most $N+1$ rows and columns. Lean allows padding the thin bases through $q+1$ columns when needed, capped by the side dimension. This keeps the proof valid at $N=1$ even for $q=2$.

The Lean definitions of $M$ and $\mathcal R$ specify the target for a proof. The constructor `coreFit` takes only $L,R,C_0$, a budget and scalars. Its proof relates the small result to that mathematical target. The executable code never constructs $M$ or $\mathcal R(M)$.

## 4. Exact positive definiteness and conditioning

Let $x$ be any direction of length one. The absolute value of the scalar $x^\top D x$ is bounded by $\|D\|_F$. To see why, write it as $\langle D,xx^\top\rangle_F$ and use the Cauchy–Schwarz inequality, which says the absolute inner product is no larger than the product of the lengths. The outer product $xx^\top$ has Frobenius length $\|x\|_2^2=1$.

Apply that fact to $D=M-B$. Since $M$ is positive semidefinite,

$$
x^\top Bx=x^\top Mx-x^\top(M-B)x\ge-\tau.
$$

The raw fit can lose at most the discarded length in any direction. Applying the same fact to $B$ gives $x^\top Bx\le b$. Substitute the proposed shift.

$$
c=\gamma-\alpha\tau
\ \le\ x^\top Ex\ \le\
\gamma+\alpha b=c+\alpha(\tau+b)\le Kc.
$$

The last inequality follows by multiplying the definition of the second lower bound on $c$ by $K-1$. Every eigenvector can be rescaled to have length one. Hence every eigenvalue lies between $c$ and $Kc$.

$$
\lambda_{\min}(E)\ge c\ge s/(N+1)>0,\qquad
\frac{\lambda_{\max}(E)}{\lambda_{\min}(E)}\le K.
$$

This is a deterministic statement for every positive sample count and valid budget. There is no assumption about the rank of the sample. There is also no need to assume $B$ is positive semidefinite. For example, if $b=3$, $\tau=1$, $N=3$, $s=1$ and $K=5$, then $\alpha=3/4$, $c=\max(1/4,3/4)=3/4$ and $\gamma=3/2$. The allowed eigenvalues run from $0.75$ to $3.75$. The ratio is at most $5$.

There is a concrete reason to include the tail. Use five diagonal sample pairs, with a single one at diagonal position $i$ on the left and $j$ on the right, at positions $(0,0),(1,0),(1,1),(2,1),(2,2)$. The nonzero part of the rearrangement is one fifth of

$$
\begin{pmatrix}1&0&0\\1&1&0\\0&1&1\end{pmatrix}.
$$

The two-component truncation has a negative value at position $(0,2)$, about $-0.04834$ after dividing by five. That entry is the quadratic form of the raw operator on a grid with a single one at $(0,2)$. The numerical test checks the negative raw value and the positive regularized value.

## 5. What the truncation optimizes

The following argument is the Frobenius form of the Eckart–Young theorem. Take $Z=\mathcal R(M)$ and take any candidate $D$ of rank at most $q$. Let $P$ project orthogonally onto the column space of $D$. A projector keeps the part of a vector inside a chosen set of directions and discards its perpendicular part. It satisfies $P^\top=P$ and $P^2=P$.

Split the difference into perpendicular parts.

$$
\|Z-D\|_F^2
=\|(I-P)Z\|_F^2+\|PZ-D\|_F^2
\ge\|Z\|_F^2-\|PZ\|_F^2.
$$

The equality is the same rule as $3^2+4^2=5^2$ for the perpendicular sides and hypotenuse of a right triangle. The inequality drops a nonnegative square.

Write $Z=\sum_j\sigma_j u_jv_j^\top$ using the lifted singular directions. Then

$$
\|PZ\|_F^2=\sum_j \sigma_j^2 w_j,\qquad
w_j=\|Pu_j\|_2^2,\qquad 0\le w_j\le1,\qquad \sum_j w_j\le q.
$$

Projection cannot increase length. The total weight is at most the number of kept directions. To check this, complete the left singular vectors to an orthonormal basis. Summing their squared projected lengths gives $\operatorname{tr}P$, exactly the dimension of the projected space. Omitting any zero-scale directions cannot increase that sum.

The biggest weighted sum puts weight one on the largest $q$ squares. Any weight left on a smaller value can be moved to a larger value whose weight is still below one. For squares $9,4,1$ and budget two, weights $(1,1/2,1/2)$ give $9+2+1/2=11.5$. Moving the last half unit to the second position gives $9+4=13$.

It follows that

$$
\|Z-D\|_F^2\ge\sum_{j>q}\sigma_j^2.
$$

The truncated SVD achieves equality. Undoing the isometry proves

$$
\min_{\operatorname{rank}\mathcal R(B')\le q}\|M-B'\|_F^2
=\|M-B\|_F^2=\tau^2 .
$$

Here the prime marks a competing approximation. The minimization includes arbitrary real factors, with no positivity or symmetry restriction. Lean uses the equivalent trace argument with a spectral cutoff in [Projection.lean](Curvature/Projection.lean). [SmallCore.lean](Curvature/SmallCore.lean) shows that compressing a competitor by $L^\top D R$ preserves the rank upper bound and cannot increase its error. This is why optimizing on the small core is sufficient.

### Centered truncation and full truncation are different problems

If the first term must be $S$, spend $q-1$ terms on $C=\mathcal R(M-S)$. This is optimal among sums with that **fixed** first term. The unrestricted problem requires truncating $\bar g\bar a^\top+C$ with all $q$ slots available. The feature construction solves the latter problem.

For a fixed positive shift $\gamma$, the best unweighted fit with that prescribed shift would instead truncate $\mathcal R(M-\gamma I)$. That fit need not satisfy the desired eigenvalue bounds. Here the optimality theorem concerns the raw truncation $B$. The safety step changes it. In the two-sample example $B=M$ has zero fitting error, while every positive definite estimate has positive fitting error because $M$ is singular.

### Where strict improvement follows from a nonzero centered term

When $M\ne S$, at least one entry of $M-S$ differs from zero. Call it $z$. A grid with a single one at position $(i,j)$ is denoted $F_{ij}$. The correction $zF_{ij}\otimes F_{kl}$ fixes just the entry $((i,k),(j,l))$. Its squared error decrease is $z^2>0$. For example an error of $1/4$ disappears, reducing the sum of squares by $1/16$.

The corrected candidate has at most two products. The optimum cannot be worse. Thus $q\ge2$ and $\mathcal R(M-S)\ne0$ imply

$$
\|M-B\|_F<\|M-S\|_F.
$$

This proof also works for the population itself if we are given its exact matrix and approximate that **same** target. It cannot replace the observed target on one side of the calculation with an unknown population on the other side.

## 6. What can be guaranteed about population error

### An exact test and a usable safety margin

Let $D=E-S$ be the update from the separable baseline to the final estimate. Subtracting $D$ from the old error gives the new error. Expanding the square gives

$$
\|T-E\|_F^2=\|T-S\|_F^2+\|D\|_F^2-2\langle T-S,D\rangle_F.
$$

Therefore **strict improvement is equivalent to**

$$
2\langle T-S,D\rangle_F>\|D\|_F^2.
$$

The inner product measures how far the update points along the true missing correction. A positive value alone is insufficient. For the scalar target $1$, baseline $0$ and estimate $3$, the two sides are $2\times1\times3=6$ and $3^2=9$. The estimate overshoots. With estimate $1/2$, the sides are $1$ and $1/4$, and the error goes down.

Suppose an external guarantee provides $\|T-M\|_F\le\varepsilon$. Here $\varepsilon$ is a nonnegative upper limit on sampling error. By Cauchy–Schwarz a sufficient condition is

$$
2\langle M-S,D\rangle_F>\|D\|_F^2+2\varepsilon\|D\|_F.
$$

Another sufficient condition, obtained by the triangle inequality, is

$$
\tau+\|E-B\|_F+2\varepsilon < \|M-S\|_F.
$$

One copy of $\varepsilon$ covers the possible increase in the new error. The other covers a possible decrease in the old error. In the two-sample example at $t=1$ the empirical improvement in norm is $1/4-1/\sqrt{24}\approx0.04588$. The second certificate guarantees improvement for any target within a Frobenius distance less than about $0.02294$ of $M$. The problem gives no such error bound. No concentration assumption is silently added.

### The finite-sample obstruction

Keep the two samples in the README. Put $P_+=(P+Q)/2$ and $P_-=(P-Q)/2$. They are the half-sum and half-difference. Define $D_0=P_-\otimes P_-$. In this paragraph $D_0$ is a population direction, different from the update $D$ above. The four probabilities in the README yield

$$
T(t)=S+tD_0,\quad S=P_+\otimes P_+,\quad M=S+D_0.
$$

This follows by expanding the four weighted products. The probability of drawing the observed ordered pair of samples independently is $((1+t)/4)^2>0$. The population means give exactly the observed baseline $S$. The centered sample correlation is $\mathcal R(D_0)\ne0$ and the centered population correlation is $t\mathcal R(D_0)\ne0$.

Any rule using only these samples must return the same matrix $F$ when the observed data are identical. The following two cases exhaust all possible answers.

- If $F=S$, then the errors tie for every $t$.
- Otherwise let $a=\|F-S\|_F>0$. Take $0<t<1$ small enough that $2t\|D_0\|_F<a$. The reverse triangle inequality gives
  $$
  \|T(t)-F\|_F\ge a-t\|D_0\|_F>t\|D_0\|_F=\|T(t)-S\|_F.
  $$

For example $\|D_0\|_F=1/4$. If the rule moves $0.1$ away from $S$, choose $t=0.1$. The baseline error is $0.025$ and the rule's error is at least $0.1-0.025=0.075$.

For $0<t<1$, all four atoms have positive probabilities and $T(t)=(1-t)S+tM$ is positive definite. Indeed, $P_+$ is positive definite since its quadratic form on $(x,y)$ is $x^2/2+(x+y)^2/4$, which can vanish only when both numbers are zero. Hence $S$ is positive definite. The term $M$ is positive semidefinite. This eliminates any reliance on a singular population.

The obstruction applies to all storage budgets and to unrestricted outputs. Repeating the construction in larger dimensions by embedding the two projectors in a corner gives arbitrarily small sample-to-dimension ratios. The embedded version can be singular outside the corner. The two-dimensional full-support version already has a positive definite target.

### Exact arithmetic for the witness

The two small grids are

$$
P_+=\begin{pmatrix}3/4&1/4\\1/4&1/4\end{pmatrix},\qquad
P_-=\begin{pmatrix}1/4&-1/4\\-1/4&-1/4\end{pmatrix}.
$$

Their inner product is $(3-1-1-1)/16=0$. Their squared lengths are $(9+1+1+1)/16=3/4$ and $4/16=1/4$. The rearrangement is the sum of their two self outer products. Thus the singular values are $3/4$ and $1/4$. Keeping one gives $S$ with squared error $(1/4)^2=1/16$. Keeping two gives $M$ with zero residual.

With $N=2$, $s=1/4$ and $K=9$ the calculation is

$$
\alpha=2/3,\quad b=\sqrt{5/8},\quad \tau=0,\quad
c=\max\{1/12,\sqrt{5/8}/12\}=1/12,\quad \gamma=1/12.
$$

The nonzero eigenvalues of $M$ are also $3/4,1/4$ in this special example. Each building block is a rank-one projector, so $P\otimes P$ is the outer product of $\operatorname{vec}(P)$ with itself, and similarly for $Q$. The other two eigenvalues vanish. Multiplying by $2/3$ and adding $1/12$ gives $7/12,1/4,1/12,1/12$ for $E$. The ratio is $(7/12)/(1/12)=7$. This is below the chosen ceiling of $9$.

For general $t$ the squared errors reduce to

$$
\|T(t)-S\|_F^2=\frac{t^2}{16},\qquad
\|T(t)-E\|_F^2=\frac{t^2}{16}+\frac1{16}-\frac{t}{12}.
$$

One check is that $\|E-S\|_F^2=1/16$ and $\langle D_0,E-S\rangle_F=1/24$. The first error exceeds the second precisely when $t/12>1/16$, or $t>3/4$. At $t=1$ we get $1/16+1/16-1/12=1/24$. At $t=1/2$ we get $7/192$ versus $3/192$.

### Why a single product plus a different shift cannot reproduce this estimate

Use the linear map $L_0(X)=(X_{00}-X_{11},X_{01})$ on each factor. It extracts the difference of diagonal entries and one off-diagonal entry. It maps the identity to $(0,0)$, $P$ to $(1,0)$ and $Q$ to $(0,1/2)$. Apply the map on both sides of the rearrangement. Every single product becomes a two-by-two outer product with determinant zero. Any identity shift vanishes. The determinant of a grid $\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$ is $ad-bc$.

For $E$ the resulting grid has diagonal entries $1/3$ and $1/12$, giving determinant $1/36$. For $T(t)$ it gives $t/16$. Both are nonzero for $t>0$. This verifies genuine nonseparability even with a free identity shift. The Lean declaration `minor_one_term` spells out the entries of this test.

## 7. How much the weighted singular directions can move

### Define the object first

A general nonseparable curvature does not specify a unique left and right weighting. Here the convention is the positive square root of the **whole** operator.

$$
Z_H=\operatorname{mat}\bigl(H^{1/2}\operatorname{vec} W\bigr).
$$

The symbol $H^{1/2}$ means the symmetric positive semidefinite matrix whose square equals $H$. Read the formula in three steps. Flatten the target weight grid $W$, multiply it by the positive square root of the curvature, and restore the original grid shape. This choice guarantees

$$
\|Z_H\|_F^2=(\operatorname{vec}W)^\top H\operatorname{vec}W.
$$

Thus the length measures curvature-weighted size. For example a component of size $3$ in a direction with curvature $4$ becomes $3\sqrt4=6$. Its squared weighted size is $6^2=36$, which is also $4\times3^2$.

If $H=G\otimes A$, its root is $G^{1/2}\otimes A^{1/2}$ because this product is positive semidefinite and its square is $H$. The formula reduces to $Z_H=G^{1/2}WA^{1/2}$. With nonseparable curvature the transformation can change matrix rank. Truncating this transformed grid need not solve a rank-constrained weighted loss problem in the original coordinates. The theorem below concerns the specified singular subspaces.

### The bound

Let $1\le r<\min(m,n)$ be the number of directions to retain. The **top-$r$ left singular subspace** consists of all combinations of the first $r$ left singular directions of $Z_H$. Write $P_H$ for its orthogonal projector. For the right subspace use the corresponding right projector instead. A projection matrix allows comparisons without worrying about a vector's sign or the choice of basis within the subspace.

Use the true curvature $T$ as reference. Assume the squared singular-value gap

$$
g=\sigma_r(Z_T)^2-\sigma_{r+1}(Z_T)^2>0.
$$

This says the last direction we keep has strictly larger scale than the first we discard. With singular values $3,2,1$ and $r=2$, the gap is $2^2-1^2=3$. A tie at the boundary can allow different equally valid choices even for identical data.

Choose a candidate $H$, either $E$ or $S$. Put

$$
\delta_H=\|T-H\|_F,\qquad e_H=\|W\|_F\sqrt{\delta_H}.
$$

The first number is curvature error. The second bounds how much the weighted grid changes. For either the left or right subspace,

$$
\boxed{\|P_H-P_T\|_F
 \le\frac{2(\|Z_T\|_F+\|Z_H\|_F)\|Z_T-Z_H\|_F}{g}
 \le\frac{2(2\|Z_T\|_F+e_H)e_H}{g}.}
$$

The same function of curvature error applies to both candidates. For example if $\|W\|_F=1$, $\|Z_T\|_F=2$, $g=3$ and the errors are $0.01$ and $0.04$, the two $e_H$ values are $0.1$ and $0.2$. The upper bounds are $2(4+0.1)0.1/3\approx0.2733$ and $2(4+0.2)0.2/3=0.56$. A smaller upper bound need not mean a smaller actual displacement. The second example below proves this distinction is necessary.

For readers using angles, the projector distance is $\sqrt2$ times the square root of the sum of squared sines of the principal angles between the two subspaces. In one dimension this is $\sqrt2\,|\sin\theta|$, where $\theta$ is the angle between the lines. Equal lines have distance zero and perpendicular lines have distance $\sqrt2$.

### Why the root bound also works for singular matrices

Set $X=T^{1/2}$, $Y=H^{1/2}$ and $D=X-Y$. Let $v$ be any unit eigenvector of $D$ with eigenvalue $z$. The identity

$$
T-H=DX+YD
$$

holds by expansion, since the two cross terms cancel in their given order. We do not assume $X$ and $Y$ commute. Write $p=v^\top Xv$ and $q'=v^\top Yv$. Both numbers are nonnegative. Testing the equation on $v$ gives

$$
z=p-q',\qquad
|v^\top(T-H)v|=|z|(p+q')\ge |z|^2.
$$

The inequality uses $p+q'\ge|p-q'|$. For $p=5,q'=2$ the product is $3\times7=21$ and the square is $9$. The left side is at most $\delta_H$. Every eigenvalue of $D$ therefore has square at most $\delta_H$. Expand $\operatorname{vec}W$ in an orthonormal eigenbasis of $D$ to get $\|Z_T-Z_H\|_F\le e_H$. In Lean this is `weighted_difference`.

A useful refinement in ordinary mathematics follows from the same calculation. One may replace $\delta_H$ in the root estimate by $\|T-H\|_{\rm op}$. If the two eigenvalue floors are $c_T,c_H\ge0$ with at least one positive, then $p+q'\ge\sqrt{c_T}+\sqrt{c_H}$. The sharper grid error bound is

$$
\|W\|_F\min\left\{\sqrt{\|T-H\|_{\rm op}},
\frac{\|T-H\|_{\rm op}}{\sqrt{c_T}+\sqrt{c_H}}\right\}.
$$

For the estimate the certified floor $c_H=c$ is available. The formal theorem deliberately uses the common Frobenius bound, which remains meaningful when both floors vanish.

### Why the projector bound holds

For left directions set $A_0=Z_T Z_T^\top$ and $A_1=Z_H Z_H^\top$. For right directions reverse the order in both products. Their eigenvalues are the squared singular values. Write $P=P_T$ and $Q=P_H$.

Projecting onto the largest $r$ eigenvectors captures the most trace. Moving any of that projection outside the leading reference space loses at least the gap times the moved weight. In the reference eigenbasis the diagonal entries of $Q$ lie between zero and one and sum to $r$. The lost weight is $r-\operatorname{tr}(PQ)$. To see this, sum $1-Q_{ii}$ over the first $r$ positions. The same amount appears on the other positions. Each lost unit costs at least $\sigma_r^2$ and earns back at most $\sigma_{r+1}^2$. Thus

$$
\operatorname{tr}(A_0(P-Q))\ge g(r-\operatorname{tr}(PQ))
   =\frac g2\|P-Q\|_F^2.
$$

The last equality follows by expanding the squared norm and using $P^2=P$, $Q^2=Q$ and $\operatorname{tr}P=\operatorname{tr}Q=r$. Since $Q$ maximizes the captured trace for $A_1$, we have $\operatorname{tr}(A_1(P-Q))\le0$. Subtraction and Cauchy–Schwarz give

$$
\frac g2\|P-Q\|_F^2 \le
\langle A_0-A_1,P-Q\rangle_F
\le \|A_0-A_1\|_F\|P-Q\|_F .
$$

If the projectors are equal the bound holds immediately. Otherwise divide by the positive distance and by $g/2$. Finally split the difference of the two products as

$$
A_0-A_1=(Z_T-Z_H)Z_T^\top+Z_H(Z_T-Z_H)^\top.
$$

The norm of each product is at most the product of the norms. Adding both bounds gives the first inequality in the box. The second uses the root estimate and $\|Z_H\|_F\le\|Z_T\|_F+e_H$. This is a direct proof of a gap-based perturbation result. For related background see [Yu, Wang and Samworth on Davis–Kahan bounds](https://arxiv.org/abs/1405.0680). The Lean proof uses the trace calculation above.

In Lean, `Leading S P a b` checks that $P$ is a symmetric projector, that the spectrum on its range is at least $a$, and that the complementary spectrum is at most $b$. The tests use actual positive semidefinite matrices. The trace fixes the number of retained directions. The reference condition is $a>b$. A competing estimate can have tied directions.

### A closer operator that gives the wrong leading direction

Take a second two-atom population, giving each of the following pairs probability one half. Write $F_0=\operatorname{diag}(1,0)$ and $F_1=\operatorname{diag}(0,1)$. The notation $\operatorname{diag}$ puts the listed numbers on the diagonal and zeros elsewhere. Take the pairs $(1.5 F_0,F_0)$ and $(0.5 F_1,F_1)$, and observe each once.

With the same settings as before the diagonal entries of $T,S,E$ in row order are

$$
T:(3/4,0,0,1/4),\quad
S:(3/8,3/8,1/8,1/8),\quad
E:(7/12,1/12,1/12,1/4).
$$

Their squared errors are $1/24$ for $E$ and $5/16$ for $S$. Choose $W=\operatorname{diag}(1,8/5)$ and $r=1$. Because all the operators are diagonal, each squared row length is the corresponding diagonal curvature times the square of the weight.

| Curvature used | First squared length | Second squared length | Leading direction |
|---|---:|---:|---|
| True | $3/4=0.75$ | $(1/4)(8/5)^2=0.64$ | First |
| Separable | $3/8=0.375$ | $(1/8)(8/5)^2=0.32$ | First |
| Estimate | $7/12\approx0.5833$ | $(1/4)(8/5)^2=0.64$ | Second |

There are no ties. The baseline gives the exact leading line. The estimate gives a perpendicular line despite its smaller curvature error. [Reversal.lean](Curvature/Reversal.lean) checks the example using Mathlib's positive square root `CFC.sqrt`. This is why the theorem compares **bounds** and makes no universal claim that the actual estimated subspace is closer.

### Evaluating the weighted example without a dense square root

The optional numerical diagnostic [weighted_demo.py](weighted_demo.py) uses a series only for applying the square root to $W$. Fitting the estimator is closed form. Set $u=\gamma+\alpha b$, an upper eigenvalue bound, and $Z=I-E/u$. All eigenvalues of $Z$ lie between zero and $z=1-c/u<1$.

For a scalar $x$ with $0\le x<1$, the binomial expansion gives

$$
\sqrt{1-x}=1-\sum_{k=1}^{\infty} a_k x^k,\qquad
a_1=1/2,\qquad a_{k+1}=a_k\frac{2k-1}{2k+2}.
$$

The first coefficients are $1/2,1/8,1/16$. Apply this formula to each eigenvalue of $Z$ and multiply by $\sqrt u$. To calculate the next power on a grid, subtract the estimator action divided by $u$ from the current grid. The program keeps only a working grid and the accumulated answer. Since the coefficients are decreasing, the norm of the rest after $k$ terms is at most

$$
\sqrt u\,\|W\|_F\,a_{k+1}\frac{z^{k+1}}{1-z}.
$$

The program stops when this upper bound is below the chosen tolerance and raises an error if the term budget is exhausted. This bound refers to the mathematical series. Rounding errors in NumPy are separate. The series and the optional sharper operator-norm refinement are explained here outside Lean. The exact weighted-energy identity, both Frobenius subspace bounds and the diagonal reversal are machine-checked.
