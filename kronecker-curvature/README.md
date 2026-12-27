# Curvature from very few paired samples

**A small, invertible estimate is possible. A strict improvement for every dependent population is impossible.** The obstruction is statistical. The same two observations can arise from different populations. In one population the two-term estimate wins. In another, the product of the means wins.

The [Lean entry point](Curvature.lean) proves both outcomes and a theorem ruling out any universal winner. [Derivations](DERIVATIONS.md) explains the estimator and proofs. [The Python implementation](estimator.py) fits and applies the operator without building a large curvature matrix. [Verification output](proof-check.txt) records the checks.

## A two-sample example

A matrix is a grid of numbers. Here each sample contains two grids. Take these two building blocks.

$$
P=\begin{pmatrix}1&0\\0&0\end{pmatrix},
\qquad
Q=\begin{pmatrix}1/2&1/2\\1/2&1/2\end{pmatrix}.
$$

The first observed pair is $(P,P)$. The second is $(Q,Q)$. Imagine a population in which each of those pairs has chance $1/2$. Both halves of a pair always match.

| Quantity | Exact value | Meaning |
|---|---|---|
| Empirical operator $M$ | $(P\otimes P+Q\otimes Q)/2$ | Average the two paired products |
| Separable baseline $S$ | $((P+Q)/2)\otimes((P+Q)/2)$ | Average each side first |
| Regularized estimate $E$ | $(P\otimes P+Q\otimes Q)/3+I/12$ | Keep two terms and give every direction a positive floor |
| Squared error of $S$ | $1/16=0.0625$ | The smallest squared error of **any** single product for this population |
| Squared error of $E$ | $1/24\approx0.04167$ | One third less squared error |
| Condition number of $E$ | $7$ | The largest stretch is seven times the smallest |

Read $\otimes$ as “Kronecker product”. Each number in the left grid multiplies a copy of the right grid. The letter $I$ stands for the identity, which leaves an input unchanged. The squared error is the sum of the squared differences between corresponding entries. The Frobenius error is its square root. The two errors above therefore give $1/\sqrt{24}<1/4$.

The raw estimate $M$ sends the nonzero grid $\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$ to zero. This makes $M$ singular, meaning it cannot be inverted. The estimate $E$ maps that same grid to one twelfth of itself. It also needs both terms. Even a single product with a freely chosen identity shift cannot represent $E$.

## What changes the winner

Keep the observed pairs fixed. Let $t$ say how strongly the two sides of a randomly drawn pair tend to match. The table gives the probability of each possible pair, using $0<t\le1$.

| Left side | Right side $P$ | Right side $Q$ |
|---|---:|---:|
| $P$ | $(1+t)/4$ | $(1-t)/4$ |
| $Q$ | $(1-t)/4$ | $(1+t)/4$ |

Every value in this range has a nonzero centered correlation and gives the observed pairs a positive chance. Each side separately still picks $P$ or $Q$ half the time. The product of the means stays fixed, and the true paired average changes.

| Correlation strength | Squared error of the baseline | Squared error of the estimate | Smaller error |
|---|---:|---:|---|
| $t=1/2$ | $3/192$ | $7/192$ | Baseline |
| $t=3/4$ | $9/256$ | $9/256$ | Tie |
| $t=7/8$ | $147/3072$ | $115/3072$ | Estimate |
| $t=1$ | $1/16$ | $1/24$ | Estimate |

Lean proves the exact crossover at $3/4$. It also proves that **every possible fixed output** fails the requested strict inequality for some $0<t<1$. The true curvature can even be positive definite with all four pairs possible. See [FullSupport.lean](Curvature/FullSupport.lean).

## How this helps with a language model

A layer stores weights in a grid. One side describes the input features. The other describes how changes in the outputs affect the loss, the number training tries to reduce. Pairing preserves which input pattern occurred alongside which output sensitivity. Separate averages lose that information.

Curvature measures how much the loss bends when weights change. Suppose a proposed change has two entries, $+1$ and $-1$, in the off-diagonal positions of the example. Its squared length is $1^2+(-1)^2=2$. The raw matrix assigns zero bending cost in this direction. With the estimate, the quadratic part of the predicted loss increase is $2\times(1/12)/2=1/12$. This is the local, second-order part of the loss model. A real training step may also have a first-order contribution from the gradient.

The floor prevents a training method from dividing by zero in directions that the small sample did not measure. It does not tell us which unobserved population produced the data.

## How the computation stays small

~~~text
N paired samples
    │
    ├── left mean and centered samples ── thin QR ── left basis and coefficients
    └── right mean and centered samples ─ thin QR ── right basis and coefficients
                                                         │
                                  multiply the two coefficient arrays
                                                         │
                                       small singular value decomposition
                                                         │
                                    keep q pairs and compute one shift
                                                         │
                                  apply each pair directly to the weight grid
~~~

Here $N$ counts observations and $q$ counts retained products. Thin QR rewrites a collection of columns using perpendicular unit directions and their coefficients. Singular value decomposition, abbreviated SVD, orders the directions of a matrix by how much they stretch inputs. The small product in Python has at most $N+1$ rows and $N+1$ columns.

For an $m$-by-$n$ weight grid, each pair stores an $m$-by-$m$ matrix and an $n$-by-$n$ matrix. Lean enforces $0<q<\min(m^2,n^2)$ in `Budget`. In practice choose $q$ much smaller than that upper limit. For $m=n=1024$, $N=8$ and $q=2$, the dense operator would have $1{,}099{,}511{,}627{,}776$ numbers. The retained pairs have $4{,}194{,}304$ numbers plus a few scalars. In 64-bit arithmetic that is 8 TiB versus about 32 MiB of retained storage. This comparison excludes the input samples and temporary fitting workspace.

A separate [large example](large_example.py) uses three paired observations of a $512$-by-$512$ weight grid. Run `python3 large_example.py`. It stores 8 MiB of factors. It computes the hypothetical 512 GiB dense size using integer arithmetic. Peak process memory includes fitting, inputs, the interpreter and the numerical libraries. It varies by machine. One MiB is 1,048,576 bytes, and one GiB is 1,024 MiB.

## Reproduce the checks

Lean and Mathlib are pinned to `v4.37.1`. With Lean installed through [elan](https://github.com/leanprover/elan), the project uses the version in `lean-toolchain`. The script also recognizes the workspace-local toolchain when present. A fresh checkout needs network access for the pinned packages and Mathlib cache.

~~~sh
./verify.sh
~~~

The script builds the library, checks the axiom dependencies of every named theorem, and replays the compiled project declarations through Lean's kernel. To include numerical tests, use a Python environment with NumPy.

~~~sh
./verify.sh --python
~~~

The optional run includes 17 unit tests and [100 repeatable stress cases](stress.py), with 1,600 basis actions and 1,000 random directions. The stress check uses a tolerance of one ten-billionth after scaling the errors.

An explicit executable can be supplied with `PYTHON=/path/to/python3 ./verify.sh --python`. The archive contains source and a dependency lockfile. It omits the downloaded compiler and build caches.

The entry point ends with the following command.

~~~lean
#print axioms Curvature.main_theorem
~~~

The expected axiom list consists of Lean's standard `propext`, `Classical.choice` and `Quot.sound`. These are propositional extensionality, classical choice, and soundness of quotient types.

## Use the numerical estimator

~~~python
import numpy as np
from estimator import fit

P = np.diag([1., 0.])
Q = np.ones((2, 2)) / 2
G = np.stack([P, Q])
A = G.copy()
model = fit(G, A, q=2, prior=0.25, condition_limit=9.)
W = np.array([[0., 1.], [-1., 0.]])
print(model.raw_action(W))      # zero up to rounding
print(model.apply(W))           # W / 12 up to rounding
print(model.floor, model.upper) # certified bounds in exact arithmetic
~~~

The two settings are design choices. `prior` is a positive curvature scale. `condition_limit` is the largest permitted ratio between the biggest and smallest eigenvalues. The shift adapts to the samples. The probability law determines which settings minimize population error. A fixed condition ceiling can leave a positive shift even with infinitely many samples, and a fixed budget can leave a nonzero approximation error.

The optional [weighted comparison](weighted_demo.py) applies the square root by a convergent series, one small matrix action at a time. The estimator itself uses a finite QR and SVD calculation. The demo reports the series remainder bound separately from floating-point rounding.

## Proof map

| File | Checked result |
|---|---|
| [Basic](Curvature/Basic.lean) | Actual `Matrix.kronecker`, paired means, centered identity, Frobenius matrix inner product, linear isometry and operator action |
| [Projection](Curvature/Projection.lean), [Spectral](Curvature/Spectral.lean), [Truncation](Curvature/Truncation.lean) | Spectral ordering, comparison with all rank-bounded matrices, exact retained and discarded energy |
| [Kronecker](Curvature/Kronecker.lean), [Strict](Curvature/Strict.lean) | Best unrestricted and fixed-baseline approximations, symmetry and strict improvement on the same target |
| [Regularization](Curvature/Regularization.lean), [Estimator](Curvature/Estimator.lean) | Explicit floor, every eigenvalue, invertibility, condition bound and factor-only application |
| [SmallCore](Curvature/SmallCore.lean), [Factored](Curvature/Factored.lean), [Reduction](Curvature/Reduction.lean) | Correct small-core fit, existence of thin factors even for one observation |
| [Dominance](Curvature/Dominance.lean), [Population](Curvature/Population.lean), [FullSupport](Curvature/FullSupport.lean) | Exact comparison criterion, sampling margin, four-atom laws and impossibility theorem |
| [Witness](Curvature/Witness.lean), [Sharpness](Curvature/Sharpness.lean) | Explicit singular vector, determinant, `Matrix.PosDef`, exact errors and best one-term comparison |
| [Subspace](Curvature/Subspace.lean), [Weighting](Curvature/Weighting.lean), [Reversal](Curvature/Reversal.lean) | Both weighted singular subspaces, square-root sensitivity and an exact reversal of the leading direction |

The Lean results concern exact real arithmetic. The NumPy code uses floating point. Its tests compare small matrix actions with direct sample averages without constructing the dense curvature matrix.
