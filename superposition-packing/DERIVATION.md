# Superposition packing with exact iterative interference cancellation

Φ ∈ ℝ^(d×N) has unit columns φ_i, g_ij = ⟨φ_i, φ_j⟩, μ = max_{i≠j} |g_ij|. z has at most s nonzero entries and
y = Φz. Lean names are in `code`; the combined statements are `superposition_main` (sections 1–4) and
`superposition_limits` (section 5) in `Superposition.lean`.

## 0. Where the problem statement had to be corrected

1. **The "greedy dominance" alternative is false.** On three plane vectors at 120° (μ = 1/2),
   z = (1, 0.9, 0) and z' = (0.1, 0, −0.9) both satisfy |z_t| > μ/(1−(s−t)μ) · Σ_{r>t}|z_r| and have the same y. No
   decoder can return both (`stated_dominance_insufficient`). A corrected condition is in section 2.3.
2. **"Each step finds the largest remaining entry" is false in general**, even when (2s−1)μ < 1. A 36×37 frame with
   s = 3 and entries 1, 0.95, 0.9 selects 0.95 first (`largest_first_false`). What always holds is that each step
   selects a new active entry of size at least (1 − 2(s−1)μ) times the largest one left (`Coherent.round`).
3. **The recursion z ← T_τ(z + Φᵀ(y − Φz)) is not exact in finitely many steps.** With two overlapping active atoms and
   no false detections, no iterate equals z, for any threshold schedule (`iht_never_exact`). Numerically, on witness 2
   its error shrinks by a factor 4 per step. Exactness needs a least-squares refit on the support found so far, which
   is the "Φ_{S_t} ẑ_{S_t}" of Part A read as a fit.
4. **|z_tail| ≤ μ Σ|z_loud| does not make one step fail for every frame** (`drowning_not_universal`). It does when the
   cross-talk is aligned, which is the worst case (section 2.1).
5. **SNR = 1/(K−1) is not true input by input.** With equal Frobenius energies a single x can give SNR 2 at K = 2
   (`snr_pointwise_false`). It is exact when averaged over inputs with XXᵀ = αI (`snr_exact`).
6. **N_max has no single value; it depends on the decoder.** If any decoder is allowed, N is unlimited as soon as d ≥ 2s.
   For the peeling guarantee (2s−1)μ < 1, 100× needs about d ≈ (2s−1)², and in dimension 16384 the exact answer is
   s ≤ 64 (sections 5.3 and 5.4).

## 1. Welch bound

Σ_ij g_ij² = ‖ΦᵀΦ‖² = ‖ΦΦᵀ‖² ≥ Σ_a (ΦΦᵀ)_aa² ≥ (tr ΦΦᵀ)²/d = N²/d, by Cauchy–Schwarz on the diagonal. The left side is
at most N + N(N−1)μ². Rearranging gives μ² ≥ (N−d)/(d(N−1)) (`welch_bound`). For N > d the right side is positive, so
zero coherence forces N ≤ d (`orthogonal_ceiling`).

## 2. Recovery

### 2.1 One step

(Φᵀy)\_i = z_i + Σ_{j≠i} g_ij z_j. Let z_m be the smallest active entry and L = Σ_{i≠m}|z_i|.

* If 2μL < (1−μ)|z_m|, the threshold τ = μ‖z‖₁ isolates the support, for every frame (`oneStep_success`).
* If the cross-talk is aligned (it all opposes z_m and piles up on one inactive coordinate), some threshold works
  **iff** 2μL < (1−μ)|z_m| (`oneStep_iff`). Witness 2 is such a case.
* The drowned range |z_m| ≤ μL lies inside the failing range. There the tail's response is
  sgn(z_m)(|z_m| − μL), so it vanishes or has the wrong sign, and an inactive coordinate is at least as loud
  (`oneStep_drowned`).

A smooth gate t/(1+e^(−t)) is zero only at t = 0, so it leaves a nonzero value wherever there is cross-talk. The hard
threshold returns exactly 0 for |t| ≤ τ (`silu_leaks`).

### 2.2 Peeling is exact in at most s rounds

One round of `peel`, starting from S = ∅:

    r = y − Φ·refit(S, y)          refit(S, y) = (Φ_SᵀΦ_S)⁻¹Φ_Sᵀy on S, 0 elsewhere
    S ← S ∪ {i : |(Φᵀr)_i| is maximal and nonzero}

It reads only Φ and y.

**Theorem** (`Coherent.peel_exact`). If (2s−1)μ < 1, then peel(Φ, Φz, T) = z for every z with at most s nonzero
entries and every T ≥ s, whatever the sizes of the entries.

Proof. Suppose S ⊆ supp z. Then r = Φw with w = z − refit(S, y) supported on supp z. Let M = max|w|, attained at m.

* At m, |(Φᵀr)_m| ≥ M − (s−1)μM. At an inactive j, |(Φᵀr)_j| ≤ sμM. Since (2s−1)μ < 1 the first is larger (if M > 0),
  so every maximiser is active.
* r is orthogonal to the columns in S, so a maximiser is not in S. Each round therefore adds a correct new entry until
  r = 0.
* After s rounds S = supp z or w = 0. The Gram matrix of S is invertible because (s−1)μ < 1, so the refit equals z. ∎

The dynamic range never enters. The condition is sharp at s = 2: with 3μ = 1 the tetrahedron in ℝ³ gives two 2-sparse
vectors with the same y (`uniform_condition_sharp`).

### 2.3 Peeling in order, for strongly decaying entries

Let σ list the support, with t entries already found, and tail_t = Σ_{r≥t}|z_σ(r)|. Put
B_t = 2μ(1+μ)/(1+μ−tμ) · tail_t. If sμ < 1 and for every t

    (1+μ)|z_σ(t)| > B_t      and      (1+μ)|z_σ(t)| > (1−μ)|z_σ(r)| + B_t   for all r > t,

then round t+1 selects exactly σ(t), and s rounds return z (`peel_ordered`). This replaces the false alternative of
item 1. It reaches beyond the uniform condition: on the 3×6 icosahedral frame 3μ ≈ 1.34 > 1, yet (10, 1) is recovered
(`ico_ordered`).

## 3. Operators

### 3.1 Rademacher law

S C_l x = W_l x + Σ_{k≠l} Σ_j W_k(·,j) x_j χ_kj with χ_kj = c_kj c_lj. Flipping the single sign c_kj changes the sign of χ_kj
and of no other χ, so the sum over all 2^(Kn) assignments of χ_p is 0, and of χ_p χ_q is 0 unless p = q. Hence

    E[S C_l x] = W_l x,      E‖S C_l x − W_l x‖² = Σ_{k≠l} Σ_j ‖(W_k)_{·,j}‖² x_j²

(`rademacher_unbiased`, `rademacher_variance`). Summing over inputs with XXᵀ = αI and ‖W_k‖² = E gives signal αE, noise
(K−1)αE and SNR 1/(K−1) (`snr_exact`).

### 3.2 Sparse escape

* **Shared dictionary** (`operator_escape`). W_k = ΦZ_k, each atom belongs to one operator, and at most s atoms are active
  for x. Then S C_l x = Φζ with ζ s-sparse. Peeling returns ζ, and the atoms of operator l give W_l x exactly, for every
  sign choice.
* **S as its own dictionary** (`column_escape`). If the operators have disjoint column supports, the normalised columns
  of S are the atoms. The decoder then uses only S, y and which columns belong to which operator.

### 3.3 Capacity

Write a = (2s−1)².

**Necessary** (`capacity_welch`, `capacity_necessary`). Welch with aμ² < 1 gives N(a − d) < d(a − 1):

    d < a:   N/d < (a−1)/(a−d)            d ≥ a:   Welch puts no limit on N
    N/d ≥ ρ  requires  ρd > (ρ−1)a + 1    N/d ≥ 100  requires  100d > 99(2s−1)² + 1

**Sufficient, explicit** (`explicit_packing`). For a prime p take d = p² coordinates (x, y) and one column per polynomial f
of degree ≤ r over ℤ/p, equal to 1/√p where y = f(x). Two polynomials agree in at most r points, so μ ≤ r/p. Then
N = p^(r+1), N/d = p^(r−1), and s-sparse recovery is exact whenever (2s−1)r < p.

**Sufficient, exponential** (`exponential_packing`). Averaging cosh(μ·correlation) over all ±1/√d matrices gives a frame with
coherence below μ whenever N(N−1) < exp(dμ²/2), so N can be about exp(dμ²/4). With μ = 1/(2s−1) the condition is
N(N−1) < exp(d/(2(2s−1)²)).

**100×.** Necessary: 100d > 99(2s−1)² + 1. Sufficient: d = p² with p ≥ 100 prime and p > 2(2s−1), so
d > 4(2s−1)² (`hundredfold_necessary`, `hundredfold_sufficient`). Section 5.3 closes most of this gap.
Concrete case (`hundredfold_concrete`): p = 101 packs 1,030,301 directions into dimension 10,201, exact for every 25-sparse
vector in at most 25 rounds. At that d and a ratio of 100, the necessary condition rules out s ≥ 52.

## 4. Witnesses

| | Frame | Result |
|---|---|---|
| 1a | 2×3, 120° vectors | μ = 1/2 = Welch; every 1-sparse vector exact (`witness_mercedes`) |
| 1b | 3×6, icosahedron | μ = 1/√5 = Welch; every 1-sparse vector exact (`witness_icosahedron`) |
| 2 | 4×5, regular simplex, μ = 1/4 | z = (10,1,0,0,0) rescued in two rounds (`witness_drowned_tail`) |
| 3 | two 2×2 operators in one 2×2 matrix | exact mean and variance; exact readout (`witness_operator`) |

**Witness 2.** The 2×3 frame cannot be used here: 2-sparse vectors are not unique in it. In the 4×5 simplex the one-step
responses are (9.75, −1.5, −2.75, −2.75, −2.75), so the tail has the wrong sign, is quieter than the silent
coordinates, and no threshold isolates it. Round one selects exactly coordinate 1 with fitted value 9.75, not 10. Round
two adds coordinate 2, and the joint refit makes both values exact: (10, 1, 0, 0, 0).

**Witness 3.** Dense pair W₁ = [1 2; 3 4], W₂ = [5 6; 7 8], x = (1,1): mean (3, 7), variance 174. Sparse pair
W₁ = [7/25 0; 24/25 0], W₂ = [0 10; 0 0]: signal energy 1, variance 100. For each of the 16 sign assignments no threshold on
the raw readout gives W₁x, and two rounds of peeling on the columns of S give it exactly.

## 5. The limits

Sections 1–4 leave four limits. Two are removed or nearly closed, and two are proved to be real.

| Limit | Outcome |
|---|---|
| No noise, exact arithmetic | Removed: stable, and exact again for quantised coefficients |
| Dense operators | Real: no decoder escapes it; the best average loss for linear decoders is 1 − 1/K |
| Factor-4 gap in d for 100× | Reduced to 1% on d = 4^m; exact at d = 16384 |
| No storage gain | Real: any exact linear code needs d ≥ 2s numbers |

### 5.1 Noise and finite precision

Let y = Φz + e with |⟨φ_i, e⟩| ≤ ε. Let the implementation compute the normal equations and the responses with error at
most κ; nothing else is assumed about its arithmetic (`Impl`). Put E = ε + κ and B = 1 − (2s−1)μ > 0. The decoder stops once no
response exceeds τ = (1+μ)E/B.

**Theorem** (`Impl.stable`). After s rounds no wrong atom has been selected, and every coefficient is within 2E/B of z. This needs
no lower bound on the entries of z.

Proof. Let w be the current error, supported on supp z, and M = max|w| at m. Every true response is known up to E, and
responses on the selected set are at most E.

* If m is not selected yet, its response is at least M(1−(s−1)μ) − E, and an inactive one is at most sμM + E. An
  inactive maximiser forces MB ≤ 2E, so its response is at most sμ·2E/B + E = τ, and it is not selected. If m is already
  selected, M(1−(s−1)μ) ≤ E gives the same conclusion.
* When the decoder stops, M(1−(s−1)μ) ≤ τ + E = 2E(1−(s−1)μ)/B, so M ≤ 2E/B. ∎

Consequences:

* Every entry above 2E/B is found. If all are, the error drops to E/(1−(s−1)μ) (`Impl.finds_all`).
* **Zero error returns for quantised coefficients.** If the entries of z are multiples of q and 4E < qB, rounding the output
  gives z exactly (`Impl.grid_exact`). On the 4×5 frame every 2-sparse integer vector of any size survives E < 1/16
  (`witness_noisy`).
* **The bound is optimal up to a factor 2.** For every s and μ < 1/(2s−1) there is a frame (2s vectors in dimension 2s) on which
  every decoder is off by at least ε/B for one of two admissible signals (`noise_lower_bound`).

Sources of ε: rounding y to within Δ gives ε ≤ √d·Δ (`word_noise`). Rounding the frame to within η gives ε ≤ √d·η·‖z‖₁
(`frame_noise`), so loud entries raise the floor under quiet ones, and word length limits the dynamic range. A small dense
part t of the coefficients gives ε ≤ max|t_i| + μ‖t‖₁ (`dense_part_noise`).

### 5.2 Dense operators

S = Σ W_k C_k is a linear code: K·m·n numbers go into m·n. Any linear code into M < Kmn numbers has W ≠ 0 with code 0.

* **No decoder works**, however nonlinear (`dense_no_decoder`). W and −W share a code, so in the worst case the error is at least
  the full energy, the same as answering 0 (`dense_worst_case`).
* **On average** over isotropic operator families, a linear decoder loses at least the fraction 1 − M/(Kmn), because
  ‖I − BA‖² ≥ Kmn − M (`linear_code_limit`, `dense_average_limit`). With M = mn this is 1 − 1/K.
* **That limit is reached**: reading S with the scale 1/K loses exactly 1 − 1/K for every equal-energy family and isotropic
  inputs (`scaled_readout_optimal`). So the random-sign code is already optimal among linear codes with
  linear decoders. For Gaussian weights the best decoder is itself linear, so there no iteration can help either (a standard fact,
  not in the Lean file).

Mostly sparse operators sit in between. For W_k = ΦZ_k + R_k with at most s active atoms, each output coordinate of W_l x is off by at
most 2s(ε+κ)/B + |(R_l x)_a|, where ε is the size of the superposed remainder as seen by the atoms (`dense_remainder`).

### 5.3 Capacity of peeling

Take q = 2^m, the field F with q elements and a nonconstant sign character χ of its addition. The columns

    φ_{a,u,v}(x, y) = χ(a·xy + u·x + v·y)/q,      (x, y) ∈ F²,   (a, u, v) ∈ F³

are q³ unit vectors in dimension d = q². For a ≠ a' the sum over x leaves a single y, so the inner product is ±1/q; for a = a' the
columns are orthogonal. Hence μ ≤ 1/√d and N/d = q (`bent_spec`, `bent_packing`). For q ≥ 100 (`hundredfold_sharp`):

    sufficient:  (2s−1)² < d            necessary:  99(2s−1)² + 1 < 100 d

The two differ by 1%. For d = 16384 no odd 2s−1 falls between them, so a 100× packing exists **iff s ≤ 64** (`hundredfold_exact`).

### 5.4 Capacity of any decoder, and storage

For N ≥ 2s, N unit vectors in ℝ^d from which *some* decoder recovers every s-sparse vector exist **iff d ≥ 2s**, whatever N is
(`capacity_any_decoder`). Upper side: columns (1, t, t², …) are independent in groups of d (Vandermonde). Lower side: 2s columns in fewer
than 2s dimensions are dependent, and splitting the dependence in half gives two s-sparse vectors with the same y.

* **This decoder is not practical.** It is a search, and crowding costs noise tolerance: two atoms with inner product g are confused by every
  decoder at noise energy (1−g)/2 (`noise_confusion`). Peeling pays d ≈ (2s−1)² instead of 2s and gets a fast, stable decoder.
* **Superposition does not save storage beyond sparsity.** An exact linear code uses d ≥ 2s numbers, which is what listing the s active
  (index, value) pairs costs. For operators, one-hot inputs force each column of all Z_k together to have at most s nonzeros, so
  the lists take at most 2sn numbers against mn for S, with m ≥ 2s. What S buys is reading without an index, not a smaller file.
  (The operator count is an argument, not a Lean theorem.)

### 5.5 Still open

* **Real weights.** Whether trained weights split as ΦZ_k + R_k with small s and small R_k is a measurement and has not been made.
  Section 5.2 says what to measure: μ, the largest number of active atoms s, and ε. The guarantee is empty unless (2s−1)μ < 1, and
  useful only if 2s(ε+κ)/B is below the error the model tolerates.
* `dense_no_decoder` covers linear codes, which includes every S = Σ W_k C_k. For continuous nonlinear codes the same follows from the
  Borsuk–Ulam theorem; that step is not in the Lean file.
* The 1% gap for general d = 4^m, and d that are not powers of 4 (there the explicit bound of section 3.3 applies).

## 6. Checking

Checked with Lean 4.37.1 and Mathlib `v4.37.1`. In this folder:

    lake exe cache get
    lake build

Or, from an existing Mathlib checkout (about 30 s once the files are cached, 3–4 GB of memory):

    lake env lean /path/to/superposition-packing/Superposition.lean

Expected: no errors or warnings, and 24 `#print axioms` lines, each listing only `propext`, `Classical.choice` and `Quot.sound`.
`leanchecker`, Lean's separate kernel replay, also accepts the compiled file. The file contains no `sorry`, `admit`, `native_decide`
or custom axiom. `python numeric_check.py` and `python numeric_limits.py` (NumPy) reproduce the numbers in floating point; they
are not part of the proof.
