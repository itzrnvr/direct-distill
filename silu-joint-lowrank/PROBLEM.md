# Problem: Closed-Form Joint Low-Rank Compression for Real SwiGLU (`SiLU`) Blocks (`silu-joint-lowrank`)

`joint-lowrank` proved closed-form joint low-rank compression for `H(x) = W (g(U x) ⊙ V x)` using
the saturating odd gate `g(t) = t / √(1 + t²)`. Modern Transformer SwiGLU layers instead use the
unbounded, asymmetric gate:

    silu(t) = t / (1 + exp(-t))

which violates both `g(t) = t + O(t³)` (its linear term is `t / 2` with a nonzero quadratic term
`+ t² / 4`) and the global saturation bound `|g(a) - g(b)| ≤ (2 / √(1 + a²)) |a - b|`.

## Requirements & Hard Anti-Shortcut Constraints

1. **Exact real `SiLU` calculus (no proxy / no linearization):** Formalize `silu` using Mathlib's
   `Real.exp`, proving:
   - exact derivative `siluDeriv` and reflection symmetry `siluDeriv (-t) = 1 - siluDeriv t`;
   - sharp global bound `∀ t, |siluDeriv t| ≤ 11 / 10` and global Lipschitz bound
     `∀ a b, |silu a - silu b| ≤ (11 / 10) |a - b|`;
   - global quadratic and quartic remainders `|silu t - t / 2| ≤ t² / 4` and
     `|silu t - (t / 2 + t² / 4)| ≤ t⁴ / 48`;
   - unique global minimum `t* ∈ (-13/10, -12/10)` solving `t* + 1 + exp t* = 0`,
     `silu t* = t* + 1 > -28/100`, `StrictAntiOn silu (Iic t*)`, `StrictMonoOn silu (Ici t*)`;
   - explicit counterexample proving `(2 / √(1 + a²)) |a - b| < |silu a - silu b|` for some `a, b`.
2. **Closed-form SwiGLU joint solver + all-scale bound (no iteration):**
   - Leading-order bilinear tensor `(1/2) W (U x ⊙ V x)` with exact global quadratic remainder bound
     `‖H - (1/2) W(UX ⊙ VX)‖_F² ≤ (1/16) ‖W‖_F² ‖UX‖_F⁴ ‖VX‖_F²`.
   - Closed-form `jointStudent`, `unitStudent` (using global Lipschitz `11 / 10`, valid at every
     activation scale without Taylor small-radius blowup), and `solver` with explicit proofs of
     `Matrix.rank Ũ ≤ r`, `Matrix.rank Ṽ ≤ r`, `Matrix.rank W̃ ≤ r`,
     `swigluLoss (solver) ≤ swigluLoss (seqStudent)`, and exact strict-win characterization.
   - All-scale perturbation bound `silu_perturbation_bound` via global Lipschitz `11 / 10`.
3. **Non-degenerate witness (`n = m = N = 2, r = 1`):** Invertible `U = V = diag(2, 1)`,
   `W = diag(1/20, 1)`, `X = (1/10) I` with real `SiLU`, proving strict rank-`≤ 1` improvement over
   the coordinate-0 sequential truncation.
4. **Hard proof constraints:** Concrete Mathlib `Real.exp`, `Matrix`, `Matrix.rank`, `Hadamard`;
   zero iterative solvers; fixed matrices independent of `x_i`; zero `sorry`/`admit`/`native_decide`/
   custom axioms; verified via `#print axioms`.
