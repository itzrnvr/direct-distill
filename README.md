# direct-distill

Closed-form mathematical theorems, Lean 4 (Mathlib) formal proofs, and Python numerical checks for
training-free model compression and distillation. Every theorem in the three modules added below
compiles under Lean `4.16.0` / Mathlib `v4.16.0` with zero `sorry`, zero `admit`, zero
`native_decide`, zero custom axioms, and `#print axioms` restricted strictly to
`[propext, Classical.choice, Quot.sound]`.

## Core Modules

| Module | Topic | Problem | Derivation | Lean Proof |
| :--- | :--- | :--- | :--- | :--- |
| `curvature-coupled` | Second-order curvature-coupled error cancellation in composed `C²` maps | [PROBLEM.md](curvature-coupled/PROBLEM.md) | [DERIVATION.md](curvature-coupled/DERIVATION.md) | [CurvComp.lean](curvature-coupled/CurvComp.lean) |
| `depth-collapse` | 2-to-1 functional collapse of composed nonlinear ridge maps and obstruction bounds | [PROBLEM.md](depth-collapse/PROBLEM.md) | [DERIVATION.md](depth-collapse/DERIVATION.md) | [DepthCollapse.lean](depth-collapse/DepthCollapse.lean) |
| `joint-lowrank` | Simultaneous closed-form low-rank decomposition of coupled bilinear-nonlinear operators | [PROBLEM.md](joint-lowrank/PROBLEM.md) | [DERIVATION.md](joint-lowrank/DERIVATION.md) | [JointLowRank.lean](joint-lowrank/JointLowRank.lean) |
| `kronecker-curvature` | Non-separable Kronecker-sum curvature estimation under sample starvation | [PROBLEM.md](kronecker-curvature/PROBLEM.md) | [DERIVATIONS.md](kronecker-curvature/DERIVATIONS.md) | [Curvature.lean](kronecker-curvature/Curvature.lean) |
| `smooth-table` | Decoupled low-rank + `C⁰`/`C¹`-smooth collision-safe local-rule lookup | [PROBLEM.md](smooth-table/PROBLEM.md) | [DERIVATION.md](smooth-table/DERIVATION.md) | [SmoothTable.lean](smooth-table/SmoothTable.lean) |
| `sparse-decomposition` | Exact argmax preservation by a fixed core plus a `k`-sparse nearest-address table: counting barrier, optimal covering radius, factored and multi-stage tables | [PROBLEM.md](sparse-decomposition/PROBLEM.md) | [DERIVATION.md](sparse-decomposition/DERIVATION.md) | [ExactDecomposition.lean](sparse-decomposition/ExactDecomposition.lean) |
| `superposition-packing` | Packing `N ≫ d` directions or `K` operators into one matrix with exact iterative cancellation: Welch bound, `s`-round recovery, noise stability, the dense-operator limit, and exact capacity | [PROBLEM.md](superposition-packing/PROBLEM.md) | [DERIVATION.md](superposition-packing/DERIVATION.md) | [Superposition.lean](superposition-packing/Superposition.lean) |

## Mismatch Fixes for Modern 0.8B SwiGLU / Hybrid Transformers

Applying the five original modules to modern `0.8B` SwiGLU / large-vocabulary architectures
(`d = 1024`, unbounded asymmetric `SiLU`, large `lm_head`, and unseen OOD queries) exposes three
concrete mismatches. The three modules below solve and formally verify each fix without shortcuts:

| Mismatch Fixed | Module | Summary | Files |
| :--- | :--- | :--- | :--- |
| `smooth-table` degree-2 lift `φ₂` blows up to `525,824` dims at `d = 1024` | `projected-quad-address` | Closed-form metric-aligned projection `P* ∈ ℝ^{k × d}` before lifting (`2,144` dims at `k = 64`), exact two-sided sandwich, single-`Q` global optimality, and `d × d` kurtosis-3 recovery (`Σ⁻¹ H Σ⁻¹ = 2 Q`). | [PROBLEM.md](projected-quad-address/PROBLEM.md) · [DERIVATION.md](projected-quad-address/DERIVATION.md) · [ProjectedQuadAddress.lean](projected-quad-address/ProjectedQuadAddress.lean) · [numeric_check.py](projected-quad-address/numeric_check.py) |
| `joint-lowrank` assumes saturating odd `t / √(1 + t²)`, not real `SiLU` | `silu-joint-lowrank` | Exact `Real.exp` `SiLU` calculus (`|silu'| ≤ 11/10`, non-saturation counterexample, quadratic/quartic remainders, unique global min `t*`), closed-form joint + all-scale unit-weighted solver with rank-`≤ r` output refit, and strict-win witness. | [PROBLEM.md](silu-joint-lowrank/PROBLEM.md) · [DERIVATION.md](silu-joint-lowrank/DERIVATION.md) · [SiluJointLowRank.lean](silu-joint-lowrank/SiluJointLowRank.lean) · [numeric_check.py](silu-joint-lowrank/numeric_check.py) |
| `smooth-table` is sample-driven (`no_universal_win`) and `lm_head` dominates compute | `certified-weight-lut` | Data-free, oracle-free exact fallback: computable `SiLU` interval max, orthogonal-projection neuron/tile pruning, algebraic spherical-cone `lm_head` branch-and-bound with exact softmax TV and reverse-KL bounds, and certified two-tier hybrid switch. | [PROBLEM.md](certified-weight-lut/PROBLEM.md) · [DERIVATION.md](certified-weight-lut/DERIVATION.md) · [CertifiedWeightLut.lean](certified-weight-lut/CertifiedWeightLut.lean) · [numeric_check.py](certified-weight-lut/numeric_check.py) |

## Five Formalized Problems (`five-problems`)

One problem statement with five independent parts, one Lean file each, verified with Lean `4.37.1` / Mathlib `v4.37.1`
under the same rules (zero `sorry`, `admit`, `native_decide` or custom axioms). Several claims in the statement are false
as written; [DERIVATION.md](five-problems/DERIVATION.md) lists each one with its proved correction.
Files: [PROBLEM.md](five-problems/PROBLEM.md) · [DERIVATION.md](five-problems/DERIVATION.md).

| Topic | Lean Proof |
| :--- | :--- |
| Decision margins, Fisher pullback metric, and the closed-form optimal depth budget | [P1_MarginBudget.lean](five-problems/P1_MarginBudget.lean) |
| Gauge alignment of gated bilinear maps, shared-basis truncation, and the bit-cost condition | [P2_GaugeFactor.lean](five-problems/P2_GaugeFactor.lean) |
| Gram tail bounds and closed-form bilinear sketches for active-term selection | [P3_BilinearSketch.lean](five-problems/P3_BilinearSketch.lean) |
| Neyman–Pearson optimal escalation gate with a Hoeffding certificate | [P4_SelectiveGate.lean](five-problems/P4_SelectiveGate.lean) |
| Exact distribution-preserving tree coupling under set-union verification cost | [P5_TreeCoupling.lean](five-problems/P5_TreeCoupling.lean) |
