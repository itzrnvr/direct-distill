# Exact decision-preserving decomposition: fixed core + k-sparse table

    H(x) = G(x) + Σ_j a_j(G(x)) c_j

F_P is the target, G the fixed core, r = F_P − G the residual, e_1..e_V the readout rows, i*(x) the unique best row,
Δ_i(x) = ⟨F_P(x), e_{i*(x)} − e_i⟩ the margins, D_E the largest distance between two rows. Lean names are in `code`; everything
marked with one is proved in `ExactDecomposition.lean`. The three witnesses are combined in `main_theorem`. "The brief" is the problem
statement in [PROBLEM.md](PROBLEM.md).

## 0. Where the brief needed correcting

1. **"At most k" with base |𝒞| is false unless 0 ∈ 𝒞.** One core, one value c = 1, one input and k = 1 already give two
   maps (0 and 1), but the bound gives 1 (`at_most_literal_false`). It is right for exactly k slots, or for at most k when
   0 ∈ 𝒞. In general the base is |𝒞| + 1.
2. **The shared-table bound is true but never sharp.** Entries that no input selects cannot be seen, so the exact count
   is |𝒢| · Σ_S |𝒞|^{|∪_x S_x|}. This is strictly smaller whenever M ≥ 1 and |𝒞| ≥ 2 (`sharedCount_lt`).
3. **On a connected domain the decision is constant.** If F_P is continuous and the maximiser is unique everywhere, then
   i*(x) does not depend on x (`decision_const_of_connected`). This covers [0,1] and [0,1]^B. On a compact connected domain
   one stored vector then suffices for any P (`one_entry_of_connected`). Witnesses 2 and 3 as specified therefore cannot have
   a decision that varies with x. I prove them as specified and add versions on separated intervals where it does vary.
4. **"Depends only on G(x)" does not limit complexity.** If G is injective, the selector can hold the whole decision: V
   entries and one active term suffice for every P (`selector_can_hide_decision`). The restriction with content is
   *nearest-address* lookup, which is what the theorems here use.
5. **Bi-Lipschitz separation is sufficient, not necessary.** A correction computed from G(x) exists iff i* is constant on
   the fibres of G (`nonoracle_iff`). Only the lower bound γ is ever used.
6. **Σ N_b < Π N_b fails at B = 2, N = (2,2)**, where both are 4. That is the only exception (`sum_lt_prod_iff`).
7. **A product's flat covering number can be below Π N_b.** On the 7-cycle, radius-1 balls: 3 per factor, but 7 < 9 for the
   product (`product_cover_can_be_smaller`). For the cube [0,1]^B it is exactly m^B, so the collapse is real there.
8. **The s-sparse patch needs decision-constant cells.** Without them it is false (`sparse_patch_needs_cells`). With them,
   one nonzero coordinate is already enough.

## 1. Part A.1: counting

A map F is encoded by its core g ∈ 𝒢 and, for each x, k values from 𝒞. A fixed decoder rebuilds F from the code, so
different maps have different codes, and there are |𝒢| · (|𝒞|^k)^{|𝒳|} codes:

    |𝒲| ≤ |𝒢| · |𝒞|^{k|𝒳|}                                        (`card_le_of_encoding`, `card_le_slots`)

**Attained** for every 𝒢, 𝒞, k and nonempty 𝒳: let 𝒴 = 𝒢 × 𝒞^k and let the decoder return the code (`card_slots_sharp`).

**Additive form** (`card_le_additive`). If 0 ∈ 𝒞, a sum of at most k entries is a sum of exactly k (pad with 0). So the bound
holds for F = G_g + Σ_{j∈S(x)} c_j with *any* table size M and *any* selector, even one that sees F. Real coefficients a_j must
come from a finite set and are absorbed into 𝒞 as products a_j c_j; with arbitrary real coefficients no counting bound exists.

**Barrier** (`exists_unrepresentable`). If |𝒢| |𝒞|^{k|𝒳|} < |𝒴|^{|𝒳|}, some F is outside the class. Equivalently, exactness on
all of 𝒲 needs k ≥ (log|𝒲| − log|𝒢|) / (|𝒳| log|𝒞|).

**Shared table of size M.** The code is (g, the active sets S_x, the table on U = ∪_x S_x), because F depends on nothing else:

    |𝒲| ≤ |𝒢| · Σ_{S : 𝒳 → {≤k-subsets of [M]}} |𝒞|^{|∪_x S_x|}        (`card_le_shared`), attained (`card_shared_sharp`)
        ≤ |𝒢| · |𝒞|^M · C(M, ≤k)^{|𝒳|}                                  (`card_le_shared_brief`)

using |U| ≤ M. The term with every S_x empty contributes 1 < |𝒞|^M, so the second step is strict.

## 2. Part A.2: one active entry through a separated core

**Table error** (`table_error`). Let j = j*(G(x)), so ‖G(x) − G(p_j)‖ ≤ ε_G. Then

    γ‖x − p_j‖ ≤ ‖G(x) − G(p_j)‖ ≤ ε_G,   hence   ‖r(x) − r(p_j)‖ ≤ L_r ε_G / γ.

**Decision** (`one_sparse_pointwise`). H(x) = F(x) − (r(x) − r(p_j)), so by Cauchy–Schwarz

    ⟨H(x), e_{i*} − e_i⟩ ≥ Δ_i(x) − (L_r/γ) ε_G ‖e_{i*} − e_i‖.

This is positive when ε_G < (γ/L_r) Δ_i(x)/‖e_{i*} − e_i‖. Three forms follow:

* per point: only the margins *at x* matter; other points may have small margins;
* infimum: ε_G < (γ/L_r) inf_{x,i} Δ_i(x)/‖e_{i*} − e_i‖ (`one_sparse_exact_inf`). A unique maximiser forces e_{i*} ≠ e_i,
  so no denominator is 0;
* uniform: ε_G < γΔ₀/(L_r D_E) (`one_sparse_exact`; `partA2_euclidean` states it for ℝ^d with a matrix readout).

P enters only through L_r/γ and Δ₀. On a compact domain with these fixed, one finite set of centres works for every P at once
(`exists_table_uniform_in_P`).

**The exact threshold.** The uniform condition is optimal for L_r ≤ γ but not for L_r > γ. The sharp one is

    ε_G < γ Δ₀ / (min(L_r, (γ+L_r)/2) · D_E)                         (`one_sparse_exact_improved`)

*Why, for L_r ≥ γ.* If i*(x) ≠ i*(p_j), adding the two margins gives 2Δ₀ ≤ ‖F(x) − F(p_j)‖ D_E ≤ (1 + L_r/γ) ε_G D_E, which the
condition forbids. So x and p_j share the decision (`decision_const_of_close`). Then H(x) = F(p_j) + (G(x) − G(p_j)) has margin
at least Δ₀ − ε_G D_E > 0, since (γ+L_r)/2 ≥ γ.

*Optimality* (`threshold_optimal`). For all γ, L_r, Δ₀, D_E > 0 there is a two-point example with one centre where every
hypothesis holds with ε_G equal to the threshold and the decision is lost.

**Consequence.** For L_r ≥ γ, whenever the brief's condition holds, every point has the same decision as its nearest centre. The table
is then a nearest-centre lookup of the decision, and the core contributes the address, not the answer.

## 3. Part B.1: factored tables

Let r(x) = Σ_b r_b(x_b) and let the core value G(x) reveal each address g_b(x_b). Store the B tables r_b(p_{b,i}) and use

    H(x) = G(x) + Σ_b r_b(p_{b, j_b}),   j_b = nearest address to g_b(x_b).

Exactly B entries are active (`factoredSel_support`) out of Σ_b N_b stored (`card_tableIdx`). The table error lemma for each factor and the
triangle inequality give ‖F(x) − H(x)‖ ≤ Σ_b (L_b/γ_b) ε_b, so

    Σ_b (L_b/γ_b) ε_b < Δ₀/D_E   implies exact decisions on all of ℳ       (`factored_exact`; per coordinate: `factored_pointwise`)

**Size.** With N_b ≤ (C/ε)^{d₀/B}, the total is at most B (C/ε)^{d₀/B} instead of (C/ε)^{d₀}. For integers, a + P ≤ aP when a, P ≥ 2, with
equality only at a = P = 2; induction gives Σ N_b < Π N_b except at N = (2,2) (`sum_lt_prod_iff`).

**The flat side is not a straw man on the cube.** The points with coordinates i/(m−1) are more than 1/m apart in sup-distance, so
no ball of radius 1/(2m) contains two of them. Every flat cover of [0,1]^B at that radius has at least m^B centres
(`cube_cover_lower`), and the grid attains it (`cube_cover_attained`). This is a bound on covers at that resolution. It is not a lower
bound on every flat table that preserves decisions (see correction 3).

## 4. Part B.2: B stages

Let Φ_b = g_b + r_b, h_{b+1} = Φ_b(h_b), and ĥ_{b+1} = g_b(ĥ_b) + r_b(p_{b,j_b}), with j_b computed from g_b(ĥ_b). Split

    ĥ_{b+1} − h_{b+1} = [Φ_b(ĥ_b) − Φ_b(h_b)] + [r_b(p_{b,j_b}) − r_b(ĥ_b)].

If Φ_b is K_b-Lipschitz and the last bracket is at most η_b, then δ_{b+1} ≤ K_b δ_b + η_b with δ_0 = 0, so

    ‖ĥ_B − h_B‖ ≤ Σ_{b<B} η_b Π_{b<c<B} K_c                              (`stage_error`, `budget_closed`)

and decisions are exact when, with η_b = (L_b/γ_b) ε_b,

    Σ_{b<B} (L_b/γ_b) ε_b Π_{c>b} K_c < min_{i≠i*} Δ_i(x)/‖e_{i*} − e_i‖      (`stages_exact`)

for which Δ₀/D_E on the right is sufficient. One entry is active per stage, B in total (`stages_support`).

* **The hybrid leaves the exact orbit.** So the Lipschitz bounds and the covering must hold on a tube around h_b(ℳ) of radius
  δ_b, not just on h_b(ℳ). The radius is the bound itself, so the induction closes.
* **Second reading** (`stage_error_core`). If only g_b is K_b-Lipschitz, the same bound holds provided η_b bounds
  ‖r_b(p_{b,j_b}) − r_b(h_b)‖, i.e. the table is compared with the residual at the *exact* state.
* **It cannot be improved** from K_b and η_b alone: some stages attain it, and with margin equal to the bound the decision is
  lost (`stage_bound_optimal`).
* **Adjoint form.** The error is *exactly* the sum of the local errors carried through the remaining exact stages
  (`error_telescope`). This gives an iff criterion per competitor (`stages_iff`) and the condition Σ_b Λ_{b,i} η_b < Δ_i(x)
  (`stages_adjoint`). Here Λ_{b,i} bounds how strongly an error at stage b moves the single number ⟨h_B, e_{i*} − e_i⟩, which can
  be far less than Π K_c · ‖e_{i*} − e_i‖.

## 5. Part B.3: sparse patches in readout space

Assume i*(x) = i*(p_j) for every x in cell j, i*(x) is among the top s+1 core logits, and ‖G‖ ≤ R. Store

    u_j = 0 if s = 0,      u_j = (R·D_E + 1) · (unit vector at i*(p_j)) if s ≥ 1.

For s = 0 the core is already right. For s ≥ 1 no logit gap exceeds R·D_E, so the boosted coordinate wins. The patch has at most
min(s, 1) ≤ s nonzero coordinates (`sparse_patch`).

The cell assumption holds when (γ + L_r) ε_G D_E < 2γΔ₀ (`sparse_patch_covered`). For L_r ≥ γ this follows from the A.2 condition.

*It cannot be dropped* (`sparse_patch_needs_cells`). Take core logits (5,6,0) with target 0 and (0,5,6) with target 1 in one cell. The
target is in the top 2 both times and the dense vector (2,0,−2) fixes both, but no vector with one nonzero coordinate does.

## 6. The witnesses

**1** (`witness1`). 𝒳 = Fin 3, 𝒴 = ℤ/7, two cores, 𝒞 = {0,1}, k = 2: 2·2⁶ = 128 < 343 = 7³. Some F differs from every
G(x) + Σ_{j∈S(G(x))} c_j, for every table size M.

**2** (`witness2`). Core G(x) = (4x−2, x), with 4|x−y| ≤ ‖G(x)−G(y)‖ ≤ 5|x−y|. Readout [[1,1],[−1,1]]. The target is a genuine
depth-P residual composition:

    h_0 = (1+x, x),   h_{l+1} = h_l + f_l(h_l),   f_l(h) = −2h + 2^{−(l+2)} (sin h₀, cos h₀),   F_P(x) = h_P.

* The nonlinearity is 1-Lipschitz, so F_P has Lipschitz constant at most 2·‖h_0‖_Lip for every P (`wDeep_lip`).
* The deciding coordinate is (−1)^P · amp_P with amp_P strictly decreasing in P and above 1/2. So the F_P are pairwise
  different at every x, the margin is at least 1, and the decision alternates with P.
* Constants: L_r = 8, γ = 4, D_E = 2, Δ₀ = 1, so ε_G must be below 1/4. The midpoint grid gives 5/(2M), which works for M ≥ 11.

For every M ≥ 11, P and x ∈ [0,1] the decision is exact with one active entry. The core alone is wrong somewhere for every P, and no
single centre works for all P.

**2, varying** (`witness2_varying`). Same core, layers and grid, started from h_0 = G(x), on [0,1/4] ∪ [3/4,1], for M ≥ 19. The decision
depends on both x and P. For odd P, *no* single stored vector of any kind works.

**3** (`witness3`). For all B ≥ 2, m ≥ 3 on [0,1]^B: F(x) = (mean(1 + x_b²/4), x), G(x) = (mean(x_b − 1/2), x). It uses B·m entries with
B active, and is exact on the whole cube. A flat cover at the same radius needs m^B > B·m centres.

**3, varying** (`witness3_varying`). Majority vote of B factors on ([0,1/4] ∪ [3/4,1])^B, for m > 5B. Every factor takes part in the
decision, and the core alone is wrong when all votes agree.

## 7. What is not claimed

* Nothing here says that a real network has a bounded L_r/γ, a uniform margin, or a separable residual. These are hypotheses. Where the
  decision changes along a connected path the margin reaches 0, so a uniform Δ₀ cannot hold on the whole path; the per-point form
  covers only the points with enough margin.
* M is finite and independent of P but can be large: it is the covering number of G(ℳ) at radius ε_G.
* `stages_exact` is a general theorem; no concrete multi-stage witness was requested or built.

## 8. Checking

Compiled with Lean 4.37.1 and Mathlib v4.37.1 (commit 58f6e1ab). From a Mathlib checkout (about 20 s, needs about 4 GB of free memory):

    lake env lean /path/to/sparse-decomposition/ExactDecomposition.lean

Expected: no errors or warnings, and 43 `#print axioms` lines, each listing only propext, Classical.choice, Quot.sound. The file
contains no `sorry`, `admit`, `native_decide` or custom axiom. `leanchecker`, Lean's separate kernel replay, also accepts the
compiled file (about 40 s; run it alone, since it needs about 5 GB of free memory).
