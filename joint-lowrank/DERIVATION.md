# Joint closed-form low-rank compression of H(x) = W(g(Ux) ⊙ Vx)

g(t) = t/√(1+t²), Σ = XXᵀ, xᵢ = column i of X, Y = [H(x₁) … H(x_N)].
‖·‖ is the Frobenius norm. Lean names are in `code`.

## 1. Leading-order tensor

g(0) = 0, g'(0) = 1, and ρ(t) = t − g(t) satisfies |ρ(t)| ≤ |t|³/2 (`abs_rho_le`). So

    H(x) = T(x,x) − W(ρ(Ux) ⊙ Vx),    T(x,y) = W(Ux ⊙ Vy).

T is a third-order tensor (output × input × input). Projecting its three modes with Q, L_U, L_V gives

    Q T(L_U x, L_V y) = (QW)((U L_U)x ⊙ (V L_V)y),

which is again a network of the same form, with the same m hidden units. If each projection has
rank ≤ r, so does each new factor. No condition such as r² ≤ m is needed.

## 2. Solver: four symmetric eigendecompositions (XᵀM_U X, XᵀM_V X, ΦΦᵀ, RΦYᵀ)

For symmetric PSD K = Σ λⱼvⱼvⱼᵀ (λ decreasing), let K⁺ᵣ = Σ_{j≤r, λⱼ≠0} λⱼ⁻¹vⱼvⱼᵀ (`topPinv`) and
Pᵣ(K) = K⁺ᵣK (`topProj`, the projection onto the leading eigenvectors).

    M_U = Uᵀ[(WᵀW) ⊙ (VΣVᵀ)]U          Ũ = U X (XᵀM_U X)⁺ᵣ XᵀM_U
    M_V = Vᵀ[(WᵀW) ⊙ (UΣUᵀ)]V          Ṽ = V X (XᵀM_V X)⁺ᵣ XᵀM_V
    Φ   = g(ŨX) ⊙ (ṼX)                  R = YΦᵀ(ΦΦᵀ)⁺
    W̃   = Pᵣ(RΦYᵀ) R

XᵀM_U X and XᵀM_V X are the Gram matrices of T(X,X) along its two data modes (`unfL_gram`,
`unfR_gram`), so each factor is truncated according to its effect on the *output*, through the other
two. The baseline is the same formula with M_U replaced by UᵀU and M_V by VᵀV: that is the entire
difference. Σ need not be invertible. Nothing is iterated.

## 3. A-priori bound (`joint_bound`)

    √E(Ũ,Ṽ,W̃) ≤ √τ + ‖W‖ ‖UX‖³ ‖VX‖

    τ = Σ_{j>r} λⱼ(XᵀM_U X) + Σ_{j>r} λⱼ(XᵀM_V X) + Σ_{j>r} λⱼ(G_W),
    G_W = W[(UΣUᵀ) ⊙ (VΣVᵀ)]Wᵀ.

Proof. W̃ is optimal for Φ among rank-≤r readouts, so it is no worse than QW with Q = Pᵣ(G_W). Then:
1. Three-mode truncation error on all pairs (xᵢ,xⱼ) splits orthogonally and is ≤ τ
   (`frobSq_three_mode`, `tensor_error`); the ensemble only uses the diagonal pairs i = j.
2. The teacher's and the student's Taylor remainders are each ≤ ½‖W‖‖UX‖³‖VX‖, because
   ŨX = UX·P and ṼX = VX·P' with P, P' projections (`frob_rem_le`).

## 4. When it beats the baseline

For any features Φ, the best rank-≤r readout leaves exactly ‖Y‖² − cap(Φ), where cap(Φ) is the sum of
the r largest eigenvalues of Y Π_Φ Yᵀ and Π_Φ projects onto the row space of Φ
(`refit_error`, `refit_optimal`; the proof goes through Ky Fan and Eckart–Young, both proved here).

* Exact criterion (`joint_lt_iff`):  E_joint < E_seq  ⇔  cap(Φ_seq) < cap(Φ_joint).
* A-priori sufficient condition (`joint_lt_of_bound`):
  √τ + ‖W‖‖UX‖³‖VX‖ < √(‖Y‖² − cap(Φ_seq)).

Both hold against **every** minimiser the sequential method could return (`IsSeqBaseline`), so ties
cannot rescue the baseline.

## 5. Witness (n = m = N = 2, r = 1)

U = V = diag(2,1), W = diag(1/20,1), X = I/10, all invertible. The baseline must keep the first
coordinate, because it is the larger one in U and V, but W almost ignores it. So
E_seq ≥ 1/10100 ≈ 9.90e-5, while the a-priori bound gives E_joint < 1/10100
(numerically 3.85e-6, about 26 times smaller).

# Part II: removing the limits of Part I (`joint_lowrank_strong`)

Part I had three limits: it sometimes lost to the baseline, its bound was only useful for small
activations, and it said nothing about the global optimum.

## 6. Never losing: exact solves for Ṽ (`polish`, `solver`)

With Ũ and W̃ fixed the model is linear in Ṽ. From any student t, do once each, in closed form:

1. Ṽ ← Ṽ(1+D), D the exact least-squares solution (moves the row space);
2. Ṽ ← (1+C)Ṽ, C the exact least-squares solution (moves the column space);
3. W̃ ← exact rank-≤r refit.

Both updates keep rank Ṽ ≤ r and neither can raise the error. With R the residual and G = g(ŨX), each
strictly lowers it iff its gradient is nonzero:

    Ṽᵀ[(W̃ᵀR) ⊙ G]Xᵀ ≠ 0   (`gradRow`)        [(W̃ᵀR) ⊙ G](ṼX)ᵀ ≠ 0   (`gradCol`)

`solver` polishes three starting points (the baseline it must beat, the Part I student, the
unit-weighted student of section 7) and keeps the best. For **every** sequential baseline b:

* E(solver) ≤ E(b), always (`solver_le`);
* E(solver) < E(b) ⇔ gradRow ≠ 0, or gradCol ≠ 0, or a polished joint candidate beats b
  (`solver_lt_iff`).

Some condition is unavoidable: if b is already optimal, nothing can beat it.

## 7. A bound for every activation scale (`unit_bound`)

No Taylor expansion. The gate satisfies (`abs_g_sub_le_sat`)

    |g(a) − g(b)| ≤ min(1, 2/√(1+a²)) · |a − b|.

Let h_k = Σ_l |⟨w_k,w_l⟩| (influence of hidden unit k) and truncate with diagonal metrics:

    Vᵀdiag(d_V)V,  d_V,k = h_k · maxᵢ g((UX)_ki)²                                  → Ṽ
    Uᵀdiag(d_U)U,  d_U,k = h_k · maxᵢ [min(1, 2/√(1+(UX)_ki²)) (ṼX)_ki]²           → Ũ

With τ_U, τ_V the discarded eigenvalues of the two weighted Gram matrices:

    E ≤ floor + (√τ_U + √τ_V)²,        floor = Σ_{j>r} σⱼ(Y)².

The second term is `excess`. It is exactly 0 when rank U, rank V ≤ r, at any scale.

## 8. Against the global optimum

* Every rank-≤r student has E ≥ floor (`floor_le`), so E(solver) ≤ E(optimum) + excess
  (`solver_near_optimal`). E(solver) − floor is a computable optimality gap for any instance.
* If U and V have rank ≤ r, the solver is a global minimiser.
* If N ≤ m and r ≥ 1, the floor is attained in closed form by Ũ = (1,…,m)ᵀaᵀ, Ṽ = (1,…,1)ᵀaᵀ and the
  refit, for any direction a that separates the samples up to sign (`dilStudent_optimal`; such an a
  always exists). Warning: this student fits the ensemble by interpolation. It shows the floor cannot
  be improved in general; it is not a recommendation for unseen data, and `solver` does not use it.

## 9. Witness for every scale (`witness_all_scales`)

Same teacher as section 5, X = s·I. For every s > 0 the bound of section 7 is strictly below every
baseline's error. (The Part I bound fails here for large s.)

## 10. What remains open

* **Global optimum for N > m** with U, V of rank > r: only the additive guarantee above. Best rank-one
  approximation of a 3-way tensor, the leading-order core of this problem, is NP-hard (Hillar & Lim,
  "Most tensor problems are NP-hard", arXiv:0911.1393, Theorem 1.13), so a general closed form is not
  expected. No reduction to this exact problem is proved here.
* **Tightness of `excess`**: finite at every scale but loose. It is a worst-case statement; use the
  exact error, itself closed-form, to judge a given instance.

## 11. Measurements (`numeric_check.py`, floating point, not part of the proof)

m,n,N = 12,8,120, r = 1..4, 80 random teachers per row. "Reference" is the best of three L-BFGS runs, a
local optimiser used only as a yardstick (12 teachers per row).

| unit spread | data scale | Part I wins | solver wins | E/E_seq median | worst | held-out wins | E/reference median (max) |
|---|---|---|---|---|---|---|---|
| 0 | 0.05 | 78/80 | 80/80 | 0.741 | 0.982 | 69/80 | 1.10 (1.26) |
| 0 | 1 | 77/80 | 80/80 | 0.754 | 0.930 | 71/80 | 1.26 (1.60) |
| 0 | 20 | 76/80 | 80/80 | 0.757 | 0.964 | 66/80 | 1.22 (1.99) |
| 1 | 0.05 | 80/80 | 80/80 | 0.184 | 0.879 | 79/80 | 1.08 (1.31) |
| 1 | 1 | 73/80 | 80/80 | 0.253 | 0.902 | 75/80 | 1.27 (2.56) |
| 1 | 20 | 72/80 | 80/80 | 0.324 | 0.979 | 74/80 | 1.29 (7.09) |
| 2 | 0.05 | 80/80 | 80/80 | 0.022 | 0.694 | 78/80 | 1.03 (1.54) |
| 2 | 1 | 72/80 | 80/80 | 0.041 | 0.932 | 74/80 | 1.15 (2.01) |
| 2 | 20 | 68/80 | 80/80 | 0.093 | 0.945 | 74/80 | 1.29 (7.38) |

All-scale bound divided by ‖Y‖², rank-3 teachers plus noise, r = 3 (below 1 is informative):

| noise | scale 0.05 | 1 | 20 | 1e3 | 1e5 |
|---|---|---|---|---|---|
| 0 | 0 | 0 | 0 | 0 | 0 |
| 0.003 | 0.00054 | 0.0024 | 0.15 | 3.5 | 7 |
| 0.03 | 0.066 | 0.22 | 12 | 320 | 450 |

The squared Taylor remainder of Part I is between 1e7 and 1e43 on the same teachers.

## 12. Checking the proof

Compiled with Lean 4.37.1 and Mathlib v4.37.1, from a Mathlib checkout:

    lake env lean JointLowRank.lean

Expected: three `#print axioms` lines, each listing only propext, Classical.choice, Quot.sound.

`leanchecker` (Lean's separate kernel replay) also accepts the compiled file. On this Windows machine
1 of 12 compiles of the final file aborted with "Stack overflow detected" near the end; the other 11
passed, including with a 1 MB thread stack. The cause was not found. If it happens, rerun.
