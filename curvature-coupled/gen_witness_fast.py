from fractions import Fraction
import math

D = 10**15  # 8.81x margin! Pure 15-digit ints -> 0.002s per norm_num on ℤ!
S = 10**17

def zfloor(f: Fraction) -> int:
    return math.floor(f * D)

def zceil(f: Fraction) -> int:
    return math.ceil(f * D)

def z_sqrt_lo(a_lo: int) -> int:
    assert a_lo >= 0
    return math.isqrt(a_lo * D)

def z_sqrt_hi(a_hi: int) -> int:
    assert a_hi >= 0
    r = math.isqrt(a_hi * D)
    return r if r * r == a_hi * D else r + 1

def q_str(f: Fraction) -> str:
    return f"({f.numerator} : ℝ)" if f.denominator == 1 else f"({f.numerator} / {f.denominator} : ℝ)"

def mat_str(M):
    return f"!![{q_str(M[0][0])}, {q_str(M[0][1])}; {q_str(M[1][0])}, {q_str(M[1][1])}]"

def vec_str(v):
    return f"![{q_str(v[0])}, {q_str(v[1])}]"

def psi(t): return (t*t)/(1+t*t)
def d1(t): return (2*t)/((1+t*t)**2)
def d2(t): return (2*(1-3*t*t))/((1+t*t)**3)

A1 = [[Fraction(1), Fraction(0)], [Fraction(1, 2), Fraction(1, 50)]]
A1t = [[Fraction(1), Fraction(0)], [Fraction(1, 2), Fraction(0)]]
A2 = [[Fraction(1), Fraction(1)], [Fraction(1), Fraction(-1)]]
b2 = [Fraction(4, 5), Fraction(1)]
xs = [[Fraction(1), Fraction(1)], [Fraction(2), Fraction(-1)], [Fraction(3), Fraction(1)]]
N = 3

ys = [[psi(sum(A1[r][c]*x[c] for c in range(2))) for r in range(2)] for x in xs]
yts = [[psi(sum(A1t[r][c]*x[c] for c in range(2))) for r in range(2)] for x in xs]
us = [[sum(A2[r][c]*ys[i][c] for c in range(2)) + b2[r] for r in range(2)] for i in range(N)]
ytm = [sum(yts[i][k] for i in range(N))/N for k in range(2)]
um = [sum(us[i][k] for i in range(N))/N for k in range(2)]
ytc = [[yts[i][k] - ytm[k] for k in range(2)] for i in range(N)]
uc = [[us[i][k] - um[k] for k in range(2)] for i in range(N)]
Sig = [[sum(ytc[i][r]*ytc[i][c] for i in range(N))/N for c in range(2)] for r in range(2)]
detS = Sig[0][0]*Sig[1][1] - Sig[0][1]*Sig[1][0]
trS = Sig[0][0] + Sig[1][1]
cov_uyt = [[sum(uc[i][r]*ytc[i][c] for i in range(N))/N for c in range(2)] for r in range(2)]

# Pure integer fixed-point interval emitter: `lo / D ≤ x ≤ hi / D`
def zi_check(expr: str) -> str:
    return "by norm_num"

# Even faster: prove pure ℤ inequalities via `by omega`? No, nonlinear mul needs `norm_num` (which is instant on ℤ!).
lines = []
cnt = [0]

def emit(expr: str, lo: int, hi: int, proof: str):
    assert lo <= hi, f"bad interval for {expr}: {lo} > {hi}"
    nm = f"iv{cnt[0]}"
    cnt[0] += 1
    lines.append(f"private theorem {nm} : QIv ({expr}) ({lo}) ({hi}) :=\n  {proof}")
    return (nm, lo, hi)

def q_eq(expr: str, f: Fraction, rw: str):
    lo, hi = zfloor(f), zceil(f)
    return emit(expr, lo, hi, f"by {rw}; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := {f.numerator}) (den := {f.denominator}) (lo := {lo}) (hi := {hi}) (by norm_num) (by norm_num) (by norm_num)")

def q_add(expr: str, a, b):
    na, a1, a2 = a; nb, b1, b2 = b
    return emit(expr, a1 + b1, a2 + b2, f"qadd {na} {nb}")

def q_sub(expr: str, a, b):
    na, a1, a2 = a; nb, b1, b2 = b
    return emit(expr, a1 - b2, a2 - b1, f"qsub {na} {nb}")

def q_neg(expr: str, a):
    na, a1, a2 = a
    return emit(expr, -a2, -a1, f"qneg {na}")

def q_mul(expr: str, a, b):
    na, a1, a2 = a; nb, b1, b2 = b
    ps = [a1*b1, a1*b2, a2*b1, a2*b2]
    lo = min(ps) // D
    hi = -((-max(ps)) // D)
    assert lo * D <= min(ps) and max(ps) <= hi * D
    if a1 >= 0 and b1 >= 0:
        return emit(expr, lo, hi, f"qmul_pp {na} {nb} (by norm_num) (by norm_num) (by norm_num) (by norm_num)")
    if a1 >= 0 and b2 <= 0:
        return emit(expr, lo, hi, f"qmul_pn {na} {nb} (by norm_num) (by norm_num) (by norm_num) (by norm_num)")
    if a2 <= 0 and b1 >= 0:
        return emit(expr, lo, hi, f"qmul_np {na} {nb} (by norm_num) (by norm_num) (by norm_num) (by norm_num)")
    if a2 <= 0 and b2 <= 0:
        return emit(expr, lo, hi, f"qmul_nn {na} {nb} (by norm_num) (by norm_num) (by norm_num) (by norm_num)")
    return emit(expr, lo, hi, f"qmul_gen {na} {nb} (by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num) (by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num)")

def q_sq(expr: str, a):
    na, a1, a2 = a
    if a1 >= 0:
        lo = (a1*a1) // D
        hi = -((-(a2*a2)) // D)
        return emit(expr, lo, hi, f"qsq_pos {na} (by norm_num) (by norm_num) (by norm_num)")
    if a2 <= 0:
        lo = (a2*a2) // D
        hi = -((-(a1*a1)) // D)
        return emit(expr, lo, hi, f"qsq_neg {na} (by norm_num) (by norm_num) (by norm_num)")
    mx = max(a1*a1, a2*a2)
    hi = -((-mx) // D)
    return emit(expr, 0, hi, f"qsq_mix {na} (by norm_num) (by norm_num) (by norm_num)")

def q_abs(expr: str, a):
    na, a1, a2 = a
    if a1 >= 0:
        return emit(expr, a1, a2, f"qabs_pos {na} (by norm_num)")
    if a2 <= 0:
        return emit(expr, -a2, -a1, f"qabs_neg {na} (by norm_num)")
    return emit(expr, 0, max(-a1, a2), f"qabs_mix {na} (by norm_num) (by norm_num)")

def q_div_pos(expr: str, a, b):
    na, a1, a2 = a; nb, b1, b2 = b
    assert b1 > 0
    qs = [Fraction(a1*D, b1), Fraction(a1*D, b2), Fraction(a2*D, b1), Fraction(a2*D, b2)]
    lo = math.floor(min(qs))
    hi = math.ceil(max(qs))
    assert lo*b2 <= a1*D and lo*b1 <= a1*D and a2*D <= hi*b2 and a2*D <= hi*b1
    return emit(expr, lo, hi, f"qdiv_pos {na} {nb} (by norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)")

def q_sqrt(expr: str, a):
    na, a1, a2 = a
    assert a1 >= 0
    lo = z_sqrt_lo(a1)
    hi = z_sqrt_hi(a2)
    assert lo*lo <= a1*D and a2*D <= hi*hi
    return emit(expr, lo, hi, f"qsqrt {na} (by norm_num) (by norm_num) (by norm_num) (by norm_num)")

def q_scale(expr: str, c: Fraction, a):
    na, a1, a2 = a
    p, q = c.numerator, c.denominator
    assert q > 0
    if p >= 0:
        lo = (p * a1) // q
        hi = -((-(p * a2)) // q)
        return emit(expr, lo, hi, f"by simpa only [Int.cast_ofNat, Int.cast_one] using qscale_pos {na} (p := {p}) (q := {q}) (by norm_num) (by norm_num) (by norm_num) (by norm_num)")
    else:
        lo = (p * a2) // q
        hi = -((-(p * a1)) // q)
        return emit(expr, lo, hi, f"by simpa only [Int.cast_neg, Int.cast_ofNat, Int.cast_one] using qscale_neg {na} (p := {p}) (q := {q}) (by norm_num) (by norm_num) (by norm_num) (by norm_num)")

def q_cast(expr: str, a, rw: str):
    na, lo, hi = a
    return emit(expr, lo, hi, f"by {rw}; exact {na}")

header = f"""import CurvComp

/-!
# Concrete Finite Witness (`n = 2, r = 1, N = 3`)

Instantiates `CurvComp.closedFormCurvUpdate2_dominates` on:
- `ψ₁(t) = ψ₂(t) = t² / (1 + t²)` (`C^∞`, `|ψ₂''(u_{{i,k}})| ≥ 1/10` everywhere on the ensemble)
- `A₁ = [[1, 0], [1/2, 1/50]]` (`rank = 2`), `Ã₁ = [[1, 0], [1/2, 0]]` (`rank = 1`)
- `A₂ = [[1, 1], [1, -1]]` (`rank = 2`), `b₂ = [4/5, 1]`
- `x = [[1, 1], [2, -1], [3, 1]]` (`N = 3`)

Uses fixed-point `ℤ` enclosures `QIv x lo hi ↔ lo / 10^15 ≤ x ≤ hi / 10^15`
with pure Lean kernel proofs (zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms).
-/

noncomputable section

namespace CurvComp.Witness

open scoped BigOperators Matrix
open Matrix Finset CurvComp

private abbrev QDen : ℤ := {D}
private abbrev QDr : ℝ := ((QDen : ℤ) : ℝ)
private lemma QDr_pos : (0 : ℝ) < QDr := by unfold QDr QDen; norm_num

/-- Fixed-point certified enclosure `(lo : ℝ) / 10^15 ≤ x ≤ (hi : ℝ) / 10^15`. -/
private def QIv (x : ℝ) (lo hi : ℤ) : Prop :=
  ((lo : ℝ) / QDr) ≤ x ∧ x ≤ ((hi : ℝ) / QDr)

private lemma qpt {{num den lo hi : ℤ}} (hden : (0 : ℤ) < den)
    (h1 : lo * den ≤ num * QDen) (h2 : num * QDen ≤ hi * den) :
    QIv ((num : ℝ) / (den : ℝ)) lo hi := by
  have hdenr : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hr1 : (lo : ℝ) * (den : ℝ) ≤ (num : ℝ) * QDr := by exact_mod_cast h1
  have hr2 : (num : ℝ) * QDr ≤ (hi : ℝ) * (den : ℝ) := by exact_mod_cast h2
  constructor
  · rw [div_le_div_iff₀ QDr_pos hdenr]; exact hr1
  · rw [div_le_div_iff₀ hdenr QDr_pos]; exact hr2

private lemma qadd {{x y : ℝ}} {{a1 a2 b1 b2 : ℤ}} (ha : QIv x a1 a2) (hb : QIv y b1 b2) :
    QIv (x + y) (a1 + b1) (a2 + b2) := by
  constructor
  · push_cast; rw [add_div]; exact add_le_add ha.1 hb.1
  · push_cast; rw [add_div]; exact add_le_add ha.2 hb.2

private lemma qsub {{x y : ℝ}} {{a1 a2 b1 b2 : ℤ}} (ha : QIv x a1 a2) (hb : QIv y b1 b2) :
    QIv (x - y) (a1 - b2) (a2 - b1) := by
  constructor
  · push_cast; rw [sub_div]; exact sub_le_sub ha.1 hb.2
  · push_cast; rw [sub_div]; exact sub_le_sub ha.2 hb.1

private lemma qneg {{x : ℝ}} {{a1 a2 : ℤ}} (ha : QIv x a1 a2) : QIv (-x) (-a2) (-a1) := by
  constructor
  · push_cast; rw [neg_div]; exact neg_le_neg ha.2
  · push_cast; rw [neg_div]; exact neg_le_neg ha.1

private lemma qmul_gen {{x y : ℝ}} {{a1 a2 b1 b2 l h : ℤ}}
    (ha : QIv x a1 a2) (hb : QIv y b1 b2)
    (hl : l * QDen ≤ a1 * b1 ∧ l * QDen ≤ a1 * b2 ∧ l * QDen ≤ a2 * b1 ∧ l * QDen ≤ a2 * b2)
    (hh : a1 * b1 ≤ h * QDen ∧ a1 * b2 ≤ h * QDen ∧ a2 * b1 ≤ h * QDen ∧ a2 * b2 ≤ h * QDen) :
    QIv (x * y) l h := by
  have hd : 0 < QDr := QDr_pos
  have hd2 : 0 < QDr * QDr := mul_pos hd hd
  have hcast : ∀ u v : ℤ, (u : ℝ) / QDr * ((v : ℝ) / QDr) = ((u * v : ℤ) : ℝ) / (QDr * QDr) :=
    fun u v => by push_cast; ring
  have hle_div : ∀ u w : ℤ, u ≤ w * QDen → ((u : ℝ) / (QDr * QDr)) ≤ (w : ℝ) / QDr := by
    intro u w hu
    rw [div_le_div_iff₀ hd2 hd]
    have : (u : ℝ) ≤ (w : ℝ) * QDr := by exact_mod_cast hu
    nlinarith
  have hdiv_le : ∀ w u : ℤ, w * QDen ≤ u → (w : ℝ) / QDr ≤ ((u : ℝ) / (QDr * QDr)) := by
    intro w u hu
    rw [div_le_div_iff₀ hd hd2]
    have : (w : ℝ) * QDr ≤ (u : ℝ) := by exact_mod_cast hu
    nlinarith
  let hm := Ival.mul_w ⟨a1 / QDr, a2 / QDr, ha.1, ha.2⟩ ⟨b1 / QDr, b2 / QDr, hb.1, hb.2⟩ (l / QDr) (h / QDr)
    ⟨by rw [hcast]; exact hdiv_le l _ hl.1, by rw [hcast]; exact hdiv_le l _ hl.2.1,
     by rw [hcast]; exact hdiv_le l _ hl.2.2.1, by rw [hcast]; exact hdiv_le l _ hl.2.2.2⟩
    ⟨by rw [hcast]; exact hle_div _ h hh.1, by rw [hcast]; exact hle_div _ h hh.2.1,
     by rw [hcast]; exact hle_div _ h hh.2.2.1, by rw [hcast]; exact hle_div _ h hh.2.2.2⟩
  exact ⟨hm.hlo, hm.hhi⟩

private lemma qmul_pp {{x y : ℝ}} {{a1 a2 b1 b2 l h : ℤ}}
    (ha : QIv x a1 a2) (hb : QIv y b1 b2) (ha0 : 0 ≤ a1) (hb0 : 0 ≤ b1)
    (hl : l * QDen ≤ a1 * b1) (hh : a2 * b2 ≤ h * QDen) : QIv (x * y) l h := by
  have h1 : a1 ≤ a2 := by
    have : (a1 : ℝ) / QDr ≤ (a2 : ℝ) / QDr := ha.1.trans ha.2
    rw [div_le_div_iff_of_pos_right QDr_pos] at this; exact_mod_cast this
  have h2 : b1 ≤ b2 := by
    have : (b1 : ℝ) / QDr ≤ (b2 : ℝ) / QDr := hb.1.trans hb.2
    rw [div_le_div_iff_of_pos_right QDr_pos] at this; exact_mod_cast this
  have h12 : a1 * b1 ≤ a1 * b2 := mul_le_mul_of_nonneg_left h2 ha0
  have h21 : a1 * b1 ≤ a2 * b1 := mul_le_mul_of_nonneg_right h1 hb0
  have h22 : a1 * b2 ≤ a2 * b2 := mul_le_mul_of_nonneg_right h1 (hb0.trans h2)
  have h23 : a2 * b1 ≤ a2 * b2 := mul_le_mul_of_nonneg_left h2 (ha0.trans h1)
  exact qmul_gen ha hb ⟨hl, hl.trans h12, hl.trans h21, hl.trans (h12.trans h22)⟩
    ⟨(h12.trans h22).trans hh, h22.trans hh, h23.trans hh, hh⟩

private lemma qmul_nn {{x y : ℝ}} {{a1 a2 b1 b2 l h : ℤ}}
    (ha : QIv x a1 a2) (hb : QIv y b1 b2) (ha0 : a2 ≤ 0) (hb0 : b2 ≤ 0)
    (hl : l * QDen ≤ a2 * b2) (hh : a1 * b1 ≤ h * QDen) : QIv (x * y) l h := by
  have hl' : l * QDen ≤ (-a2) * (-b2) := by rwa [neg_mul_neg]
  have hh' : (-a1) * (-b1) ≤ h * QDen := by rwa [neg_mul_neg]
  have := qmul_pp (qneg ha) (qneg hb) (by omega) (by omega) hl' hh'
  simpa only [neg_mul_neg] using this

private lemma qmul_pn {{x y : ℝ}} {{a1 a2 b1 b2 l h : ℤ}}
    (ha : QIv x a1 a2) (hb : QIv y b1 b2) (ha0 : 0 ≤ a1) (hb0 : b2 ≤ 0)
    (hl : (-h) * QDen ≤ a1 * (-b2)) (hh : a2 * (-b1) ≤ (-l) * QDen) : QIv (x * y) l h := by
  have := qneg (qmul_pp ha (qneg hb) ha0 (by omega) hl hh)
  simpa only [mul_neg, neg_neg] using this

private lemma qmul_np {{x y : ℝ}} {{a1 a2 b1 b2 l h : ℤ}}
    (ha : QIv x a1 a2) (hb : QIv y b1 b2) (ha0 : a2 ≤ 0) (hb0 : 0 ≤ b1)
    (hl : (-h) * QDen ≤ (-a2) * b1) (hh : (-a1) * b2 ≤ (-l) * QDen) : QIv (x * y) l h := by
  have := qneg (qmul_pp (qneg ha) hb (by omega) hb0 hl hh)
  simpa only [neg_mul, neg_neg] using this

private lemma qsq_pos {{x : ℝ}} {{a1 a2 l h : ℤ}}
    (ha : QIv x a1 a2) (ha0 : 0 ≤ a1) (hl : l * QDen ≤ a1 * a1) (hh : a2 * a2 ≤ h * QDen) :
    QIv (x ^ 2) l h := by
  simpa only [sq] using qmul_pp ha ha ha0 ha0 hl hh

private lemma qsq_neg {{x : ℝ}} {{a1 a2 l h : ℤ}}
    (ha : QIv x a1 a2) (ha0 : a2 ≤ 0) (hl : l * QDen ≤ a2 * a2) (hh : a1 * a1 ≤ h * QDen) :
    QIv (x ^ 2) l h := by
  simpa only [sq] using qmul_nn ha ha ha0 ha0 hl hh

private lemma qsq_mix {{x : ℝ}} {{a1 a2 l h : ℤ}}
    (ha : QIv x a1 a2) (hl : l ≤ 0) (h1 : a1 * a1 ≤ h * QDen) (h2 : a2 * a2 ≤ h * QDen) :
    QIv (x ^ 2) l h := by
  have hd : 0 < QDr := QDr_pos
  have hd2 : 0 < QDr * QDr := mul_pos hd hd
  have hsq_le : ∀ u : ℤ, u * u ≤ h * QDen → ((u : ℝ) / QDr) ^ 2 ≤ (h : ℝ) / QDr := by
    intro u hu
    rw [div_pow, div_le_div_iff₀ (pow_pos hd 2) hd]
    have : (u : ℝ) * (u : ℝ) ≤ (h : ℝ) * QDr := by exact_mod_cast hu
    nlinarith
  let hm := Ival.sq_mix_w ⟨a1 / QDr, a2 / QDr, ha.1, ha.2⟩ (l / QDr) (h / QDr)
    (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hl) hd.le) (hsq_le a1 h1) (hsq_le a2 h2)
  exact ⟨hm.hlo, hm.hhi⟩

private lemma qabs_pos {{x : ℝ}} {{a1 a2 : ℤ}} (ha : QIv x a1 a2) (ha0 : 0 ≤ a1) :
    QIv |x| a1 a2 := by
  have h0 : 0 ≤ (a1 : ℝ) / QDr := div_nonneg (by exact_mod_cast ha0) QDr_pos.le
  rw [QIv, abs_of_nonneg (h0.trans ha.1)]; exact ha

private lemma qabs_neg {{x : ℝ}} {{a1 a2 : ℤ}} (ha : QIv x a1 a2) (ha0 : a2 ≤ 0) :
    QIv |x| (-a2) (-a1) := by
  have h0 : (a2 : ℝ) / QDr ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ha0) QDr_pos.le
  rw [QIv, abs_of_nonpos (ha.2.trans h0)]; exact qneg ha

private lemma qabs_mix {{x : ℝ}} {{a1 a2 h : ℤ}} (ha : QIv x a1 a2)
    (h1 : -a1 ≤ h) (h2 : a2 ≤ h) : QIv |x| 0 h := by
  constructor
  · simp [abs_nonneg]
  · apply abs_le.mpr; constructor
    · have : -((h : ℝ) / QDr) ≤ (a1 : ℝ) / QDr := by
        rw [← neg_div, div_le_div_iff_of_pos_right QDr_pos]
        exact_mod_cast (by omega : -h ≤ a1)
      exact this.trans ha.1
    · exact ha.2.trans (by rw [div_le_div_iff_of_pos_right QDr_pos]; exact_mod_cast h2)

private lemma qdiv_pos {{x y : ℝ}} {{a1 a2 b1 b2 l h : ℤ}}
    (ha : QIv x a1 a2) (hb : QIv y b1 b2) (hb0 : 0 < b1)
    (hl : l * b2 ≤ a1 * QDen ∧ l * b1 ≤ a1 * QDen)
    (hh : a2 * QDen ≤ h * b2 ∧ a2 * QDen ≤ h * b1) : QIv (x / y) l h := by
  have hbp : 0 < (b1 : ℝ) / QDr := div_pos (by exact_mod_cast hb0) QDr_pos
  have hc : ∀ u v w : ℤ, u * v ≤ w * QDen → ((u : ℝ) / QDr) * ((v : ℝ) / QDr) ≤ (w : ℝ) / QDr := by
    intro u v w huv
    have hr : (u : ℝ) * (v : ℝ) ≤ (w : ℝ) * QDr := by exact_mod_cast huv
    have hd : 0 < QDr := QDr_pos
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hd hd) hd]; nlinarith
  have hc2 : ∀ w u v : ℤ, w * QDen ≤ u * v → (w : ℝ) / QDr ≤ ((u : ℝ) / QDr) * ((v : ℝ) / QDr) := by
    intro w u v huv
    have hr : (w : ℝ) * QDr ≤ (u : ℝ) * (v : ℝ) := by exact_mod_cast huv
    have hd : 0 < QDr := QDr_pos
    rw [div_mul_div_comm, div_le_div_iff₀ hd (mul_pos hd hd)]; nlinarith
  let hm := Ival.div_pos_w ⟨a1 / QDr, a2 / QDr, ha.1, ha.2⟩ ⟨b1 / QDr, b2 / QDr, hb.1, hb.2⟩ hbp
    (l / QDr) (h / QDr) ⟨hc l b2 a1 hl.1, hc l b1 a1 hl.2⟩ ⟨hc2 a2 h b2 hh.1, hc2 a2 h b1 hh.2⟩
  exact ⟨hm.hlo, hm.hhi⟩

private lemma qsqrt {{x : ℝ}} {{a1 a2 l h : ℤ}} (ha : QIv x a1 a2)
    (hl0 : 0 ≤ l) (hh0 : 0 ≤ h) (hl : l * l ≤ a1 * QDen) (hh : a2 * QDen ≤ h * h) :
    QIv (Real.sqrt x) l h := by
  have hd : 0 < QDr := QDr_pos
  have h1 : ((l : ℝ) / QDr) ^ 2 ≤ (a1 : ℝ) / QDr := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hd 2) hd]
    have : (l : ℝ) * (l : ℝ) ≤ (a1 : ℝ) * QDr := by exact_mod_cast hl
    nlinarith
  have h2 : (a2 : ℝ) / QDr ≤ ((h : ℝ) / QDr) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ hd (pow_pos hd 2)]
    have : (a2 : ℝ) * QDr ≤ (h : ℝ) * (h : ℝ) := by exact_mod_cast hh
    nlinarith
  let hm := Ival.sqrt ⟨a1 / QDr, a2 / QDr, ha.1, ha.2⟩ (l / QDr) (h / QDr)
    (div_nonneg (by exact_mod_cast hl0) hd.le) (div_nonneg (by exact_mod_cast hh0) hd.le) h1 h2
  exact ⟨hm.hlo, hm.hhi⟩

private lemma qscale_pos {{x : ℝ}} {{a1 a2 l h : ℤ}} (ha : QIv x a1 a2) {{p q : ℤ}}
    (hp : 0 ≤ p) (hq : 0 < q) (hl : l * q ≤ p * a1) (hh : p * a2 ≤ h * q) :
    QIv (((p : ℝ) / (q : ℝ)) * x) l h := by
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hpr : (0 : ℝ) ≤ (p : ℝ) / (q : ℝ) := div_nonneg (by exact_mod_cast hp) hqr.le
  constructor
  · have hm := mul_le_mul_of_nonneg_left ha.1 hpr
    refine le_trans ?_ hm
    rw [div_mul_div_comm, div_le_div_iff₀ QDr_pos (mul_pos hqr QDr_pos)]
    have : (l : ℝ) * (q : ℝ) ≤ (p : ℝ) * (a1 : ℝ) := by exact_mod_cast hl
    nlinarith [QDr_pos]
  · have hm := mul_le_mul_of_nonneg_left ha.2 hpr
    refine le_trans hm ?_
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hqr QDr_pos) QDr_pos]
    have : (p : ℝ) * (a2 : ℝ) ≤ (h : ℝ) * (q : ℝ) := by exact_mod_cast hh
    nlinarith [QDr_pos]

private lemma qscale_neg {{x : ℝ}} {{a1 a2 l h : ℤ}} (ha : QIv x a1 a2) {{p q : ℤ}}
    (hp : p ≤ 0) (hq : 0 < q) (hl : l * q ≤ p * a2) (hh : p * a1 ≤ h * q) :
    QIv (((p : ℝ) / (q : ℝ)) * x) l h := by
  have := qneg (qscale_pos ha (p := -p) (q := q) (l := -h) (h := -l) (by omega) hq (by linarith) (by linarith))
  simpa only [Int.cast_neg, neg_div, neg_mul, neg_neg] using this

def wA1 : Matrix (Fin 2) (Fin 2) ℝ := {mat_str(A1)}
def wA1t : Matrix (Fin 2) (Fin 2) ℝ := {mat_str(A1t)}
def wA2 : Matrix (Fin 2) (Fin 2) ℝ := {mat_str(A2)}
def wb2 : Fin 2 → ℝ := {vec_str(b2)}
def wX : Fin 3 → Fin 2 → ℝ
  | 0 => {vec_str(xs[0])}
  | 1 => {vec_str(xs[1])}
  | 2 => {vec_str(xs[2])}

def wY : Fin 3 → Fin 2 → ℝ := fun i => mapVec psi2 (wA1.mulVec (wX i))
def wYt : Fin 3 → Fin 2 → ℝ := fun i => mapVec psi2 (wA1t.mulVec (wX i))
def wDrift : Fin 3 → Fin 2 → ℝ := fun i => wYt i - wY i
def wU : Fin 3 → Fin 2 → ℝ := fun i => preAct wA2 wb2 (wY i)

def wFirstA : Matrix (Fin 2) (Fin 2) ℝ := closedFormRRR2 (fun _ => 1) wU wYt
def wFirstB : Fin 2 → ℝ := closedFormBias2 (fun _ => 1) wU wYt
def wW : Fin 2 → ℝ := channelWeightMax (by norm_num : 0 < 3) psi2_d1 psi2_d2 wYt wU wFirstA wFirstB
def wT : Fin 3 → Fin 2 → ℝ := curvTarget psi2_d1 psi2_d2 wW wYt wU wFirstA wFirstB
def wCurvA : Matrix (Fin 2) (Fin 2) ℝ := (closedFormCurvUpdate2 (by norm_num : 0 < 3) psi2_d1 psi2_d2 wYt wU).1
def wCurvB : Fin 2 → ℝ := (closedFormCurvUpdate2 (by norm_num : 0 < 3) psi2_d1 psi2_d2 wYt wU).2

lemma wY_eval (i : Fin 3) (k : Fin 2) : wY i k = match i, k with
  | 0, 0 => {q_str(ys[0][0])} | 0, 1 => {q_str(ys[0][1])}
  | 1, 0 => {q_str(ys[1][0])} | 1, 1 => {q_str(ys[1][1])}
  | 2, 0 => {q_str(ys[2][0])} | 2, 1 => {q_str(ys[2][1])} := by
  fin_cases i <;> fin_cases k <;>
    simp [wY, mapVec, psi2, wA1, wX, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

lemma wYt_eval (i : Fin 3) (k : Fin 2) : wYt i k = match i, k with
  | 0, 0 => {q_str(yts[0][0])} | 0, 1 => {q_str(yts[0][1])}
  | 1, 0 => {q_str(yts[1][0])} | 1, 1 => {q_str(yts[1][1])}
  | 2, 0 => {q_str(yts[2][0])} | 2, 1 => {q_str(yts[2][1])} := by
  fin_cases i <;> fin_cases k <;>
    simp [wYt, mapVec, psi2, wA1t, wX, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

lemma wU_eval (i : Fin 3) (k : Fin 2) : wU i k = match i, k with
  | 0, 0 => {q_str(us[0][0])} | 0, 1 => {q_str(us[0][1])}
  | 1, 0 => {q_str(us[1][0])} | 1, 1 => {q_str(us[1][1])}
  | 2, 0 => {q_str(us[2][0])} | 2, 1 => {q_str(us[2][1])} := by
  fin_cases i <;> fin_cases k <;>
    simp [wU, preAct, wA2, wb2, wY_eval, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

lemma wCov_eval (r c : Fin 2) : covMat (centered wYt) r c = match r, c with
  | 0, 0 => {q_str(Sig[0][0])} | 0, 1 => {q_str(Sig[0][1])}
  | 1, 0 => {q_str(Sig[1][0])} | 1, 1 => {q_str(Sig[1][1])} := by
  fin_cases r <;> fin_cases c <;>
    simp [covMat, crossCovMat, Matrix.of_apply, centered, meanVec, wYt_eval, Fin.sum_univ_three] <;> norm_num

lemma wCovU_eval (r c : Fin 2) :
    crossCovMat (centered wU) (centered wYt) r c = match r, c with
  | 0, 0 => {q_str(cov_uyt[0][0])} | 0, 1 => {q_str(cov_uyt[0][1])}
  | 1, 0 => {q_str(cov_uyt[1][0])} | 1, 1 => {q_str(cov_uyt[1][1])} := by
  fin_cases r <;> fin_cases c <;>
    simp [crossCovMat, Matrix.of_apply, centered, meanVec, wU_eval, wYt_eval, Fin.sum_univ_three] <;> norm_num

lemma witness_A1_rank_eq_two : wA1.rank = 2 := by
  apply rank_eq_two_of_det_ne_zero
  simp [wA1, Matrix.det_fin_two]

lemma witness_A1t_rank_le_one : wA1t.rank ≤ 1 := by
  have heq : wA1t = Matrix.vecMulVec ![1, (1 / 2 : ℝ)] ![1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [wA1t, Matrix.vecMulVec_apply]
  rw [heq]; exact rank_vecMulVec_le_one _ _

lemma witness_A1t_ne_zero : wA1t ≠ 0 := by
  intro h; have := congrFun (congrFun h 0) 0; simp [wA1t] at this

lemma witness_A2_rank_eq_two : wA2.rank = 2 := by
  apply rank_eq_two_of_det_ne_zero
  simp [wA2, Matrix.det_fin_two]; norm_num

lemma witness_drift_nonzero (i : Fin 3) : wDrift i ≠ 0 := by
  intro h; have := congrFun h 1
  fin_cases i <;> simp [wDrift, wYt_eval, wY_eval] at this <;> norm_num at this

lemma witness_high_curvature (i : Fin 3) (k : Fin 2) :
    (1 / 10 : ℝ) ≤ |psi2_d2 (wU i k)| := by
  fin_cases i <;> fin_cases k <;> rw [wU_eval] <;> unfold psi2_d2 <;>
    rw [abs_of_neg (by norm_num)] <;> norm_num

lemma witness_cov_det_pos : 0 < (covMat (centered wYt)).det := by
  rw [Matrix.det_fin_two, wCov_eval, wCov_eval, wCov_eval, wCov_eval]; norm_num

lemma witness_cov_tr_pos : 0 < covMat (centered wYt) 0 0 + covMat (centered wYt) 1 1 := by
  rw [wCov_eval, wCov_eval]; norm_num

lemma witness_first_rank_le_one : wFirstA.rank ≤ 1 := closedFormRRR2_rank_le_one _ _ _
lemma witness_curv_rank_le_one : wCurvA.rank ≤ 1 := closedFormRRR2_rank_le_one _ _ _
lemma witness_first_aligned : IsFirstOrderAligned 1 wYt wU wFirstA wFirstB :=
  ⟨closedFormRRR2_isRankLeROpt (by norm_num) (fun _ => 1) (fun _ => by norm_num) wU wYt
    witness_cov_det_pos witness_cov_tr_pos, rfl⟩

private def wS : Matrix (Fin 2) (Fin 2) ℝ := covMat (centered wYt)
private def wdS : ℝ := Real.sqrt (wS 0 0 * wS 1 1 - wS 0 1 ^ 2)
private def wsS : ℝ := Real.sqrt (wS 0 0 + wS 1 1 + 2 * wdS)
private def wSmh : Matrix (Fin 2) (Fin 2) ℝ := invSqrt2 wS
private lemma wSmh_00 : wSmh 0 0 = (wS 1 1 + wdS) / (wdS * wsS) := by simp [wSmh, invSqrt2, wdS, wsS]
private lemma wSmh_01 : wSmh 0 1 = -wS 0 1 / (wdS * wsS) := by simp [wSmh, invSqrt2, wdS, wsS]
private lemma wSmh_10 : wSmh 1 0 = -wS 0 1 / (wdS * wsS) := by simp [wSmh, invSqrt2, wdS, wsS]
private lemma wSmh_11 : wSmh 1 1 = (wS 0 0 + wdS) / (wdS * wsS) := by simp [wSmh, invSqrt2, wdS, wsS]
private def wCovUY : Matrix (Fin 2) (Fin 2) ℝ := crossCovMat (centered wU) (centered wYt)
private def wM0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun _ => (1 : ℝ)) * wCovUY * wSmh
private def wCovTY : Matrix (Fin 2) (Fin 2) ℝ := crossCovMat (centered wT) (centered wYt)
private def wM1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal wW * wCovTY * wSmh
"""

# Note: patch qmul_pn/np/nn proof lines (`by linarith` -> clean explicit cast!). Wait, qmul_pp takes ℤ hypotheses:
#   qmul_pp (qneg ha) (qneg hb) (by omega) (by omega) (by linarith) (by linarith) — works in ℤ instantly!

# Build exact QIv chain!
detS_iv = q_eq("(wS 0 0 * wS 1 1 - wS 0 1 ^ 2)", detS, "simp only [wS, wCov_eval]; norm_num")
dS_iv = q_sqrt("wdS", detS_iv)
trS_iv = q_eq("(wS 0 0 + wS 1 1)", trS, "simp only [wS, wCov_eval]; norm_num")
tr_plus_2d = q_add("(wS 0 0 + wS 1 1 + 2 * wdS)", trS_iv,
                   emit("(2 * wdS)", 2*dS_iv[1], 2*dS_iv[2], f"by simpa only [two_mul] using qadd {dS_iv[0]} {dS_iv[0]}"))
sS_iv = q_sqrt("wsS", tr_plus_2d)
dsS_iv = q_mul("(wdS * wsS)", dS_iv, sS_iv)
s00_iv = q_eq("wS 0 0", Sig[0][0], "simp only [wS, wCov_eval]")
s01_iv = q_eq("wS 0 1", Sig[0][1], "simp only [wS, wCov_eval]")
s11_iv = q_eq("wS 1 1", Sig[1][1], "simp only [wS, wCov_eval]")
Smh_iv = [
    [q_cast("wSmh 0 0", q_div_pos("((wS 1 1 + wdS) / (wdS * wsS))", q_add("(wS 1 1 + wdS)", s11_iv, dS_iv), dsS_iv), "rw [wSmh_00]"),
     q_cast("wSmh 0 1", q_div_pos("(-wS 0 1 / (wdS * wsS))", q_neg("(-wS 0 1)", s01_iv), dsS_iv), "rw [wSmh_01]")],
    [q_cast("wSmh 1 0", q_div_pos("(-wS 0 1 / (wdS * wsS))", q_neg("(-wS 0 1)", s01_iv), dsS_iv), "rw [wSmh_10]"),
     q_cast("wSmh 1 1", q_div_pos("((wS 0 0 + wdS) / (wdS * wsS))", q_add("(wS 0 0 + wdS)", s00_iv, dS_iv), dsS_iv), "rw [wSmh_11]")],
]

lines.append("\nprivate lemma wM0_entry (r c : Fin 2) : wM0 r c = wCovUY r 0 * wSmh 0 c + wCovUY r 1 * wSmh 1 c := by\n  simp [wM0, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]\n")
covUY_iv = [[q_eq(f"wCovUY {r} {c}", cov_uyt[r][c], "simp only [wCovUY, wCovU_eval]") for c in range(2)] for r in range(2)]
M0_iv = [[q_cast(f"wM0 {r} {c}", q_add(f"(wCovUY {r} 0 * wSmh 0 {c} + wCovUY {r} 1 * wSmh 1 {c})",
                                       q_mul(f"(wCovUY {r} 0 * wSmh 0 {c})", covUY_iv[r][0], Smh_iv[0][c]),
                                       q_mul(f"(wCovUY {r} 1 * wSmh 1 {c})", covUY_iv[r][1], Smh_iv[1][c])), "rw [wM0_entry]")
          for c in range(2)] for r in range(2)]

def do_br1(tag, M_expr, M_iv):
    p0 = q_add(f"({M_expr} 0 0 ^ 2 + {M_expr} 1 0 ^ 2)", q_sq(f"({M_expr} 0 0 ^ 2)", M_iv[0][0]), q_sq(f"({M_expr} 1 0 ^ 2)", M_iv[1][0]))
    q0 = q_add(f"({M_expr} 0 0 * {M_expr} 0 1 + {M_expr} 1 0 * {M_expr} 1 1)",
               q_mul(f"({M_expr} 0 0 * {M_expr} 0 1)", M_iv[0][0], M_iv[0][1]),
               q_mul(f"({M_expr} 1 0 * {M_expr} 1 1)", M_iv[1][0], M_iv[1][1]))
    w0 = q_add(f"({M_expr} 0 1 ^ 2 + {M_expr} 1 1 ^ 2)", q_sq(f"({M_expr} 0 1 ^ 2)", M_iv[0][1]), q_sq(f"({M_expr} 1 1 ^ 2)", M_iv[1][1]))
    lines.append(f"""
private def p{tag} : ℝ := {M_expr} 0 0 ^ 2 + {M_expr} 1 0 ^ 2
private def q{tag} : ℝ := {M_expr} 0 0 * {M_expr} 0 1 + {M_expr} 1 0 * {M_expr} 1 1
private def w{tag} : ℝ := {M_expr} 0 1 ^ 2 + {M_expr} 1 1 ^ 2
private def del{tag} : ℝ := Real.sqrt ((p{tag} - w{tag}) ^ 2 + 4 * q{tag} ^ 2)
private def lam1_{tag} : ℝ := (p{tag} + w{tag} + del{tag}) / 2
private def nrm{tag} : ℝ := Real.sqrt (q{tag} ^ 2 + (lam1_{tag} - p{tag}) ^ 2)
""")
    p_iv = emit(f"p{tag}", p0[1], p0[2], p0[0])
    q_iv = emit(f"q{tag}", q0[1], q0[2], q0[0])
    w_iv = emit(f"w{tag}", w0[1], w0[2], w0[0])
    disc = q_add(f"((p{tag} - w{tag}) ^ 2 + 4 * q{tag} ^ 2)",
                 q_sq(f"((p{tag} - w{tag}) ^ 2)", q_sub(f"(p{tag} - w{tag})", p_iv, w_iv)),
                 q_scale(f"(((4 : ℝ) / (1 : ℝ)) * q{tag} ^ 2)", Fraction(4), q_sq(f"(q{tag} ^ 2)", q_iv)))
    # fix qscale expr match:
    lines.pop(); cnt[0] -= 1
    q2 = q_sq(f"(q{tag} ^ 2)", q_iv)
    q2_4 = q_scale(f"(((4 : ℝ) / (1 : ℝ)) * q{tag} ^ 2)", Fraction(4), q2)
    q2_4b = emit(f"(4 * q{tag} ^ 2)", q2_4[1], q2_4[2], f"by simpa only [div_one] using {q2_4[0]}")
    disc = q_add(f"((p{tag} - w{tag}) ^ 2 + 4 * q{tag} ^ 2)",
                 q_sq(f"((p{tag} - w{tag}) ^ 2)", q_sub(f"(p{tag} - w{tag})", p_iv, w_iv)), q2_4b)
    del_iv = q_sqrt(f"del{tag}", disc)
    pw_del = q_add(f"(p{tag} + w{tag} + del{tag})", q_add(f"(p{tag} + w{tag})", p_iv, w_iv), del_iv)
    l1_raw = q_scale(f"(((1 : ℝ) / (2 : ℝ)) * (p{tag} + w{tag} + del{tag}))", Fraction(1, 2), pw_del)
    lam1_iv = emit(f"lam1_{tag}", l1_raw[1], l1_raw[2], f"by change QIv ((p{tag} + w{tag} + del{tag}) / 2) _ _; rw [div_eq_inv_mul]; simpa only [one_div] using {l1_raw[0]}")
    pw_mdel = q_sub(f"(p{tag} + w{tag} - del{tag})", q_add(f"(p{tag} + w{tag})", p_iv, w_iv), del_iv)
    l2_raw = q_scale(f"(((1 : ℝ) / (2 : ℝ)) * (p{tag} + w{tag} - del{tag}))", Fraction(1, 2), pw_mdel)
    lam2_iv = emit(f"lam2Of2 {M_expr}", l2_raw[1], l2_raw[2], f"by change QIv ((p{tag} + w{tag} - del{tag}) / 2) _ _; rw [div_eq_inv_mul]; simpa only [one_div] using {l2_raw[0]}")
    assert q_iv[1] > 0 or q_iv[2] < 0
    lmp = q_sub(f"(lam1_{tag} - p{tag})", lam1_iv, p_iv)
    nrm_iv = q_sqrt(f"nrm{tag}", q_add(f"(q{tag} ^ 2 + (lam1_{tag} - p{tag}) ^ 2)", q2, q_sq(f"((lam1_{tag} - p{tag}) ^ 2)", lmp)))
    v0_raw = q_div_pos(f"(q{tag} / nrm{tag})", q_iv, nrm_iv)
    v1_raw = q_div_pos(f"((lam1_{tag} - p{tag}) / nrm{tag})", lmp, nrm_iv)
    hqne = f"by have h := ({q_iv[0]}).1; have hpos : (0 : ℝ) < ({q_iv[1]} : ℝ) / QDr := div_pos (by norm_num) QDr_pos; intro hz; linarith"
    lines.append(f"""
private lemma v{tag}_0_eq : topRightSingVec2 {M_expr} 0 = q{tag} / nrm{tag} := by
  have hqne : q{tag} ≠ 0 := {hqne}
  have heq : topRightSingVec2 {M_expr} =
      ![q{tag} / nrm{tag}, (lam1_{tag} - p{tag}) / nrm{tag}] := by
    unfold topRightSingVec2; dsimp only
    exact if_pos hqne
  simpa using congrFun heq 0
private lemma v{tag}_1_eq : topRightSingVec2 {M_expr} 1 = (lam1_{tag} - p{tag}) / nrm{tag} := by
  have hqne : q{tag} ≠ 0 := {hqne}
  have heq : topRightSingVec2 {M_expr} =
      ![q{tag} / nrm{tag}, (lam1_{tag} - p{tag}) / nrm{tag}] := by
    unfold topRightSingVec2; dsimp only
    exact if_pos hqne
  simpa using congrFun heq 1
""")
    v = [q_cast(f"topRightSingVec2 {M_expr} 0", v0_raw, f"rw [v{tag}_0_eq]"),
         q_cast(f"topRightSingVec2 {M_expr} 1", v1_raw, f"rw [v{tag}_1_eq]")]
    Mv1 = [q_cast(f"(({M_expr}.mulVec (topRightSingVec2 {M_expr})) 0)",
                  q_add(f"({M_expr} 0 0 * topRightSingVec2 {M_expr} 0 + {M_expr} 0 1 * topRightSingVec2 {M_expr} 1)",
                        q_mul(f"({M_expr} 0 0 * topRightSingVec2 {M_expr} 0)", M_iv[0][0], v[0]),
                        q_mul(f"({M_expr} 0 1 * topRightSingVec2 {M_expr} 1)", M_iv[0][1], v[1])),
                  "simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]"),
           q_cast(f"(({M_expr}.mulVec (topRightSingVec2 {M_expr})) 1)",
                  q_add(f"({M_expr} 1 0 * topRightSingVec2 {M_expr} 0 + {M_expr} 1 1 * topRightSingVec2 {M_expr} 1)",
                        q_mul(f"({M_expr} 1 0 * topRightSingVec2 {M_expr} 0)", M_iv[1][0], v[0]),
                        q_mul(f"({M_expr} 1 1 * topRightSingVec2 {M_expr} 1)", M_iv[1][1], v[1])),
                  "simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]")]
    B = [[q_mul(f"(bestRank1Approx2 {M_expr} {r} {c})", Mv1[r], v[c]) for c in range(2)] for r in range(2)]
    return B, lam2_iv

M0r_iv, lam2_0_iv = do_br1("0", "wM0", M0_iv)

lines.append("\nprivate lemma wFirstA_entry (r c : Fin 2) :\n    wFirstA r c = bestRank1Approx2 wM0 r 0 * wSmh 0 c + bestRank1Approx2 wM0 r 1 * wSmh 1 c := by\n  simp [wFirstA, closedFormRRR2, wM0, wCovUY, wSmh, wS, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]\n")
A2f_iv = [[q_cast(f"wFirstA {r} {c}",
                  q_add(f"(bestRank1Approx2 wM0 {r} 0 * wSmh 0 {c} + bestRank1Approx2 wM0 {r} 1 * wSmh 1 {c})",
                        q_mul(f"(bestRank1Approx2 wM0 {r} 0 * wSmh 0 {c})", M0r_iv[r][0], Smh_iv[0][c]),
                        q_mul(f"(bestRank1Approx2 wM0 {r} 1 * wSmh 1 {c})", M0r_iv[r][1], Smh_iv[1][c])),
                  "rw [wFirstA_entry]") for c in range(2)] for r in range(2)]

ytm_iv = [q_eq(f"meanVec wYt {k}", ytm[k], "simp only [meanVec, wYt_eval, Fin.sum_univ_three]; norm_num") for k in range(2)]
um_iv = [q_eq(f"meanVec wU {k}", um[k], "simp only [meanVec, wU_eval, Fin.sum_univ_three]; norm_num") for k in range(2)]
b2f_iv = [q_cast(f"wFirstB {k}",
                 q_sub(f"(meanVec wU {k} - (wFirstA {k} 0 * meanVec wYt 0 + wFirstA {k} 1 * meanVec wYt 1))",
                       um_iv[k],
                       q_add(f"(wFirstA {k} 0 * meanVec wYt 0 + wFirstA {k} 1 * meanVec wYt 1)",
                             q_mul(f"(wFirstA {k} 0 * meanVec wYt 0)", A2f_iv[k][0], ytm_iv[0]),
                             q_mul(f"(wFirstA {k} 1 * meanVec wYt 1)", A2f_iv[k][1], ytm_iv[1]))),
                 "simp only [wFirstB, closedFormBias2, optBias, wFirstA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]")
          for k in range(2)]

yt_iv = [[q_eq(f"wYt {i} {k}", yts[i][k], "simp only [wYt_eval]") for k in range(2)] for i in range(N)]
u_iv = [[q_eq(f"wU {i} {k}", us[i][k], "simp only [wU_eval]") for k in range(2)] for i in range(N)]
ut0_iv = [[None, None] for _ in range(N)]
e0_iv = [[None, None] for _ in range(N)]
g_iv = [[None, None] for _ in range(N)]
h_iv = [[None, None] for _ in range(N)]
sv_iv = [[None, None] for _ in range(N)]
r0_iv = [[None, None] for _ in range(N)]
for i in range(N):
    for k in range(2):
        mv = q_add(f"(wFirstA {k} 0 * wYt {i} 0 + wFirstA {k} 1 * wYt {i} 1)",
                   q_mul(f"(wFirstA {k} 0 * wYt {i} 0)", A2f_iv[k][0], yt_iv[i][0]),
                   q_mul(f"(wFirstA {k} 1 * wYt {i} 1)", A2f_iv[k][1], yt_iv[i][1]))
        ut0_iv[i][k] = q_cast(f"preAct wFirstA wFirstB (wYt {i}) {k}",
                              q_add(f"(wFirstA {k} 0 * wYt {i} 0 + wFirstA {k} 1 * wYt {i} 1 + wFirstB {k})", mv, b2f_iv[k]),
                              "simp only [preAct, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]")
        e0_iv[i][k] = q_cast(f"res0 wYt wU wFirstA wFirstB {i} {k}",
                             q_sub(f"(preAct wFirstA wFirstB (wYt {i}) {k} - wU {i} {k})", ut0_iv[i][k], u_iv[i][k]),
                             "unfold res0")
        g_iv[i][k] = q_eq(f"psi2_d1 (wU {i} {k})", d1(us[i][k]), "simp only [wU_eval, psi2_d1]; norm_num")
        h_iv[i][k] = q_eq(f"psi2_d2 (wU {i} {k})", d2(us[i][k]), "simp only [wU_eval, psi2_d2]; norm_num")
        sv_iv[i][k] = q_cast(f"effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB {i} {k}",
                             q_add(f"(psi2_d1 (wU {i} {k}) + psi2_d2 (wU {i} {k}) * res0 wYt wU wFirstA wFirstB {i} {k})",
                                   g_iv[i][k], q_mul(f"(psi2_d2 (wU {i} {k}) * res0 wYt wU wFirstA wFirstB {i} {k})", h_iv[i][k], e0_iv[i][k])),
                             "unfold effSlope")
        ge = q_mul(f"(psi2_d1 (wU {i} {k}) * res0 wYt wU wFirstA wFirstB {i} {k})", g_iv[i][k], e0_iv[i][k])
        he2 = q_mul(f"(psi2_d2 (wU {i} {k}) * res0 wYt wU wFirstA wFirstB {i} {k} ^ 2)", h_iv[i][k],
                    q_sq(f"(res0 wYt wU wFirstA wFirstB {i} {k} ^ 2)", e0_iv[i][k]))
        hhe2 = q_scale(f"(((1 : ℝ) / (2 : ℝ)) * (psi2_d2 (wU {i} {k}) * res0 wYt wU wFirstA wFirstB {i} {k} ^ 2))", Fraction(1, 2), he2)
        hhe2b = emit(f"((1 / 2) * psi2_d2 (wU {i} {k}) * res0 wYt wU wFirstA wFirstB {i} {k} ^ 2)", hhe2[1], hhe2[2],
                     f"by simpa only [mul_assoc] using {hhe2[0]}")
        r0_iv[i][k] = q_cast(f"secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB {i} {k}",
                             q_add(f"(psi2_d1 (wU {i} {k}) * res0 wYt wU wFirstA wFirstB {i} {k} + (1 / 2) * psi2_d2 (wU {i} {k}) * res0 wYt wU wFirstA wFirstB {i} {k} ^ 2)", ge, hhe2b),
                             "unfold secondOrderRes")

abs_sv = [[q_abs(f"|effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB {i} {k}|", sv_iv[i][k]) for k in range(2)] for i in range(N)]
assert abs_sv[0][0][1] > abs_sv[1][0][2] and abs_sv[0][0][1] > abs_sv[2][0][2] and abs_sv[0][0][1] > 0
assert abs_sv[2][1][1] > abs_sv[0][1][2] and abs_sv[2][1][1] > abs_sv[1][1][2] and abs_sv[2][1][1] > 0
lines.append(f"""
private lemma wW_0 : wW 0 = |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0| := by
  have h0 := ({abs_sv[0][0][0]}).1; have h1 := ({abs_sv[1][0][0]}).2; have h2 := ({abs_sv[2][0][0]}).2
  have c1 : (({abs_sv[1][0][2]} : ℤ) : ℝ) / QDr ≤ (({abs_sv[0][0][1]} : ℤ) : ℝ) / QDr := by
    rw [div_le_div_iff_of_pos_right QDr_pos]; exact_mod_cast (by norm_num : ({abs_sv[1][0][2]} : ℤ) ≤ {abs_sv[0][0][1]})
  have c2 : (({abs_sv[2][0][2]} : ℤ) : ℝ) / QDr ≤ (({abs_sv[0][0][1]} : ℤ) : ℝ) / QDr := by
    rw [div_le_div_iff_of_pos_right QDr_pos]; exact_mod_cast (by norm_num : ({abs_sv[2][0][2]} : ℤ) ≤ {abs_sv[0][0][1]})
  have c0 : (0 : ℝ) < (({abs_sv[0][0][1]} : ℤ) : ℝ) / QDr := div_pos (by norm_num) QDr_pos
  have hsup : Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, by norm_num⟩⟩)
      (fun i : Fin 3 => |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB i 0|) =
      |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0| := by
    apply le_antisymm
    · apply Finset.sup'_le; intro i _; fin_cases i
      · exact le_rfl
      · exact h1.trans (c1.trans h0)
      · exact h2.trans (c2.trans h0)
    · exact Finset.le_sup' (f := fun i : Fin 3 => |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB i 0|) (Finset.mem_univ 0)
  unfold wW channelWeightMax; dsimp only; rw [hsup, if_neg (by linarith)]

private lemma wW_1 : wW 1 = |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1| := by
  have h0 := ({abs_sv[0][1][0]}).2; have h1 := ({abs_sv[1][1][0]}).2; have h2 := ({abs_sv[2][1][0]}).1
  have c0 : (({abs_sv[0][1][2]} : ℤ) : ℝ) / QDr ≤ (({abs_sv[2][1][1]} : ℤ) : ℝ) / QDr := by
    rw [div_le_div_iff_of_pos_right QDr_pos]; exact_mod_cast (by norm_num : ({abs_sv[0][1][2]} : ℤ) ≤ {abs_sv[2][1][1]})
  have c1 : (({abs_sv[1][1][2]} : ℤ) : ℝ) / QDr ≤ (({abs_sv[2][1][1]} : ℤ) : ℝ) / QDr := by
    rw [div_le_div_iff_of_pos_right QDr_pos]; exact_mod_cast (by norm_num : ({abs_sv[1][1][2]} : ℤ) ≤ {abs_sv[2][1][1]})
  have c2 : (0 : ℝ) < (({abs_sv[2][1][1]} : ℤ) : ℝ) / QDr := div_pos (by norm_num) QDr_pos
  have hsup : Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, by norm_num⟩⟩)
      (fun i : Fin 3 => |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB i 1|) =
      |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1| := by
    apply le_antisymm
    · apply Finset.sup'_le; intro i _; fin_cases i
      · exact h0.trans (c0.trans h2)
      · exact h1.trans (c1.trans h2)
      · exact le_rfl
    · exact Finset.le_sup' (f := fun i : Fin 3 => |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB i 1|) (Finset.mem_univ 2)
  unfold wW channelWeightMax; dsimp only; rw [hsup, if_neg (by linarith)]
""")
W_iv = [q_cast("wW 0", abs_sv[0][0], "rw [wW_0]"), q_cast("wW 1", abs_sv[2][1], "rw [wW_1]")]
W2_iv = [q_sq("(wW 0 ^ 2)", W_iv[0]), q_sq("(wW 1 ^ 2)", W_iv[1])]

sr_iv = [[None, None] for _ in range(N)]
t_iv = [[None, None] for _ in range(N)]
for i in range(N):
    for k in range(2):
        se = f"effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB {i} {k}"
        re = f"secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB {i} {k}"
        sr_iv[i][k] = q_mul(f"({se} * {re})", sv_iv[i][k], r0_iv[i][k])
        t_iv[i][k] = q_cast(f"wT {i} {k}",
                            q_sub(f"(preAct wFirstA wFirstB (wYt {i}) {k} - {se} * {re} / wW {k} ^ 2)",
                                  ut0_iv[i][k], q_div_pos(f"({se} * {re} / wW {k} ^ 2)", sr_iv[i][k], W2_iv[k])),
                            "unfold wT curvTarget")

tm_iv = []
tc_iv = [[None, None] for _ in range(N)]
for k in range(2):
    s012 = q_add(f"(wT 0 {k} + wT 1 {k} + wT 2 {k})", q_add(f"(wT 0 {k} + wT 1 {k})", t_iv[0][k], t_iv[1][k]), t_iv[2][k])
    sc = q_scale(f"(((1 : ℝ) / (3 : ℝ)) * (wT 0 {k} + wT 1 {k} + wT 2 {k}))", Fraction(1, 3), s012)
    tm_iv.append(emit(f"meanVec wT {k}", sc[1], sc[2], f"by simp only [meanVec, Fin.sum_univ_three, div_eq_inv_mul]; simpa only [one_div] using {sc[0]}"))
    for i in range(N):
        tc_iv[i][k] = q_cast(f"centered wT {i} {k}", q_sub(f"(wT {i} {k} - meanVec wT {k})", t_iv[i][k], tm_iv[k]), "unfold centered")

ytc_iv = [[q_eq(f"centered wYt {i} {k}", ytc[i][k], "simp only [centered, meanVec, wYt_eval, Fin.sum_univ_three]; norm_num") for k in range(2)] for i in range(N)]
lines.append("\nprivate lemma wM1_entry (r c : Fin 2) : wM1 r c = wW r * (wCovTY r 0 * wSmh 0 c + wCovTY r 1 * wSmh 1 c) := by\n  simp [wM1, wCovTY, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]; ring\n")
covTY_iv = [[None, None], [None, None]]
for r in range(2):
    for c in range(2):
        p0 = q_mul(f"(centered wT 0 {r} * centered wYt 0 {c})", tc_iv[0][r], ytc_iv[0][c])
        p1 = q_mul(f"(centered wT 1 {r} * centered wYt 1 {c})", tc_iv[1][r], ytc_iv[1][c])
        p2 = q_mul(f"(centered wT 2 {r} * centered wYt 2 {c})", tc_iv[2][r], ytc_iv[2][c])
        s = q_add(f"(centered wT 0 {r} * centered wYt 0 {c} + centered wT 1 {r} * centered wYt 1 {c} + centered wT 2 {r} * centered wYt 2 {c})",
                  q_add(f"(centered wT 0 {r} * centered wYt 0 {c} + centered wT 1 {r} * centered wYt 1 {c})", p0, p1), p2)
        sc = q_scale(f"(((1 : ℝ) / (3 : ℝ)) * (centered wT 0 {r} * centered wYt 0 {c} + centered wT 1 {r} * centered wYt 1 {c} + centered wT 2 {r} * centered wYt 2 {c}))", Fraction(1, 3), s)
        covTY_iv[r][c] = emit(f"wCovTY {r} {c}", sc[1], sc[2],
                              f"by simp only [wCovTY, crossCovMat, Matrix.of_apply, Fin.sum_univ_three, div_eq_inv_mul]; simpa only [one_div] using {sc[0]}")

M1_iv = [[q_cast(f"wM1 {r} {c}",
                 q_mul(f"(wW {r} * (wCovTY {r} 0 * wSmh 0 {c} + wCovTY {r} 1 * wSmh 1 {c}))",
                       W_iv[r],
                       q_add(f"(wCovTY {r} 0 * wSmh 0 {c} + wCovTY {r} 1 * wSmh 1 {c})",
                             q_mul(f"(wCovTY {r} 0 * wSmh 0 {c})", covTY_iv[r][0], Smh_iv[0][c]),
                             q_mul(f"(wCovTY {r} 1 * wSmh 1 {c})", covTY_iv[r][1], Smh_iv[1][c]))),
                 "rw [wM1_entry]") for c in range(2)] for r in range(2)]

M1r_iv, lam2_1_iv = do_br1("1", "wM1", M1_iv)

lines.append("\nprivate lemma wCurvA_entry (r c : Fin 2) :\n    wCurvA r c = (bestRank1Approx2 wM1 r 0 * wSmh 0 c + bestRank1Approx2 wM1 r 1 * wSmh 1 c) / wW r := by\n  simp [wCurvA, closedFormCurvUpdate2, closedFormRRR2, wM1, wCovTY, wW, wT, wFirstA, wFirstB, wSmh, wS, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]; ring\n")
A2c_iv = [[q_cast(f"wCurvA {r} {c}",
                  q_div_pos(f"((bestRank1Approx2 wM1 {r} 0 * wSmh 0 {c} + bestRank1Approx2 wM1 {r} 1 * wSmh 1 {c}) / wW {r})",
                            q_add(f"(bestRank1Approx2 wM1 {r} 0 * wSmh 0 {c} + bestRank1Approx2 wM1 {r} 1 * wSmh 1 {c})",
                                  q_mul(f"(bestRank1Approx2 wM1 {r} 0 * wSmh 0 {c})", M1r_iv[r][0], Smh_iv[0][c]),
                                  q_mul(f"(bestRank1Approx2 wM1 {r} 1 * wSmh 1 {c})", M1r_iv[r][1], Smh_iv[1][c])),
                            W_iv[r]),
                  "rw [wCurvA_entry]") for c in range(2)] for r in range(2)]

b2c_iv = [q_cast(f"wCurvB {k}",
                 q_sub(f"(meanVec wT {k} - (wCurvA {k} 0 * meanVec wYt 0 + wCurvA {k} 1 * meanVec wYt 1))",
                       tm_iv[k],
                       q_add(f"(wCurvA {k} 0 * meanVec wYt 0 + wCurvA {k} 1 * meanVec wYt 1)",
                             q_mul(f"(wCurvA {k} 0 * meanVec wYt 0)", A2c_iv[k][0], ytm_iv[0]),
                             q_mul(f"(wCurvA {k} 1 * meanVec wYt 1)", A2c_iv[k][1], ytm_iv[1]))),
                 "simp only [wCurvB, closedFormCurvUpdate2, closedFormBias2, optBias, wCurvA, wT, wW, wFirstA, wFirstB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]")
          for k in range(2)]

utc_iv = [[None, None] for _ in range(N)]
d_iv = [[None, None] for _ in range(N)]
for i in range(N):
    for k in range(2):
        mv = q_add(f"(wCurvA {k} 0 * wYt {i} 0 + wCurvA {k} 1 * wYt {i} 1)",
                   q_mul(f"(wCurvA {k} 0 * wYt {i} 0)", A2c_iv[k][0], yt_iv[i][0]),
                   q_mul(f"(wCurvA {k} 1 * wYt {i} 1)", A2c_iv[k][1], yt_iv[i][1]))
        utc_iv[i][k] = q_cast(f"preAct wCurvA wCurvB (wYt {i}) {k}",
                              q_add(f"(wCurvA {k} 0 * wYt {i} 0 + wCurvA {k} 1 * wYt {i} 1 + wCurvB {k})", mv, b2c_iv[k]),
                              "simp only [preAct, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]")
        d_iv[i][k] = q_sub(f"(preAct wCurvA wCurvB (wYt {i}) {k} - preAct wFirstA wFirstB (wYt {i}) {k})", utc_iv[i][k], ut0_iv[i][k])

# biasGain
bg_terms = []
for k in range(2):
    se0 = f"effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 {k} * secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 {k}"
    se1 = f"effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 {k} * secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 {k}"
    se2 = f"effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 {k} * secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 {k}"
    Gk = q_cast(f"curvBiasNum psi2_d1 psi2_d2 wYt wU wFirstA wFirstB {k}",
                q_add(f"(({se0} + {se1}) + {se2})", q_add(f"({se0} + {se1})", sr_iv[0][k], sr_iv[1][k]), sr_iv[2][k]),
                "simp only [curvBiasNum, Fin.sum_univ_three]")
    den = q_scale(f"(((3 : ℝ) / (1 : ℝ)) * wW {k} ^ 2)", Fraction(3), W2_iv[k])
    denb = emit(f"((3 : ℝ) * wW {k} ^ 2)", den[1], den[2], f"by simpa only [div_one] using {den[0]}")
    bg_terms.append(q_div_pos(f"(curvBiasNum psi2_d1 psi2_d2 wYt wU wFirstA wFirstB {k} ^ 2 / ((3 : ℝ) * wW {k} ^ 2))",
                              q_sq(f"(curvBiasNum psi2_d1 psi2_d2 wYt wU wFirstA wFirstB {k} ^ 2)", Gk), denb))
bg_iv = q_cast("biasGain psi2_d1 psi2_d2 wW wYt wU wFirstA wFirstB",
               q_add(f"(curvBiasNum psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 ^ 2 / ((3 : ℝ) * wW 0 ^ 2) + curvBiasNum psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 ^ 2 / ((3 : ℝ) * wW 1 ^ 2))", bg_terms[0], bg_terms[1]),
               "simp only [biasGain, Fin.sum_univ_two, Nat.cast_ofNat]")

def wcl_q(name_A, A_iv):
    pi = []
    es = []
    for i in range(N):
        pk = []
        ek = []
        for k in range(2):
            mv = q_cast(f"(({name_A}.mulVec (centered wYt {i})) {k})",
                        q_add(f"({name_A} {k} 0 * centered wYt {i} 0 + {name_A} {k} 1 * centered wYt {i} 1)",
                              q_mul(f"({name_A} {k} 0 * centered wYt {i} 0)", A_iv[k][0], ytc_iv[i][0]),
                              q_mul(f"({name_A} {k} 1 * centered wYt {i} 1)", A_iv[k][1], ytc_iv[i][1])),
                        "simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]")
            te = f"(wW {k} ^ 2 * (centered wT {i} {k} - ({name_A}.mulVec (centered wYt {i})) {k}) ^ 2)"
            pk.append(q_mul(te, W2_iv[k], q_sq(f"((centered wT {i} {k} - ({name_A}.mulVec (centered wYt {i})) {k}) ^ 2)",
                                               q_sub(f"(centered wT {i} {k} - ({name_A}.mulVec (centered wYt {i})) {k})", tc_iv[i][k], mv))))
            ek.append(te)
        pi.append(q_add(f"({ek[0]} + {ek[1]})", pk[0], pk[1]))
        es.append(f"({ek[0]} + {ek[1]})")
    return q_cast(f"weightedCenteredLoss wW wT wYt {name_A}",
                  q_add(f"(({es[0]} + {es[1]}) + {es[2]})", q_add(f"({es[0]} + {es[1]})", pi[0], pi[1]), pi[2]),
                  "simp only [weightedCenteredLoss, Fin.sum_univ_three, Fin.sum_univ_two]")

mg_iv = q_cast("matGain psi2_d1 psi2_d2 wW wYt wU wFirstA wFirstB wCurvA",
               q_sub("(weightedCenteredLoss wW wT wYt wFirstA - weightedCenteredLoss wW wT wYt wCurvA)",
                     wcl_q("wFirstA", A2f_iv), wcl_q("wCurvA", A2c_iv)),
               "unfold matGain")

sg_i, sg_e = [], []
for i in range(N):
    pk, ek = [], []
    for k in range(2):
        se = f"(wW {k} ^ 2 - effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB {i} {k} ^ 2)"
        de = f"(preAct wCurvA wCurvB (wYt {i}) {k} - preAct wFirstA wFirstB (wYt {i}) {k}) ^ 2"
        pk.append(q_mul(f"({se} * {de})",
                        q_sub(se, W2_iv[k], q_sq(f"(effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB {i} {k} ^ 2)", sv_iv[i][k])),
                        q_sq(de, d_iv[i][k])))
        ek.append(f"({se} * {de})")
    sg_i.append(q_add(f"({ek[0]} + {ek[1]})", pk[0], pk[1]))
    sg_e.append(f"({ek[0]} + {ek[1]})")
sg_iv = q_cast("slackGain psi2_d1 psi2_d2 wW wYt wU wFirstA wFirstB wCurvA wCurvB",
               q_add(f"(({sg_e[0]} + {sg_e[1]}) + {sg_e[2]})", q_add(f"({sg_e[0]} + {sg_e[1]})", sg_i[0], sg_i[1]), sg_i[2]),
               "simp only [slackGain, Fin.sum_univ_three, Fin.sum_univ_two]")

gam_iv = q_cast("totalGain psi2_d1 psi2_d2 wW wYt wU wFirstA wFirstB wCurvA wCurvB",
                q_add("((biasGain psi2_d1 psi2_d2 wW wYt wU wFirstA wFirstB + matGain psi2_d1 psi2_d2 wW wYt wU wFirstA wFirstB wCurvA) + slackGain psi2_d1 psi2_d2 wW wYt wU wFirstA wFirstB wCurvA wCurvB)",
                      q_add("(biasGain psi2_d1 psi2_d2 wW wYt wU wFirstA wFirstB + matGain psi2_d1 psi2_d2 wW wYt wU wFirstA wFirstB wCurvA)", bg_iv, mg_iv),
                      sg_iv),
                "unfold totalGain")

R_i = []
for i in range(N):
    pk = []
    for k in range(2):
        ee = f"res0 wYt wU wFirstA wFirstB {i} {k}"
        de = f"(preAct wCurvA wCurvB (wYt {i}) {k} - preAct wFirstA wFirstB (wYt {i}) {k})"
        se = f"effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB {i} {k}"
        re = f"secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB {i} {k}"
        ae = q_abs(f"|{ee}|", e0_iv[i][k])
        ad = q_abs(f"|{de}|", d_iv[i][k])
        et = q_mul(f"(|{ee}| ^ 2 * |{ee}|)", q_sq(f"(|{ee}| ^ 2)", ae), ae)
        etaB = emit(f"(((6 : ℝ) / 6) * |{ee}| ^ 3)", et[1], et[2],
                    f"by simpa only [div_self (by norm_num : (6 : ℝ) ≠ 0), one_mul, show |{ee}| ^ 3 = |{ee}| ^ 2 * |{ee}| by ring] using {et[0]}")
        e2ad = q_mul(f"({ee} ^ 2 * |{de}|)", q_sq(f"({ee} ^ 2)", e0_iv[i][k]), ad)
        x1 = q_scale(f"(((3 : ℝ) / (1 : ℝ)) * ({ee} ^ 2 * |{de}|))", Fraction(3), e2ad)
        x1b = emit(f"(((6 : ℝ) / 2) * {ee} ^ 2 * |{de}|)", x1[1], x1[2],
                   f"by rw [show (6 : ℝ) / 2 * {ee} ^ 2 * |{de}| = ((3 : ℝ) / (1 : ℝ)) * ({ee} ^ 2 * |{de}|) by ring]; exact {x1[0]}")
        dsq = q_sq(f"({de} ^ 2)", d_iv[i][k])
        x2b = emit(f"(((2 : ℝ) / 2) * {de} ^ 2)", dsq[1], dsq[2], f"by simpa only [div_self (by norm_num : (2 : ℝ) ≠ 0), one_mul] using {dsq[0]}")
        xi = q_add(f"(((6 : ℝ) / 2) * {ee} ^ 2 * |{de}| + ((2 : ℝ) / 2) * {de} ^ 2)", x1b, x2b)
        sd = q_mul(f"({se} * {de})", sv_iv[i][k], d_iv[i][k])
        asd = q_abs(f"|{se} * {de}|", sd)
        arsd = q_abs(f"|{re} + {se} * {de}|", q_add(f"({re} + {se} * {de})", r0_iv[i][k], sd))
        t1r = q_mul(f"(|{se} * {de}| * (((6 : ℝ) / 6) * |{ee}| ^ 3))", asd, etaB)
        t1 = emit(f"(2 * |{se} * {de}| * (((6 : ℝ) / 6) * |{ee}| ^ 3))", 2*t1r[1], 2*t1r[2],
                  f"by rw [show 2 * |{se} * {de}| * (((6 : ℝ) / 6) * |{ee}| ^ 3) = |{se} * {de}| * (((6 : ℝ) / 6) * |{ee}| ^ 3) + |{se} * {de}| * (((6 : ℝ) / 6) * |{ee}| ^ 3) by ring, show ({2*t1r[1]} : ℤ) = {t1r[1]} + {t1r[1]} by norm_num, show ({2*t1r[2]} : ℤ) = {t1r[2]} + {t1r[2]} by norm_num]; exact qadd {t1r[0]} {t1r[0]}")
        t2r = q_mul(f"(|{re} + {se} * {de}| * (((6 : ℝ) / 2) * {ee} ^ 2 * |{de}| + ((2 : ℝ) / 2) * {de} ^ 2))", arsd, xi)
        t2 = emit(f"(2 * |{re} + {se} * {de}| * (((6 : ℝ) / 2) * {ee} ^ 2 * |{de}| + ((2 : ℝ) / 2) * {de} ^ 2))", 2*t2r[1], 2*t2r[2],
                  f"by rw [show 2 * |{re} + {se} * {de}| * (((6 : ℝ) / 2) * {ee} ^ 2 * |{de}| + ((2 : ℝ) / 2) * {de} ^ 2) = |{re} + {se} * {de}| * (((6 : ℝ) / 2) * {ee} ^ 2 * |{de}| + ((2 : ℝ) / 2) * {de} ^ 2) + |{re} + {se} * {de}| * (((6 : ℝ) / 2) * {ee} ^ 2 * |{de}| + ((2 : ℝ) / 2) * {de} ^ 2) by ring, show ({2*t2r[1]} : ℤ) = {t2r[1]} + {t2r[1]} by norm_num, show ({2*t2r[2]} : ℤ) = {t2r[2]} + {t2r[2]} by norm_num]; exact qadd {t2r[0]} {t2r[0]}")
        t3r = q_mul(f"((((6 : ℝ) / 6) * |{ee}| ^ 3) * (((6 : ℝ) / 2) * {ee} ^ 2 * |{de}| + ((2 : ℝ) / 2) * {de} ^ 2))", etaB, xi)
        t3 = emit(f"(2 * (((6 : ℝ) / 6) * |{ee}| ^ 3) * (((6 : ℝ) / 2) * {ee} ^ 2 * |{de}| + ((2 : ℝ) / 2) * {de} ^ 2))", 2*t3r[1], 2*t3r[2],
                  f"by rw [show 2 * (((6 : ℝ) / 6) * |{ee}| ^ 3) * (((6 : ℝ) / 2) * {ee} ^ 2 * |{de}| + ((2 : ℝ) / 2) * {de} ^ 2) = (((6 : ℝ) / 6) * |{ee}| ^ 3) * (((6 : ℝ) / 2) * {ee} ^ 2 * |{de}| + ((2 : ℝ) / 2) * {de} ^ 2) + (((6 : ℝ) / 6) * |{ee}| ^ 3) * (((6 : ℝ) / 2) * {ee} ^ 2 * |{de}| + ((2 : ℝ) / 2) * {de} ^ 2) by ring, show ({2*t3r[1]} : ℤ) = {t3r[1]} + {t3r[1]} by norm_num, show ({2*t3r[2]} : ℤ) = {t3r[2]} + {t3r[2]} by norm_num]; exact qadd {t3r[0]} {t3r[0]}")
        t4 = q_sq(f"((((6 : ℝ) / 2) * {ee} ^ 2 * |{de}| + ((2 : ℝ) / 2) * {de} ^ 2) ^ 2)", xi)
        t12 = emit("((_ + _))", t1[1]+t2[1], t1[2]+t2[2], f"qadd {t1[0]} {t2[0]}")
        lines.pop(); cnt[0] -= 1
        s12 = f"(2 * |{se} * {de}| * (((6 : ℝ) / 6) * |{ee}| ^ 3) + 2 * |{re} + {se} * {de}| * (((6 : ℝ) / 2) * {ee} ^ 2 * |{de}| + ((2 : ℝ) / 2) * {de} ^ 2))"
        s123 = f"({s12} + 2 * (((6 : ℝ) / 6) * |{ee}| ^ 3) * (((6 : ℝ) / 2) * {ee} ^ 2 * |{de}| + ((2 : ℝ) / 2) * {de} ^ 2))"
        s1234 = f"({s123} + (((6 : ℝ) / 2) * {ee} ^ 2 * |{de}| + ((2 : ℝ) / 2) * {de} ^ 2) ^ 2)"
        pk.append(q_add(s1234, q_add(s123, q_add(s12, t1, t2), t3), t4))
    R_i.append(emit(
        f"(∑ k : Fin 2, let e := res0 wYt wU wFirstA wFirstB {i} k; let d := preAct wCurvA wCurvB (wYt {i}) k - preAct wFirstA wFirstB (wYt {i}) k; let s := effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB {i} k; let r0 := secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB {i} k; let etaB := ((6 : ℝ) / 6) * |e| ^ 3; let xiB := ((6 : ℝ) / 2) * e ^ 2 * |d| + ((2 : ℝ) / 2) * d ^ 2; 2 * |s * d| * etaB + 2 * |r0 + s * d| * xiB + 2 * etaB * xiB + xiB ^ 2)",
        pk[0][1]+pk[1][1], pk[0][2]+pk[1][2],
        f"by rw [Fin.sum_univ_two]; dsimp only; exact qadd {pk[0][0]} {pk[1][0]}"
    ))

R_iv = emit("taylorRemBound psi2_d1 psi2_d2 2 6 wYt wU wFirstA wFirstB wCurvA wCurvB",
            R_i[0][1]+R_i[1][1]+R_i[2][1], R_i[0][2]+R_i[1][2]+R_i[2][2],
            f"by unfold taylorRemBound; rw [Fin.sum_univ_three]; exact qadd (qadd {R_i[0][0]} {R_i[1][0]}) {R_i[2][0]}")

assert gam_iv[1] > R_iv[2]
assert lam2_0_iv[1] > 0
assert A2c_iv[0][0][2] < A2f_iv[0][0][1]
assert b2f_iv[0][2] < b2c_iv[0][1]

footer = f"""
theorem witness_second_singular_value_pos : 0 < lam2Of2 wM0 := by
  have h := ({lam2_0_iv[0]}).1
  have hc : (0 : ℝ) < (({lam2_0_iv[1]} : ℤ) : ℝ) / QDr := div_pos (by norm_num) QDr_pos
  linarith

theorem witness_A_changed : wCurvA ≠ wFirstA := by
  intro heq
  have h00 := congrFun (congrFun heq 0) 0
  have hf := ({A2f_iv[0][0][0]}).1
  have hc := ({A2c_iv[0][0][0]}).2
  have hlt : (({A2c_iv[0][0][2]} : ℤ) : ℝ) / QDr < (({A2f_iv[0][0][1]} : ℤ) : ℝ) / QDr := by
    rw [div_lt_div_iff_of_pos_right QDr_pos]; exact_mod_cast (by norm_num : ({A2c_iv[0][0][2]} : ℤ) < {A2f_iv[0][0][1]})
  linarith

theorem witness_b_changed : wCurvB ≠ wFirstB := by
  intro heq
  have h0 := congrFun heq 0
  have hf := ({b2f_iv[0][0]}).2
  have hc := ({b2c_iv[0][0]}).1
  have hlt : (({b2f_iv[0][2]} : ℤ) : ℝ) / QDr < (({b2c_iv[0][1]} : ℤ) : ℝ) / QDr := by
    rw [div_lt_div_iff_of_pos_right QDr_pos]; exact_mod_cast (by norm_num : ({b2f_iv[0][2]} : ℤ) < {b2c_iv[0][1]})
  linarith

theorem witness_margin :
    taylorRemBound psi2_d1 psi2_d2 2 6 wYt wU wFirstA wFirstB wCurvA wCurvB <
      totalGain psi2_d1 psi2_d2 wW wYt wU wFirstA wFirstB wCurvA wCurvB := by
  have hR := ({R_iv[0]}).2
  have hG := ({gam_iv[0]}).1
  have hlt : (({R_iv[2]} : ℤ) : ℝ) / QDr < (({gam_iv[1]} : ℤ) : ℝ) / QDr := by
    rw [div_lt_div_iff_of_pos_right QDr_pos]; exact_mod_cast (by norm_num : ({R_iv[2]} : ℤ) < {gam_iv[1]})
  linarith

/-- **Main Concrete Witness Theorem (`n = 2, r = 1, N = 3`):**
For `ψ₁ = ψ₂ = t² / (1 + t²)`, full-rank `A₁, A₂`, rank-1 `Ã₁`, full-rank positive-definite
covariance `Σ_{{ỹỹ}}`, nonzero drift `δ_i ≠ 0`, high curvature `|ψ₂''(u_{{i,k}})| ≥ 1/10`,
and strictly distinct updated parameters `(wCurvA, wCurvB) ≠ (wFirstA, wFirstB)`,
the closed-form curvature-coupled update preserves `rank ≤ 1` and strictly beats optimal
first-order cross-covariant alignment on the true nonlinear output objective `L_out`. -/
theorem witness_strict_improvement :
    wFirstA.rank ≤ 1 ∧
    wCurvA.rank ≤ 1 ∧
    outputLoss psi2 wU wYt wCurvA wCurvB < outputLoss psi2 wU wYt wFirstA wFirstB :=
  closedFormCurvUpdate2_dominates (by norm_num : 0 < 3) psi2_hasTaylorBounds
    wYt wU witness_cov_det_pos witness_cov_tr_pos witness_margin

end CurvComp.Witness

end

#print axioms CurvComp.psi2_taylor2_bound
#print axioms CurvComp.arctan_taylor2_bound
#print axioms CurvComp.curvBiasNum_decomp
#print axioms CurvComp.res0_cov_expansion
#print axioms CurvComp.strict_dominance_theorem
#print axioms CurvComp.closedFormRRR2_isRankLeROpt
#print axioms CurvComp.closedFormCurvUpdate2_dominates
#print axioms CurvComp.Witness.witness_curv_rank_le_one
#print axioms CurvComp.Witness.witness_first_aligned
#print axioms CurvComp.Witness.witness_drift_nonzero
#print axioms CurvComp.Witness.witness_high_curvature
#print axioms CurvComp.Witness.witness_second_singular_value_pos
#print axioms CurvComp.Witness.witness_A_changed
#print axioms CurvComp.Witness.witness_b_changed
#print axioms CurvComp.Witness.witness_strict_improvement
"""

with open(r"C:\lean\proj\Witness.lean", "w", encoding="utf-8") as f:
    f.write(header + "\n" + "\n".join(lines) + "\n" + footer)

print(f"Wrote fixed-point Witness.lean: {cnt[0]} lemmas, D=10^15")
print(f"Gam.lo = {gam_iv[1]/D:.6e}, R.hi = {R_iv[2]/D:.6e}, ratio = {gam_iv[1]/R_iv[2]:.2f}x")
print(f"lam2(M0).lo = {lam2_0_iv[1]/D:.6e}")
print(f"A2c[0][0].hi = {A2c_iv[0][0][2]/D:.6f} < A2f[0][0].lo = {A2f_iv[0][0][1]/D:.6f}")
print(f"b2f[0].hi = {b2f_iv[0][2]/D:.6f} < b2c[0].lo = {b2c_iv[0][1]/D:.6f}")
