import CurvComp

/-!
# Concrete Finite Witness (`n = 2, r = 1, N = 3`)

Instantiates `CurvComp.closedFormCurvUpdate2_dominates` on:
- `ψ₁(t) = ψ₂(t) = t² / (1 + t²)` (`C^∞`, `|ψ₂''(u_{i,k})| ≥ 1/10` everywhere on the ensemble)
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

private abbrev QDen : ℤ := 1000000000000000
private abbrev QDr : ℝ := ((QDen : ℤ) : ℝ)
private lemma QDr_pos : (0 : ℝ) < QDr := by unfold QDr QDen; norm_num

/-- Fixed-point certified enclosure `(lo : ℝ) / 10^15 ≤ x ≤ (hi : ℝ) / 10^15`. -/
private def QIv (x : ℝ) (lo hi : ℤ) : Prop :=
  ((lo : ℝ) / QDr) ≤ x ∧ x ≤ ((hi : ℝ) / QDr)

private lemma qpt {num den lo hi : ℤ} (hden : (0 : ℤ) < den)
    (h1 : lo * den ≤ num * QDen) (h2 : num * QDen ≤ hi * den) :
    QIv ((num : ℝ) / (den : ℝ)) lo hi := by
  have hdenr : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hr1 : (lo : ℝ) * (den : ℝ) ≤ (num : ℝ) * QDr := by exact_mod_cast h1
  have hr2 : (num : ℝ) * QDr ≤ (hi : ℝ) * (den : ℝ) := by exact_mod_cast h2
  constructor
  · rw [div_le_div_iff₀ QDr_pos hdenr]; exact hr1
  · rw [div_le_div_iff₀ hdenr QDr_pos]; exact hr2

private lemma qadd {x y : ℝ} {a1 a2 b1 b2 : ℤ} (ha : QIv x a1 a2) (hb : QIv y b1 b2) :
    QIv (x + y) (a1 + b1) (a2 + b2) := by
  constructor
  · push_cast; rw [add_div]; exact add_le_add ha.1 hb.1
  · push_cast; rw [add_div]; exact add_le_add ha.2 hb.2

private lemma qsub {x y : ℝ} {a1 a2 b1 b2 : ℤ} (ha : QIv x a1 a2) (hb : QIv y b1 b2) :
    QIv (x - y) (a1 - b2) (a2 - b1) := by
  constructor
  · push_cast; rw [sub_div]; exact sub_le_sub ha.1 hb.2
  · push_cast; rw [sub_div]; exact sub_le_sub ha.2 hb.1

private lemma qneg {x : ℝ} {a1 a2 : ℤ} (ha : QIv x a1 a2) : QIv (-x) (-a2) (-a1) := by
  constructor
  · push_cast; rw [neg_div]; exact neg_le_neg ha.2
  · push_cast; rw [neg_div]; exact neg_le_neg ha.1

private lemma qmul_gen {x y : ℝ} {a1 a2 b1 b2 l h : ℤ}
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

private lemma qmul_pp {x y : ℝ} {a1 a2 b1 b2 l h : ℤ}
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

private lemma qmul_nn {x y : ℝ} {a1 a2 b1 b2 l h : ℤ}
    (ha : QIv x a1 a2) (hb : QIv y b1 b2) (ha0 : a2 ≤ 0) (hb0 : b2 ≤ 0)
    (hl : l * QDen ≤ a2 * b2) (hh : a1 * b1 ≤ h * QDen) : QIv (x * y) l h := by
  have hl' : l * QDen ≤ (-a2) * (-b2) := by rwa [neg_mul_neg]
  have hh' : (-a1) * (-b1) ≤ h * QDen := by rwa [neg_mul_neg]
  have := qmul_pp (qneg ha) (qneg hb) (by omega) (by omega) hl' hh'
  simpa only [neg_mul_neg] using this

private lemma qmul_pn {x y : ℝ} {a1 a2 b1 b2 l h : ℤ}
    (ha : QIv x a1 a2) (hb : QIv y b1 b2) (ha0 : 0 ≤ a1) (hb0 : b2 ≤ 0)
    (hl : (-h) * QDen ≤ a1 * (-b2)) (hh : a2 * (-b1) ≤ (-l) * QDen) : QIv (x * y) l h := by
  have := qneg (qmul_pp ha (qneg hb) ha0 (by omega) hl hh)
  simpa only [mul_neg, neg_neg] using this

private lemma qmul_np {x y : ℝ} {a1 a2 b1 b2 l h : ℤ}
    (ha : QIv x a1 a2) (hb : QIv y b1 b2) (ha0 : a2 ≤ 0) (hb0 : 0 ≤ b1)
    (hl : (-h) * QDen ≤ (-a2) * b1) (hh : (-a1) * b2 ≤ (-l) * QDen) : QIv (x * y) l h := by
  have := qneg (qmul_pp (qneg ha) hb (by omega) hb0 hl hh)
  simpa only [neg_mul, neg_neg] using this

private lemma qsq_pos {x : ℝ} {a1 a2 l h : ℤ}
    (ha : QIv x a1 a2) (ha0 : 0 ≤ a1) (hl : l * QDen ≤ a1 * a1) (hh : a2 * a2 ≤ h * QDen) :
    QIv (x ^ 2) l h := by
  simpa only [sq] using qmul_pp ha ha ha0 ha0 hl hh

private lemma qsq_neg {x : ℝ} {a1 a2 l h : ℤ}
    (ha : QIv x a1 a2) (ha0 : a2 ≤ 0) (hl : l * QDen ≤ a2 * a2) (hh : a1 * a1 ≤ h * QDen) :
    QIv (x ^ 2) l h := by
  simpa only [sq] using qmul_nn ha ha ha0 ha0 hl hh

private lemma qsq_mix {x : ℝ} {a1 a2 l h : ℤ}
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

private lemma qabs_pos {x : ℝ} {a1 a2 : ℤ} (ha : QIv x a1 a2) (ha0 : 0 ≤ a1) :
    QIv |x| a1 a2 := by
  have h0 : 0 ≤ (a1 : ℝ) / QDr := div_nonneg (by exact_mod_cast ha0) QDr_pos.le
  rw [QIv, abs_of_nonneg (h0.trans ha.1)]; exact ha

private lemma qabs_neg {x : ℝ} {a1 a2 : ℤ} (ha : QIv x a1 a2) (ha0 : a2 ≤ 0) :
    QIv |x| (-a2) (-a1) := by
  have h0 : (a2 : ℝ) / QDr ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ha0) QDr_pos.le
  rw [QIv, abs_of_nonpos (ha.2.trans h0)]; exact qneg ha

private lemma qabs_mix {x : ℝ} {a1 a2 h : ℤ} (ha : QIv x a1 a2)
    (h1 : -a1 ≤ h) (h2 : a2 ≤ h) : QIv |x| 0 h := by
  constructor
  · simp [abs_nonneg]
  · apply abs_le.mpr; constructor
    · have : -((h : ℝ) / QDr) ≤ (a1 : ℝ) / QDr := by
        rw [← neg_div, div_le_div_iff_of_pos_right QDr_pos]
        exact_mod_cast (by omega : -h ≤ a1)
      exact this.trans ha.1
    · exact ha.2.trans (by rw [div_le_div_iff_of_pos_right QDr_pos]; exact_mod_cast h2)

private lemma qdiv_pos {x y : ℝ} {a1 a2 b1 b2 l h : ℤ}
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

private lemma qsqrt {x : ℝ} {a1 a2 l h : ℤ} (ha : QIv x a1 a2)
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

private lemma qscale_pos {x : ℝ} {a1 a2 l h : ℤ} (ha : QIv x a1 a2) {p q : ℤ}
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

private lemma qscale_neg {x : ℝ} {a1 a2 l h : ℤ} (ha : QIv x a1 a2) {p q : ℤ}
    (hp : p ≤ 0) (hq : 0 < q) (hl : l * q ≤ p * a2) (hh : p * a1 ≤ h * q) :
    QIv (((p : ℝ) / (q : ℝ)) * x) l h := by
  have := qneg (qscale_pos ha (p := -p) (q := q) (l := -h) (h := -l) (by omega) hq (by linarith) (by linarith))
  simpa only [Int.cast_neg, neg_div, neg_mul, neg_neg] using this

def wA1 : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), (0 : ℝ); (1 / 2 : ℝ), (1 / 50 : ℝ)]
def wA1t : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), (0 : ℝ); (1 / 2 : ℝ), (0 : ℝ)]
def wA2 : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), (1 : ℝ); (1 : ℝ), (-1 : ℝ)]
def wb2 : Fin 2 → ℝ := ![(4 / 5 : ℝ), (1 : ℝ)]
def wX : Fin 3 → Fin 2 → ℝ
  | 0 => ![(1 : ℝ), (1 : ℝ)]
  | 1 => ![(2 : ℝ), (-1 : ℝ)]
  | 2 => ![(3 : ℝ), (1 : ℝ)]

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
  | 0, 0 => (1 / 2 : ℝ) | 0, 1 => (169 / 794 : ℝ)
  | 1, 0 => (4 / 5 : ℝ) | 1, 1 => (2401 / 4901 : ℝ)
  | 2, 0 => (9 / 10 : ℝ) | 2, 1 => (1444 / 2069 : ℝ) := by
  fin_cases i <;> fin_cases k <;>
    simp [wY, mapVec, psi2, wA1, wX, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

lemma wYt_eval (i : Fin 3) (k : Fin 2) : wYt i k = match i, k with
  | 0, 0 => (1 / 2 : ℝ) | 0, 1 => (1 / 5 : ℝ)
  | 1, 0 => (4 / 5 : ℝ) | 1, 1 => (1 / 2 : ℝ)
  | 2, 0 => (9 / 10 : ℝ) | 2, 1 => (9 / 13 : ℝ) := by
  fin_cases i <;> fin_cases k <;>
    simp [wYt, mapVec, psi2, wA1t, wX, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

lemma wU_eval (i : Fin 3) (k : Fin 2) : wU i k = match i, k with
  | 0, 0 => (3003 / 1985 : ℝ) | 0, 1 => (511 / 397 : ℝ)
  | 1, 0 => (51213 / 24505 : ℝ) | 1, 1 => (32104 / 24505 : ℝ)
  | 2, 0 => (49613 / 20690 : ℝ) | 2, 1 => (24871 / 20690 : ℝ) := by
  fin_cases i <;> fin_cases k <;>
    simp [wU, preAct, wA2, wb2, wY_eval, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

lemma wCov_eval (r c : Fin 2) : covMat (centered wYt) r c = match r, c with
  | 0, 0 => (13 / 450 : ℝ) | 0, 1 => (199 / 5850 : ℝ)
  | 1, 0 => (199 / 5850 : ℝ) | 1, 1 => (3121 / 76050 : ℝ) := by
  fin_cases r <;> fin_cases c <;>
    simp [covMat, crossCovMat, Matrix.of_apply, centered, meanVec, wYt_eval, Fin.sum_univ_three] <;> norm_num

lemma wCovU_eval (r c : Fin 2) :
    crossCovMat (centered wU) (centered wYt) r c = match r, c with
  | 0, 0 => (224610340043 / 3623082383700 : ℝ) | 0, 1 => (3496292933639 / 47100070988100 : ℝ)
  | 1, 0 => (-15276691207 / 3623082383700 : ℝ) | 1, 1 => (-291877847611 / 47100070988100 : ℝ) := by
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

private theorem iv0 : QIv ((wS 0 0 * wS 1 1 - wS 0 1 ^ 2)) (28402366863) (28402366864) :=
  by simp only [wS, wCov_eval]; norm_num; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := 3) (den := 105625) (lo := 28402366863) (hi := 28402366864) (by norm_num) (by norm_num) (by norm_num)
private theorem iv1 : QIv (wdS) (5329387100126) (5329387100221) :=
  qsqrt iv0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv2 : QIv ((wS 0 0 + wS 1 1)) (69927679158448) (69927679158449) :=
  by simp only [wS, wCov_eval]; norm_num; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := 2659) (den := 38025) (lo := 69927679158448) (hi := 69927679158449) (by norm_num) (by norm_num) (by norm_num)
private theorem iv3 : QIv ((2 * wdS)) (10658774200252) (10658774200442) :=
  by simpa only [two_mul] using qadd iv1 iv1
private theorem iv4 : QIv ((wS 0 0 + wS 1 1 + 2 * wdS)) (80586453358700) (80586453358891) :=
  qadd iv2 iv3
private theorem iv5 : QIv (wsS) (283877532324592) (283877532324929) :=
  qsqrt iv4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv6 : QIv ((wdS * wsS)) (1512893258786) (1512893258816) :=
  qmul_pp iv1 iv5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv7 : QIv (wS 0 0) (28888888888888) (28888888888889) :=
  by simp only [wS, wCov_eval]; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := 13) (den := 450) (lo := 28888888888888) (hi := 28888888888889) (by norm_num) (by norm_num) (by norm_num)
private theorem iv8 : QIv (wS 0 1) (34017094017094) (34017094017095) :=
  by simp only [wS, wCov_eval]; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := 199) (den := 5850) (lo := 34017094017094) (hi := 34017094017095) (by norm_num) (by norm_num) (by norm_num)
private theorem iv9 : QIv (wS 1 1) (41038790269559) (41038790269560) :=
  by simp only [wS, wCov_eval]; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := 3121) (den := 76050) (lo := 41038790269559) (hi := 41038790269560) (by norm_num) (by norm_num) (by norm_num)
private theorem iv10 : QIv ((wS 1 1 + wdS)) (46368177369685) (46368177369781) :=
  qadd iv9 iv1
private theorem iv11 : QIv (((wS 1 1 + wdS) / (wdS * wsS))) (30648677360075643) (30648677360746848) :=
  qdiv_pos iv10 iv6 (by norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)
private theorem iv12 : QIv (wSmh 0 0) (30648677360075643) (30648677360746848) :=
  by rw [wSmh_00]; exact iv11
private theorem iv13 : QIv ((-wS 0 1)) (-34017094017095) (-34017094017094) :=
  qneg iv8
private theorem iv14 : QIv ((-wS 0 1 / (wdS * wsS))) (-22484794495278233) (-22484794494831708) :=
  qdiv_pos iv13 iv6 (by norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)
private theorem iv15 : QIv (wSmh 0 1) (-22484794495278233) (-22484794494831708) :=
  by rw [wSmh_01]; exact iv14
private theorem iv16 : QIv ((-wS 0 1)) (-34017094017095) (-34017094017094) :=
  qneg iv8
private theorem iv17 : QIv ((-wS 0 1 / (wdS * wsS))) (-22484794495278233) (-22484794494831708) :=
  qdiv_pos iv16 iv6 (by norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)
private theorem iv18 : QIv (wSmh 1 0) (-22484794495278233) (-22484794494831708) :=
  by rw [wSmh_10]; exact iv17
private theorem iv19 : QIv ((wS 0 0 + wdS)) (34218275989014) (34218275989110) :=
  qadd iv7 iv1
private theorem iv20 : QIv (((wS 0 0 + wdS) / (wdS * wsS))) (22617772793695599) (22617772794207555) :=
  qdiv_pos iv19 iv6 (by norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)
private theorem iv21 : QIv (wSmh 1 1) (22617772793695599) (22617772794207555) :=
  by rw [wSmh_11]; exact iv20

private lemma wM0_entry (r c : Fin 2) : wM0 r c = wCovUY r 0 * wSmh 0 c + wCovUY r 1 * wSmh 1 c := by
  simp [wM0, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]

private theorem iv22 : QIv (wCovUY 0 0) (61994267934261) (61994267934262) :=
  by simp only [wCovUY, wCovU_eval]; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := 224610340043) (den := 3623082383700) (lo := 61994267934261) (hi := 61994267934262) (by norm_num) (by norm_num) (by norm_num)
private theorem iv23 : QIv (wCovUY 0 1) (74231160596814) (74231160596815) :=
  by simp only [wCovUY, wCovU_eval]; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := 3496292933639) (den := 47100070988100) (lo := 74231160596814) (hi := 74231160596815) (by norm_num) (by norm_num) (by norm_num)
private theorem iv24 : QIv (wCovUY 1 0) (-4216490156484) (-4216490156483) :=
  by simp only [wCovUY, wCovU_eval]; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := -15276691207) (den := 3623082383700) (lo := -4216490156484) (hi := -4216490156483) (by norm_num) (by norm_num) (by norm_num)
private theorem iv25 : QIv (wCovUY 1 1) (-6196972562627) (-6196972562626) :=
  by simp only [wCovUY, wCovU_eval]; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := -291877847611) (den := 47100070988100) (lo := -6196972562627) (hi := -6196972562626) (by norm_num) (by norm_num) (by norm_num)
private theorem iv26 : QIv ((wCovUY 0 0 * wSmh 0 0)) (1900042316091248) (1900042316132891) :=
  qmul_pp iv22 iv12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv27 : QIv ((wCovUY 0 1 * wSmh 1 0)) (-1669072391165381) (-1669072391132211) :=
  qmul_pn iv23 iv18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv28 : QIv ((wCovUY 0 0 * wSmh 0 0 + wCovUY 0 1 * wSmh 1 0)) (230969924925867) (230969925000680) :=
  qadd iv26 iv27
private theorem iv29 : QIv (wM0 0 0) (230969924925867) (230969925000680) :=
  by rw [wM0_entry]; exact iv28
private theorem iv30 : QIv ((wCovUY 0 0 * wSmh 0 1)) (-1393928374387099) (-1393928374359393) :=
  qmul_pn iv22 iv15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv31 : QIv ((wCovUY 0 1 * wSmh 1 1)) (1678943524591068) (1678943524629095) :=
  qmul_pp iv23 iv21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv32 : QIv ((wCovUY 0 0 * wSmh 0 1 + wCovUY 0 1 * wSmh 1 1)) (285015150203969) (285015150269702) :=
  qadd iv30 iv31
private theorem iv33 : QIv (wM0 0 1) (285015150203969) (285015150269702) :=
  by rw [wM0_entry]; exact iv32
private theorem iv34 : QIv ((wCovUY 1 0 * wSmh 0 0)) (-129229846400844) (-129229846397982) :=
  qmul_np iv24 iv12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv35 : QIv ((wCovUY 1 1 * wSmh 1 0)) (139337654560756) (139337654563546) :=
  qmul_nn iv25 iv18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv36 : QIv ((wCovUY 1 0 * wSmh 0 0 + wCovUY 1 1 * wSmh 1 0)) (10107808159912) (10107808165564) :=
  qadd iv34 iv35
private theorem iv37 : QIv (wM0 1 0) (10107808159912) (10107808165564) :=
  by rw [wM0_entry]; exact iv36
private theorem iv38 : QIv ((wCovUY 1 0 * wSmh 0 1)) (94806914658001) (94806914659907) :=
  qmul_nn iv24 iv15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv39 : QIv ((wCovUY 1 1 * wSmh 1 1)) (-140161717433436) (-140161717430240) :=
  qmul_np iv25 iv21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv40 : QIv ((wCovUY 1 0 * wSmh 0 1 + wCovUY 1 1 * wSmh 1 1)) (-45354802775435) (-45354802770333) :=
  qadd iv38 iv39
private theorem iv41 : QIv (wM0 1 1) (-45354802775435) (-45354802770333) :=
  by rw [wM0_entry]; exact iv40
private theorem iv42 : QIv ((wM0 0 0 ^ 2)) (53347106220260) (53347106254820) :=
  qsq_pos iv29 (by norm_num) (by norm_num) (by norm_num)
private theorem iv43 : QIv ((wM0 1 0 ^ 2)) (102167785797) (102167785912) :=
  qsq_pos iv37 (by norm_num) (by norm_num) (by norm_num)
private theorem iv44 : QIv ((wM0 0 0 ^ 2 + wM0 1 0 ^ 2)) (53449274006057) (53449274040732) :=
  qadd iv42 iv43
private theorem iv45 : QIv ((wM0 0 0 * wM0 0 1)) (65829927845345) (65829927881851) :=
  qmul_pp iv29 iv33 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv46 : QIv ((wM0 1 0 * wM0 1 1)) (-458437645842) (-458437645533) :=
  qmul_pn iv37 iv41 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv47 : QIv ((wM0 0 0 * wM0 0 1 + wM0 1 0 * wM0 1 1)) (65371490199503) (65371490236318) :=
  qadd iv45 iv46
private theorem iv48 : QIv ((wM0 0 1 ^ 2)) (81233635845791) (81233635883261) :=
  qsq_pos iv33 (by norm_num) (by norm_num) (by norm_num)
private theorem iv49 : QIv ((wM0 1 1 ^ 2)) (2057058134335) (2057058134799) :=
  qsq_neg iv41 (by norm_num) (by norm_num) (by norm_num)
private theorem iv50 : QIv ((wM0 0 1 ^ 2 + wM0 1 1 ^ 2)) (83290693980126) (83290694018060) :=
  qadd iv48 iv49

private def p0 : ℝ := wM0 0 0 ^ 2 + wM0 1 0 ^ 2
private def q0 : ℝ := wM0 0 0 * wM0 0 1 + wM0 1 0 * wM0 1 1
private def w0 : ℝ := wM0 0 1 ^ 2 + wM0 1 1 ^ 2
private def del0 : ℝ := Real.sqrt ((p0 - w0) ^ 2 + 4 * q0 ^ 2)
private def lam1_0 : ℝ := (p0 + w0 + del0) / 2
private def nrm0 : ℝ := Real.sqrt (q0 ^ 2 + (lam1_0 - p0) ^ 2)

private theorem iv51 : QIv (p0) (53449274006057) (53449274040732) :=
  iv44
private theorem iv52 : QIv (q0) (65371490199503) (65371490236318) :=
  iv47
private theorem iv53 : QIv (w0) (83290693980126) (83290694018060) :=
  iv50
private theorem iv54 : QIv ((p0 - w0)) (-29841420012003) (-29841419939394) :=
  qsub iv51 iv53
private theorem iv55 : QIv (((p0 - w0) ^ 2)) (890510343999) (890510348333) :=
  qsq_neg iv54 (by norm_num) (by norm_num) (by norm_num)
private theorem iv56 : QIv ((q0 ^ 2)) (4273431730903) (4273431735718) :=
  qsq_pos iv52 (by norm_num) (by norm_num) (by norm_num)
private theorem iv57 : QIv ((((4 : ℝ) / (1 : ℝ)) * q0 ^ 2)) (17093726923612) (17093726942872) :=
  by simpa only [Int.cast_ofNat, Int.cast_one] using qscale_pos iv56 (p := 4) (q := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv58 : QIv ((q0 ^ 2)) (4273431730903) (4273431735718) :=
  qsq_pos iv52 (by norm_num) (by norm_num) (by norm_num)
private theorem iv59 : QIv ((((4 : ℝ) / (1 : ℝ)) * q0 ^ 2)) (17093726923612) (17093726942872) :=
  by simpa only [Int.cast_ofNat, Int.cast_one] using qscale_pos iv58 (p := 4) (q := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv60 : QIv ((4 * q0 ^ 2)) (17093726923612) (17093726942872) :=
  by simpa only [div_one] using iv59
private theorem iv61 : QIv ((p0 - w0)) (-29841420012003) (-29841419939394) :=
  qsub iv51 iv53
private theorem iv62 : QIv (((p0 - w0) ^ 2)) (890510343999) (890510348333) :=
  qsq_neg iv61 (by norm_num) (by norm_num) (by norm_num)
private theorem iv63 : QIv (((p0 - w0) ^ 2 + 4 * q0 ^ 2)) (17984237267611) (17984237291205) :=
  qadd iv62 iv60
private theorem iv64 : QIv (del0) (134105321548441) (134105321636411) :=
  qsqrt iv63 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv65 : QIv ((p0 + w0)) (136739967986183) (136739968058792) :=
  qadd iv51 iv53
private theorem iv66 : QIv ((p0 + w0 + del0)) (270845289534624) (270845289695203) :=
  qadd iv65 iv64
private theorem iv67 : QIv ((((1 : ℝ) / (2 : ℝ)) * (p0 + w0 + del0))) (135422644767312) (135422644847602) :=
  by simpa only [Int.cast_ofNat, Int.cast_one] using qscale_pos iv66 (p := 1) (q := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv68 : QIv (lam1_0) (135422644767312) (135422644847602) :=
  by change QIv ((p0 + w0 + del0) / 2) _ _; rw [div_eq_inv_mul]; simpa only [one_div] using iv67
private theorem iv69 : QIv ((p0 + w0)) (136739967986183) (136739968058792) :=
  qadd iv51 iv53
private theorem iv70 : QIv ((p0 + w0 - del0)) (2634646349772) (2634646510351) :=
  qsub iv69 iv64
private theorem iv71 : QIv ((((1 : ℝ) / (2 : ℝ)) * (p0 + w0 - del0))) (1317323174886) (1317323255176) :=
  by simpa only [Int.cast_ofNat, Int.cast_one] using qscale_pos iv70 (p := 1) (q := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv72 : QIv (lam2Of2 wM0) (1317323174886) (1317323255176) :=
  by change QIv ((p0 + w0 - del0) / 2) _ _; rw [div_eq_inv_mul]; simpa only [one_div] using iv71
private theorem iv73 : QIv ((lam1_0 - p0)) (81973370726580) (81973370841545) :=
  qsub iv68 iv51
private theorem iv74 : QIv (((lam1_0 - p0) ^ 2)) (6719633508277) (6719633527126) :=
  qsq_pos iv73 (by norm_num) (by norm_num) (by norm_num)
private theorem iv75 : QIv ((q0 ^ 2 + (lam1_0 - p0) ^ 2)) (10993065239180) (10993065262844) :=
  qadd iv58 iv74
private theorem iv76 : QIv (nrm0) (104847819429781) (104847819542631) :=
  qsqrt iv75 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv77 : QIv ((q0 / nrm0)) (623489267441780) (623489268463984) :=
  qdiv_pos iv52 iv76 (by norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)
private theorem iv78 : QIv (((lam1_0 - p0) / nrm0)) (781831907274425) (781831909212423) :=
  qdiv_pos iv73 iv76 (by norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)

private lemma v0_0_eq : topRightSingVec2 wM0 0 = q0 / nrm0 := by
  have hqne : q0 ≠ 0 := by have h := (iv52).1; have hpos : (0 : ℝ) < (65371490199503 : ℝ) / QDr := div_pos (by norm_num) QDr_pos; intro hz; linarith
  have heq : topRightSingVec2 wM0 =
      ![q0 / nrm0, (lam1_0 - p0) / nrm0] := by
    unfold topRightSingVec2; dsimp only
    exact if_pos hqne
  simpa using congrFun heq 0
private lemma v0_1_eq : topRightSingVec2 wM0 1 = (lam1_0 - p0) / nrm0 := by
  have hqne : q0 ≠ 0 := by have h := (iv52).1; have hpos : (0 : ℝ) < (65371490199503 : ℝ) / QDr := div_pos (by norm_num) QDr_pos; intro hz; linarith
  have heq : topRightSingVec2 wM0 =
      ![q0 / nrm0, (lam1_0 - p0) / nrm0] := by
    unfold topRightSingVec2; dsimp only
    exact if_pos hqne
  simpa using congrFun heq 1

private theorem iv79 : QIv (topRightSingVec2 wM0 0) (623489267441780) (623489268463984) :=
  by rw [v0_0_eq]; exact iv77
private theorem iv80 : QIv (topRightSingVec2 wM0 1) (781831907274425) (781831909212423) :=
  by rw [v0_1_eq]; exact iv78
private theorem iv81 : QIv ((wM0 0 0 * topRightSingVec2 wM0 0)) (144007269293111) (144007269575856) :=
  qmul_pp iv29 iv79 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv82 : QIv ((wM0 0 1 * topRightSingVec2 wM0 1)) (222833938486075) (222833939089827) :=
  qmul_pp iv33 iv80 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv83 : QIv ((wM0 0 0 * topRightSingVec2 wM0 0 + wM0 0 1 * topRightSingVec2 wM0 1)) (366841207779186) (366841208665683) :=
  qadd iv81 iv82
private theorem iv84 : QIv (((wM0.mulVec (topRightSingVec2 wM0)) 0)) (366841207779186) (366841208665683) :=
  by simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact iv83
private theorem iv85 : QIv ((wM0 1 0 * topRightSingVec2 wM0 0)) (6302109905065) (6302109918922) :=
  qmul_pp iv37 iv79 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv86 : QIv ((wM0 1 1 * topRightSingVec2 wM0 1)) (-35459832045872) (-35459831953984) :=
  qmul_np iv41 iv80 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv87 : QIv ((wM0 1 0 * topRightSingVec2 wM0 0 + wM0 1 1 * topRightSingVec2 wM0 1)) (-29157722140807) (-29157722035062) :=
  qadd iv85 iv86
private theorem iv88 : QIv (((wM0.mulVec (topRightSingVec2 wM0)) 1)) (-29157722140807) (-29157722035062) :=
  by simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact iv87
private theorem iv89 : QIv ((bestRank1Approx2 wM0 0 0)) (228721555905702) (228721556833411) :=
  qmul_pp iv84 iv79 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv90 : QIv ((bestRank1Approx2 wM0 0 1)) (286808161144854) (286808162548884) :=
  qmul_pp iv84 iv80 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv91 : QIv ((bestRank1Approx2 wM0 1 0)) (-18179526847648) (-18179526751911) :=
  qmul_np iv88 iv79 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv92 : QIv ((bestRank1Approx2 wM0 1 1)) (-22796437569633) (-22796437430450) :=
  qmul_np iv88 iv80 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma wFirstA_entry (r c : Fin 2) :
    wFirstA r c = bestRank1Approx2 wM0 r 0 * wSmh 0 c + bestRank1Approx2 wM0 r 1 * wSmh 1 c := by
  simp [wFirstA, closedFormRRR2, wM0, wCovUY, wSmh, wS, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]

private theorem iv93 : QIv ((bestRank1Approx2 wM0 0 0 * wSmh 0 0)) (7010013172248364) (7010013200834938) :=
  qmul_pp iv89 iv12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv94 : QIv ((bestRank1Approx2 wM0 0 1 * wSmh 1 0)) (-6448822594480012) (-6448822562782618) :=
  qmul_pn iv90 iv18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv95 : QIv ((bestRank1Approx2 wM0 0 0 * wSmh 0 0 + bestRank1Approx2 wM0 0 1 * wSmh 1 0)) (561190577768352) (561190638052320) :=
  qadd iv93 iv94
private theorem iv96 : QIv (wFirstA 0 0) (561190577768352) (561190638052320) :=
  by rw [wFirstA_entry]; exact iv95
private theorem iv97 : QIv ((bestRank1Approx2 wM0 0 0 * wSmh 0 1)) (-5142757202039348) (-5142757181077871) :=
  qmul_pn iv89 iv15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv98 : QIv ((bestRank1Approx2 wM0 0 1 * wSmh 1 1)) (6486961824151942) (6486961856054807) :=
  qmul_pp iv90 iv21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv99 : QIv ((bestRank1Approx2 wM0 0 0 * wSmh 0 1 + bestRank1Approx2 wM0 0 1 * wSmh 1 1)) (1344204622112594) (1344204674976936) :=
  qadd iv97 iv98
private theorem iv100 : QIv (wFirstA 0 1) (1344204622112594) (1344204674976936) :=
  by rw [wFirstA_entry]; exact iv99
private theorem iv101 : QIv ((bestRank1Approx2 wM0 1 0 * wSmh 0 0)) (-557178452924599) (-557178449978184) :=
  qmul_np iv91 iv12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv102 : QIv ((bestRank1Approx2 wM0 1 1 * wSmh 1 0)) (512573210837957) (512573213977638) :=
  qmul_nn iv92 iv18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv103 : QIv ((bestRank1Approx2 wM0 1 0 * wSmh 0 0 + bestRank1Approx2 wM0 1 1 * wSmh 1 0)) (-44605242086642) (-44605236000546) :=
  qadd iv101 iv102
private theorem iv104 : QIv (wFirstA 1 0) (-44605242086642) (-44605236000546) :=
  by rw [wFirstA_entry]; exact iv103
private theorem iv105 : QIv ((bestRank1Approx2 wM0 1 0 * wSmh 0 1)) (408762923030014) (408762925190759) :=
  qmul_nn iv91 iv15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv106 : QIv ((bestRank1Approx2 wM0 1 1 * wSmh 1 1)) (-515604645467297) (-515604642307616) :=
  qmul_np iv92 iv21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv107 : QIv ((bestRank1Approx2 wM0 1 0 * wSmh 0 1 + bestRank1Approx2 wM0 1 1 * wSmh 1 1)) (-106841722437283) (-106841717116857) :=
  qadd iv105 iv106
private theorem iv108 : QIv (wFirstA 1 1) (-106841722437283) (-106841717116857) :=
  by rw [wFirstA_entry]; exact iv107
private theorem iv109 : QIv (meanVec wYt 0) (733333333333333) (733333333333334) :=
  by simp only [meanVec, wYt_eval, Fin.sum_univ_three]; norm_num; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := 11) (den := 15) (lo := 733333333333333) (hi := 733333333333334) (by norm_num) (by norm_num) (by norm_num)
private theorem iv110 : QIv (meanVec wYt 1) (464102564102564) (464102564102565) :=
  by simp only [meanVec, wYt_eval, Fin.sum_univ_three]; norm_num; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := 181) (den := 390) (lo := 464102564102564) (hi := 464102564102565) (by norm_num) (by norm_num) (by norm_num)
private theorem iv111 : QIv (meanVec wU 0) (2000222689772010) (2000222689772011) :=
  by simp only [meanVec, wU_eval, Fin.sum_univ_three]; norm_num; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := 241565719693) (den := 120769412790) (lo := 2000222689772010) (hi := 2000222689772011) (by norm_num) (by norm_num) (by norm_num)
private theorem iv112 : QIv (meanVec wU 1) (1266443976894656) (1266443976894657) :=
  by simp only [meanVec, wU_eval, Fin.sum_univ_three]; norm_num; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := 152947695421) (den := 120769412790) (lo := 1266443976894656) (hi := 1266443976894657) (by norm_num) (by norm_num) (by norm_num)
private theorem iv113 : QIv ((wFirstA 0 0 * meanVec wYt 0)) (411539757030124) (411539801238369) :=
  qmul_pp iv96 iv109 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv114 : QIv ((wFirstA 0 1 * meanVec wYt 1)) (623848811800972) (623848836335451) :=
  qmul_pp iv100 iv110 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv115 : QIv ((wFirstA 0 0 * meanVec wYt 0 + wFirstA 0 1 * meanVec wYt 1)) (1035388568831096) (1035388637573820) :=
  qadd iv113 iv114
private theorem iv116 : QIv ((meanVec wU 0 - (wFirstA 0 0 * meanVec wYt 0 + wFirstA 0 1 * meanVec wYt 1))) (964834052198190) (964834120940915) :=
  qsub iv111 iv115
private theorem iv117 : QIv (wFirstB 0) (964834052198190) (964834120940915) :=
  by simp only [wFirstB, closedFormBias2, optBias, wFirstA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact iv116
private theorem iv118 : QIv ((wFirstA 1 0 * meanVec wYt 0)) (-32710510863538) (-32710506400400) :=
  qmul_np iv104 iv109 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv119 : QIv ((wFirstA 1 1 * meanVec wYt 1)) (-49585517336278) (-49585514867054) :=
  qmul_np iv108 iv110 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv120 : QIv ((wFirstA 1 0 * meanVec wYt 0 + wFirstA 1 1 * meanVec wYt 1)) (-82296028199816) (-82296021267454) :=
  qadd iv118 iv119
private theorem iv121 : QIv ((meanVec wU 1 - (wFirstA 1 0 * meanVec wYt 0 + wFirstA 1 1 * meanVec wYt 1))) (1348739998162110) (1348740005094473) :=
  qsub iv112 iv120
private theorem iv122 : QIv (wFirstB 1) (1348739998162110) (1348740005094473) :=
  by simp only [wFirstB, closedFormBias2, optBias, wFirstA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact iv121
private theorem iv123 : QIv (wYt 0 0) (500000000000000) (500000000000000) :=
  by simp only [wYt_eval]; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := 1) (den := 2) (lo := 500000000000000) (hi := 500000000000000) (by norm_num) (by norm_num) (by norm_num)
private theorem iv124 : QIv (wYt 0 1) (200000000000000) (200000000000000) :=
  by simp only [wYt_eval]; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := 1) (den := 5) (lo := 200000000000000) (hi := 200000000000000) (by norm_num) (by norm_num) (by norm_num)
private theorem iv125 : QIv (wYt 1 0) (800000000000000) (800000000000000) :=
  by simp only [wYt_eval]; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := 4) (den := 5) (lo := 800000000000000) (hi := 800000000000000) (by norm_num) (by norm_num) (by norm_num)
private theorem iv126 : QIv (wYt 1 1) (500000000000000) (500000000000000) :=
  by simp only [wYt_eval]; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := 1) (den := 2) (lo := 500000000000000) (hi := 500000000000000) (by norm_num) (by norm_num) (by norm_num)
private theorem iv127 : QIv (wYt 2 0) (900000000000000) (900000000000000) :=
  by simp only [wYt_eval]; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := 9) (den := 10) (lo := 900000000000000) (hi := 900000000000000) (by norm_num) (by norm_num) (by norm_num)
private theorem iv128 : QIv (wYt 2 1) (692307692307692) (692307692307693) :=
  by simp only [wYt_eval]; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := 9) (den := 13) (lo := 692307692307692) (hi := 692307692307693) (by norm_num) (by norm_num) (by norm_num)
private theorem iv129 : QIv (wU 0 0) (1512846347607052) (1512846347607053) :=
  by simp only [wU_eval]; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := 3003) (den := 1985) (lo := 1512846347607052) (hi := 1512846347607053) (by norm_num) (by norm_num) (by norm_num)
private theorem iv130 : QIv (wU 0 1) (1287153652392947) (1287153652392948) :=
  by simp only [wU_eval]; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := 511) (den := 397) (lo := 1287153652392947) (hi := 1287153652392948) (by norm_num) (by norm_num) (by norm_num)
private theorem iv131 : QIv (wU 1 0) (2089900020403999) (2089900020404000) :=
  by simp only [wU_eval]; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := 51213) (den := 24505) (lo := 2089900020403999) (hi := 2089900020404000) (by norm_num) (by norm_num) (by norm_num)
private theorem iv132 : QIv (wU 1 1) (1310099979596000) (1310099979596001) :=
  by simp only [wU_eval]; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := 32104) (den := 24505) (lo := 1310099979596000) (hi := 1310099979596001) (by norm_num) (by norm_num) (by norm_num)
private theorem iv133 : QIv (wU 2 0) (2397921701304978) (2397921701304979) :=
  by simp only [wU_eval]; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := 49613) (den := 20690) (lo := 2397921701304978) (hi := 2397921701304979) (by norm_num) (by norm_num) (by norm_num)
private theorem iv134 : QIv (wU 2 1) (1202078298695021) (1202078298695022) :=
  by simp only [wU_eval]; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := 24871) (den := 20690) (lo := 1202078298695021) (hi := 1202078298695022) (by norm_num) (by norm_num) (by norm_num)
private theorem iv135 : QIv ((wFirstA 0 0 * wYt 0 0)) (280595288884176) (280595319026160) :=
  qmul_pp iv96 iv123 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv136 : QIv ((wFirstA 0 1 * wYt 0 1)) (268840924422518) (268840934995388) :=
  qmul_pp iv100 iv124 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv137 : QIv ((wFirstA 0 0 * wYt 0 0 + wFirstA 0 1 * wYt 0 1)) (549436213306694) (549436254021548) :=
  qadd iv135 iv136
private theorem iv138 : QIv ((wFirstA 0 0 * wYt 0 0 + wFirstA 0 1 * wYt 0 1 + wFirstB 0)) (1514270265504884) (1514270374962463) :=
  qadd iv137 iv117
private theorem iv139 : QIv (preAct wFirstA wFirstB (wYt 0) 0) (1514270265504884) (1514270374962463) :=
  by simp only [preAct, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact iv138
private theorem iv140 : QIv ((preAct wFirstA wFirstB (wYt 0) 0 - wU 0 0)) (1423917897831) (1424027355411) :=
  qsub iv139 iv129
private theorem iv141 : QIv (res0 wYt wU wFirstA wFirstB 0 0) (1423917897831) (1424027355411) :=
  by unfold res0; exact iv140
private theorem iv142 : QIv (psi2_d1 (wU 0 0)) (279753304245962) (279753304245963) :=
  by simp only [wU_eval, psi2_d1]; norm_num; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := 23487503914875) (den := 83957914199378) (lo := 279753304245962) (hi := 279753304245963) (by norm_num) (by norm_num) (by norm_num)
private theorem iv143 : QIv (psi2_d2 (wU 0 0)) (-329842014457294) (-329842014457293) :=
  by simp only [wU_eval, psi2_d2]; norm_num; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := -179425199334141113125) (den := 543973149173731389226) (lo := -329842014457294) (hi := -329842014457293) (by norm_num) (by norm_num) (by norm_num)
private theorem iv144 : QIv ((psi2_d2 (wU 0 0) * res0 wYt wU wFirstA wFirstB 0 0)) (-469704051552) (-469667947842) :=
  qmul_np iv143 iv141 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv145 : QIv ((psi2_d1 (wU 0 0) + psi2_d2 (wU 0 0) * res0 wYt wU wFirstA wFirstB 0 0)) (279283600194410) (279283636298121) :=
  qadd iv142 iv144
private theorem iv146 : QIv (effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0) (279283600194410) (279283636298121) :=
  by unfold effSlope; exact iv145
private theorem iv147 : QIv ((psi2_d1 (wU 0 0) * res0 wYt wU wFirstA wFirstB 0 0)) (398345736893) (398376358013) :=
  qmul_pp iv142 iv141 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv148 : QIv ((res0 wYt wU wFirstA wFirstB 0 0 ^ 2)) (2027542179) (2027853909) :=
  qsq_pos iv141 (by norm_num) (by norm_num) (by norm_num)
private theorem iv149 : QIv ((psi2_d2 (wU 0 0) * res0 wYt wU wFirstA wFirstB 0 0 ^ 2)) (-668871419) (-668768596) :=
  qmul_np iv143 iv148 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv150 : QIv ((((1 : ℝ) / (2 : ℝ)) * (psi2_d2 (wU 0 0) * res0 wYt wU wFirstA wFirstB 0 0 ^ 2))) (-334435710) (-334384298) :=
  by simpa only [Int.cast_ofNat, Int.cast_one] using qscale_pos iv149 (p := 1) (q := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv151 : QIv (((1 / 2) * psi2_d2 (wU 0 0) * res0 wYt wU wFirstA wFirstB 0 0 ^ 2)) (-334435710) (-334384298) :=
  by simpa only [mul_assoc] using iv150
private theorem iv152 : QIv ((psi2_d1 (wU 0 0) * res0 wYt wU wFirstA wFirstB 0 0 + (1 / 2) * psi2_d2 (wU 0 0) * res0 wYt wU wFirstA wFirstB 0 0 ^ 2)) (398011301183) (398041973715) :=
  qadd iv147 iv151
private theorem iv153 : QIv (secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0) (398011301183) (398041973715) :=
  by unfold secondOrderRes; exact iv152
private theorem iv154 : QIv ((wFirstA 1 0 * wYt 0 0)) (-22302621043321) (-22302618000273) :=
  qmul_np iv104 iv123 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv155 : QIv ((wFirstA 1 1 * wYt 0 1)) (-21368344487457) (-21368343423371) :=
  qmul_np iv108 iv124 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv156 : QIv ((wFirstA 1 0 * wYt 0 0 + wFirstA 1 1 * wYt 0 1)) (-43670965530778) (-43670961423644) :=
  qadd iv154 iv155
private theorem iv157 : QIv ((wFirstA 1 0 * wYt 0 0 + wFirstA 1 1 * wYt 0 1 + wFirstB 1)) (1305069032631332) (1305069043670829) :=
  qadd iv156 iv122
private theorem iv158 : QIv (preAct wFirstA wFirstB (wYt 0) 1) (1305069032631332) (1305069043670829) :=
  by simp only [preAct, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact iv157
private theorem iv159 : QIv ((preAct wFirstA wFirstB (wYt 0) 1 - wU 0 1)) (17915380238384) (17915391277882) :=
  qsub iv158 iv130
private theorem iv160 : QIv (res0 wYt wU wFirstA wFirstB 0 1) (17915380238384) (17915391277882) :=
  by unfold res0; exact iv159
private theorem iv161 : QIv (psi2_d1 (wU 0 1)) (364715534515507) (364715534515508) :=
  by simp only [wU_eval, psi2_d1]; norm_num; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := 31973665003) (den := 87667406450) (lo := 364715534515507) (hi := 364715534515508) (by norm_num) (by norm_num) (by norm_num)
private theorem iv162 : QIv (psi2_d2 (wU 0 1)) (-423441506171799) (-423441506171798) :=
  by simp only [wU_eval, psi2_d2]; norm_num; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := -7772051430336637) (den := 18354486551404250) (lo := -423441506171799) (hi := -423441506171798) (by norm_num) (by norm_num) (by norm_num)
private theorem iv163 : QIv ((psi2_d2 (wU 0 1) * res0 wYt wU wFirstA wFirstB 0 1)) (-7586120266364) (-7586115591781) :=
  qmul_np iv162 iv160 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv164 : QIv ((psi2_d1 (wU 0 1) + psi2_d2 (wU 0 1) * res0 wYt wU wFirstA wFirstB 0 1)) (357129414249143) (357129418923727) :=
  qadd iv161 iv163
private theorem iv165 : QIv (effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1) (357129414249143) (357129418923727) :=
  by unfold effSlope; exact iv164
private theorem iv166 : QIv ((psi2_d1 (wU 0 1) * res0 wYt wU wFirstA wFirstB 0 1)) (6534017479690) (6534021505968) :=
  qmul_pp iv161 iv160 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv167 : QIv ((res0 wYt wU wFirstA wFirstB 0 1 ^ 2)) (320960849085) (320961244640) :=
  qsq_pos iv160 (by norm_num) (by norm_num) (by norm_num)
private theorem iv168 : QIv ((psi2_d2 (wU 0 1) * res0 wYt wU wFirstA wFirstB 0 1 ^ 2)) (-135908312854) (-135908145358) :=
  qmul_np iv162 iv167 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv169 : QIv ((((1 : ℝ) / (2 : ℝ)) * (psi2_d2 (wU 0 1) * res0 wYt wU wFirstA wFirstB 0 1 ^ 2))) (-67954156427) (-67954072679) :=
  by simpa only [Int.cast_ofNat, Int.cast_one] using qscale_pos iv168 (p := 1) (q := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv170 : QIv (((1 / 2) * psi2_d2 (wU 0 1) * res0 wYt wU wFirstA wFirstB 0 1 ^ 2)) (-67954156427) (-67954072679) :=
  by simpa only [mul_assoc] using iv169
private theorem iv171 : QIv ((psi2_d1 (wU 0 1) * res0 wYt wU wFirstA wFirstB 0 1 + (1 / 2) * psi2_d2 (wU 0 1) * res0 wYt wU wFirstA wFirstB 0 1 ^ 2)) (6466063323263) (6466067433289) :=
  qadd iv166 iv170
private theorem iv172 : QIv (secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1) (6466063323263) (6466067433289) :=
  by unfold secondOrderRes; exact iv171
private theorem iv173 : QIv ((wFirstA 0 0 * wYt 1 0)) (448952462214681) (448952510441856) :=
  qmul_pp iv96 iv125 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv174 : QIv ((wFirstA 0 1 * wYt 1 1)) (672102311056297) (672102337488468) :=
  qmul_pp iv100 iv126 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv175 : QIv ((wFirstA 0 0 * wYt 1 0 + wFirstA 0 1 * wYt 1 1)) (1121054773270978) (1121054847930324) :=
  qadd iv173 iv174
private theorem iv176 : QIv ((wFirstA 0 0 * wYt 1 0 + wFirstA 0 1 * wYt 1 1 + wFirstB 0)) (2085888825469168) (2085888968871239) :=
  qadd iv175 iv117
private theorem iv177 : QIv (preAct wFirstA wFirstB (wYt 1) 0) (2085888825469168) (2085888968871239) :=
  by simp only [preAct, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact iv176
private theorem iv178 : QIv ((preAct wFirstA wFirstB (wYt 1) 0 - wU 1 0)) (-4011194934832) (-4011051532760) :=
  qsub iv177 iv131
private theorem iv179 : QIv (res0 wYt wU wFirstA wFirstB 1 0) (-4011194934832) (-4011051532760) :=
  by unfold res0; exact iv178
private theorem iv180 : QIv (psi2_d1 (wU 1 0)) (145071443634284) (145071443634285) :=
  by simp only [wU_eval, psi2_d1]; norm_num; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := 753605982784039125) (den := 5194723123344881618) (lo := 145071443634284) (hi := 145071443634285) (by norm_num) (by norm_num) (by norm_num)
private theorem iv181 : QIv (psi2_d2 (wU 1 0)) (-156518014572152) (-156518014572151) :=
  by simp only [wU_eval, psi2_d2]; norm_num; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := -1310366976533267045858213125) (den := 8371988234806136895603872746) (lo := -156518014572152) (hi := -156518014572151) (by norm_num) (by norm_num) (by norm_num)
private theorem iv182 : QIv ((psi2_d2 (wU 1 0) * res0 wYt wU wFirstA wFirstB 1 0)) (627801822254) (627824267262) :=
  qmul_nn iv181 iv179 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv183 : QIv ((psi2_d1 (wU 1 0) + psi2_d2 (wU 1 0) * res0 wYt wU wFirstA wFirstB 1 0)) (145699245456538) (145699267901547) :=
  qadd iv180 iv182
private theorem iv184 : QIv (effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0) (145699245456538) (145699267901547) :=
  by unfold effSlope; exact iv183
private theorem iv185 : QIv ((psi2_d1 (wU 1 0) * res0 wYt wU wFirstA wFirstB 1 0)) (-581909839895) (-581889036349) :=
  qmul_pn iv180 iv179 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv186 : QIv ((res0 wYt wU wFirstA wFirstB 1 0 ^ 2)) (16088534398) (16089684806) :=
  qsq_neg iv179 (by norm_num) (by norm_num) (by norm_num)
private theorem iv187 : QIv ((psi2_d2 (wU 1 0) * res0 wYt wU wFirstA wFirstB 1 0 ^ 2)) (-2518325521) (-2518145461) :=
  qmul_np iv181 iv186 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv188 : QIv ((((1 : ℝ) / (2 : ℝ)) * (psi2_d2 (wU 1 0) * res0 wYt wU wFirstA wFirstB 1 0 ^ 2))) (-1259162761) (-1259072730) :=
  by simpa only [Int.cast_ofNat, Int.cast_one] using qscale_pos iv187 (p := 1) (q := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv189 : QIv (((1 / 2) * psi2_d2 (wU 1 0) * res0 wYt wU wFirstA wFirstB 1 0 ^ 2)) (-1259162761) (-1259072730) :=
  by simpa only [mul_assoc] using iv188
private theorem iv190 : QIv ((psi2_d1 (wU 1 0) * res0 wYt wU wFirstA wFirstB 1 0 + (1 / 2) * psi2_d2 (wU 1 0) * res0 wYt wU wFirstA wFirstB 1 0 ^ 2)) (-583169002656) (-583148109079) :=
  qadd iv185 iv189
private theorem iv191 : QIv (secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0) (-583169002656) (-583148109079) :=
  by unfold secondOrderRes; exact iv190
private theorem iv192 : QIv ((wFirstA 1 0 * wYt 1 0)) (-35684193669314) (-35684188800436) :=
  qmul_np iv104 iv125 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv193 : QIv ((wFirstA 1 1 * wYt 1 1)) (-53420861218642) (-53420858558428) :=
  qmul_np iv108 iv126 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv194 : QIv ((wFirstA 1 0 * wYt 1 0 + wFirstA 1 1 * wYt 1 1)) (-89105054887956) (-89105047358864) :=
  qadd iv192 iv193
private theorem iv195 : QIv ((wFirstA 1 0 * wYt 1 0 + wFirstA 1 1 * wYt 1 1 + wFirstB 1)) (1259634943274154) (1259634957735609) :=
  qadd iv194 iv122
private theorem iv196 : QIv (preAct wFirstA wFirstB (wYt 1) 1) (1259634943274154) (1259634957735609) :=
  by simp only [preAct, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact iv195
private theorem iv197 : QIv ((preAct wFirstA wFirstB (wYt 1) 1 - wU 1 1)) (-50465036321847) (-50465021860391) :=
  qsub iv196 iv132
private theorem iv198 : QIv (res0 wYt wU wFirstA wFirstB 1 1) (-50465036321847) (-50465021860391) :=
  by unfold res0; exact iv197
private theorem iv199 : QIv (psi2_d1 (wU 1 1)) (355106937331141) (355106937331142) :=
  by simp only [wU_eval, psi2_d1]; norm_num; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := 944829104770226000) (den := 2660688951534509281) (lo := 355106937331141) (hi := 355106937331142) (by norm_num) (by norm_num) (by norm_num)
private theorem iv200 : QIv (psi2_d2 (wU 1 1)) (-414018264486844) (-414018264486843) :=
  by simp only [wU_eval, psi2_d2]; norm_num; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := -1796845183578414553970278750) (den := 4340014288513389933827546321) (lo := -414018264486844) (hi := -414018264486843) (by norm_num) (by norm_num) (by norm_num)
private theorem iv201 : QIv ((psi2_d2 (wU 1 1) * res0 wYt wU wFirstA wFirstB 1 1)) (20893440767929) (20893446755237) :=
  qmul_nn iv200 iv198 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv202 : QIv ((psi2_d1 (wU 1 1) + psi2_d2 (wU 1 1) * res0 wYt wU wFirstA wFirstB 1 1)) (376000378099070) (376000384086379) :=
  qadd iv199 iv201
private theorem iv203 : QIv (effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1) (376000378099070) (376000384086379) :=
  by unfold effSlope; exact iv202
private theorem iv204 : QIv ((psi2_d1 (wU 1 1) * res0 wYt wU wFirstA wFirstB 1 1)) (-17920484490556) (-17920479355192) :=
  qmul_pn iv199 iv198 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv205 : QIv ((res0 wYt wU wFirstA wFirstB 1 1 ^ 2)) (2546718431369) (2546719890966) :=
  qsq_neg iv198 (by norm_num) (by norm_num) (by norm_num)
private theorem iv206 : QIv ((psi2_d2 (wU 1 1) * res0 wYt wU wFirstA wFirstB 1 1 ^ 2)) (-1054388549392) (-1054387945092) :=
  qmul_np iv200 iv205 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv207 : QIv ((((1 : ℝ) / (2 : ℝ)) * (psi2_d2 (wU 1 1) * res0 wYt wU wFirstA wFirstB 1 1 ^ 2))) (-527194274696) (-527193972546) :=
  by simpa only [Int.cast_ofNat, Int.cast_one] using qscale_pos iv206 (p := 1) (q := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv208 : QIv (((1 / 2) * psi2_d2 (wU 1 1) * res0 wYt wU wFirstA wFirstB 1 1 ^ 2)) (-527194274696) (-527193972546) :=
  by simpa only [mul_assoc] using iv207
private theorem iv209 : QIv ((psi2_d1 (wU 1 1) * res0 wYt wU wFirstA wFirstB 1 1 + (1 / 2) * psi2_d2 (wU 1 1) * res0 wYt wU wFirstA wFirstB 1 1 ^ 2)) (-18447678765252) (-18447673327738) :=
  qadd iv204 iv208
private theorem iv210 : QIv (secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1) (-18447678765252) (-18447673327738) :=
  by unfold secondOrderRes; exact iv209
private theorem iv211 : QIv ((wFirstA 0 0 * wYt 2 0)) (505071519991516) (505071574247088) :=
  qmul_pp iv96 iv127 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv212 : QIv ((wFirstA 0 1 * wYt 2 1)) (930603199924103) (930603236522496) :=
  qmul_pp iv100 iv128 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv213 : QIv ((wFirstA 0 0 * wYt 2 0 + wFirstA 0 1 * wYt 2 1)) (1435674719915619) (1435674810769584) :=
  qadd iv211 iv212
private theorem iv214 : QIv ((wFirstA 0 0 * wYt 2 0 + wFirstA 0 1 * wYt 2 1 + wFirstB 0)) (2400508772113809) (2400508931710499) :=
  qadd iv213 iv117
private theorem iv215 : QIv (preAct wFirstA wFirstB (wYt 2) 0) (2400508772113809) (2400508931710499) :=
  by simp only [preAct, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact iv214
private theorem iv216 : QIv ((preAct wFirstA wFirstB (wYt 2) 0 - wU 2 0)) (2587070808830) (2587230405521) :=
  qsub iv215 iv133
private theorem iv217 : QIv (res0 wYt wU wFirstA wFirstB 2 0) (2587070808830) (2587230405521) :=
  by unfold res0; exact iv216
private theorem iv218 : QIv (psi2_d1 (wU 2 0)) (105257677368677) (105257677368678) :=
  by simp only [wU_eval, psi2_d1]; norm_num; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := 878834214550034000) (den := 8349359747620205161) (lo := 105257677368677) (hi := 105257677368678) (by norm_num) (by norm_num) (by norm_num)
private theorem iv219 : QIv (psi2_d2 (wU 2 0)) (-105674165788003) (-105674165788002) :=
  by simp only [wU_eval, psi2_d2]; norm_num; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := -2549462268406136140620940000) (den := 24125690980335893999796809909) (lo := -105674165788003) (hi := -105674165788002) (by norm_num) (by norm_num) (by norm_num)
private theorem iv220 : QIv ((psi2_d2 (wU 2 0) * res0 wYt wU wFirstA wFirstB 2 0)) (-273403414805) (-273386549557) :=
  qmul_np iv219 iv217 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv221 : QIv ((psi2_d1 (wU 2 0) + psi2_d2 (wU 2 0) * res0 wYt wU wFirstA wFirstB 2 0)) (104984273953872) (104984290819121) :=
  qadd iv218 iv220
private theorem iv222 : QIv (effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0) (104984273953872) (104984290819121) :=
  by unfold effSlope; exact iv221
private theorem iv223 : QIv ((psi2_d1 (wU 2 0) * res0 wYt wU wFirstA wFirstB 2 0)) (272309064525) (272325863303) :=
  qmul_pp iv218 iv217 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv224 : QIv ((res0 wYt wU wFirstA wFirstB 2 0 ^ 2)) (6692935369) (6693761172) :=
  qsq_pos iv217 (by norm_num) (by norm_num) (by norm_num)
private theorem iv225 : QIv ((psi2_d2 (wU 2 0) * res0 wYt wU wFirstA wFirstB 2 0 ^ 2)) (-707357628) (-707270361) :=
  qmul_np iv219 iv224 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv226 : QIv ((((1 : ℝ) / (2 : ℝ)) * (psi2_d2 (wU 2 0) * res0 wYt wU wFirstA wFirstB 2 0 ^ 2))) (-353678814) (-353635180) :=
  by simpa only [Int.cast_ofNat, Int.cast_one] using qscale_pos iv225 (p := 1) (q := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv227 : QIv (((1 / 2) * psi2_d2 (wU 2 0) * res0 wYt wU wFirstA wFirstB 2 0 ^ 2)) (-353678814) (-353635180) :=
  by simpa only [mul_assoc] using iv226
private theorem iv228 : QIv ((psi2_d1 (wU 2 0) * res0 wYt wU wFirstA wFirstB 2 0 + (1 / 2) * psi2_d2 (wU 2 0) * res0 wYt wU wFirstA wFirstB 2 0 ^ 2)) (271955385711) (271972228123) :=
  qadd iv223 iv227
private theorem iv229 : QIv (secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0) (271955385711) (271972228123) :=
  by unfold secondOrderRes; exact iv228
private theorem iv230 : QIv ((wFirstA 1 0 * wYt 2 0)) (-40144717877978) (-40144712400491) :=
  qmul_np iv104 iv127 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv231 : QIv ((wFirstA 1 1 * wYt 2 1)) (-73967346302735) (-73967342619362) :=
  qmul_np iv108 iv128 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv232 : QIv ((wFirstA 1 0 * wYt 2 0 + wFirstA 1 1 * wYt 2 1)) (-114112064180713) (-114112055019853) :=
  qadd iv230 iv231
private theorem iv233 : QIv ((wFirstA 1 0 * wYt 2 0 + wFirstA 1 1 * wYt 2 1 + wFirstB 1)) (1234627933981397) (1234627950074620) :=
  qadd iv232 iv122
private theorem iv234 : QIv (preAct wFirstA wFirstB (wYt 2) 1) (1234627933981397) (1234627950074620) :=
  by simp only [preAct, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact iv233
private theorem iv235 : QIv ((preAct wFirstA wFirstB (wYt 2) 1 - wU 2 1)) (32549635286375) (32549651379599) :=
  qsub iv234 iv134
private theorem iv236 : QIv (res0 wYt wU wFirstA wFirstB 2 1) (32549635286375) (32549651379599) :=
  by unfold res0; exact iv235
private theorem iv237 : QIv (psi2_d1 (wU 2 1)) (402168252171746) (402168252171747) :=
  by simp only [wU_eval, psi2_d1]; norm_num; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := 440559646666678000) (den := 1095461027287993081) (lo := 402168252171746) (hi := 402168252171747) (by norm_num) (by norm_num) (by norm_num)
private theorem iv238 : QIv (psi2_d2 (wU 2 1)) (-456341901395468) (-456341901395467) :=
  by simp only [wU_eval, psi2_d2]; norm_num; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := -523221696720259393591660000) (den := 1146556332259380874686875021) (lo := -456341901395468) (hi := -456341901395467) (by norm_num) (by norm_num) (by norm_num)
private theorem iv239 : QIv ((psi2_d2 (wU 2 1) * res0 wYt wU wFirstA wFirstB 2 1)) (-14853769800326) (-14853762456313) :=
  qmul_np iv238 iv236 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv240 : QIv ((psi2_d1 (wU 2 1) + psi2_d2 (wU 2 1) * res0 wYt wU wFirstA wFirstB 2 1)) (387314482371420) (387314489715434) :=
  qadd iv237 iv239
private theorem iv241 : QIv (effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1) (387314482371420) (387314489715434) :=
  by unfold effSlope; exact iv240
private theorem iv242 : QIv ((psi2_d1 (wU 2 1) * res0 wYt wU wFirstA wFirstB 2 1)) (13090429931949) (13090436404134) :=
  qmul_pp iv237 iv236 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv243 : QIv ((res0 wYt wU wFirstA wFirstB 2 1 ^ 2)) (1059478757276) (1059479804934) :=
  qsq_pos iv236 (by norm_num) (by norm_num) (by norm_num)
private theorem iv244 : QIv ((psi2_d2 (wU 2 1) * res0 wYt wU wFirstA wFirstB 2 1 ^ 2)) (-483485028674) (-483484550583) :=
  qmul_np iv238 iv243 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv245 : QIv ((((1 : ℝ) / (2 : ℝ)) * (psi2_d2 (wU 2 1) * res0 wYt wU wFirstA wFirstB 2 1 ^ 2))) (-241742514337) (-241742275291) :=
  by simpa only [Int.cast_ofNat, Int.cast_one] using qscale_pos iv244 (p := 1) (q := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv246 : QIv (((1 / 2) * psi2_d2 (wU 2 1) * res0 wYt wU wFirstA wFirstB 2 1 ^ 2)) (-241742514337) (-241742275291) :=
  by simpa only [mul_assoc] using iv245
private theorem iv247 : QIv ((psi2_d1 (wU 2 1) * res0 wYt wU wFirstA wFirstB 2 1 + (1 / 2) * psi2_d2 (wU 2 1) * res0 wYt wU wFirstA wFirstB 2 1 ^ 2)) (12848687417612) (12848694128843) :=
  qadd iv242 iv246
private theorem iv248 : QIv (secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1) (12848687417612) (12848694128843) :=
  by unfold secondOrderRes; exact iv247
private theorem iv249 : QIv (|effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0|) (279283600194410) (279283636298121) :=
  qabs_pos iv146 (by norm_num)
private theorem iv250 : QIv (|effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1|) (357129414249143) (357129418923727) :=
  qabs_pos iv165 (by norm_num)
private theorem iv251 : QIv (|effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0|) (145699245456538) (145699267901547) :=
  qabs_pos iv184 (by norm_num)
private theorem iv252 : QIv (|effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1|) (376000378099070) (376000384086379) :=
  qabs_pos iv203 (by norm_num)
private theorem iv253 : QIv (|effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0|) (104984273953872) (104984290819121) :=
  qabs_pos iv222 (by norm_num)
private theorem iv254 : QIv (|effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1|) (387314482371420) (387314489715434) :=
  qabs_pos iv241 (by norm_num)

private lemma wW_0 : wW 0 = |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0| := by
  have h0 := (iv249).1; have h1 := (iv251).2; have h2 := (iv253).2
  have c1 : ((145699267901547 : ℤ) : ℝ) / QDr ≤ ((279283600194410 : ℤ) : ℝ) / QDr := by
    rw [div_le_div_iff_of_pos_right QDr_pos]; exact_mod_cast (by norm_num : (145699267901547 : ℤ) ≤ 279283600194410)
  have c2 : ((104984290819121 : ℤ) : ℝ) / QDr ≤ ((279283600194410 : ℤ) : ℝ) / QDr := by
    rw [div_le_div_iff_of_pos_right QDr_pos]; exact_mod_cast (by norm_num : (104984290819121 : ℤ) ≤ 279283600194410)
  have c0 : (0 : ℝ) < ((279283600194410 : ℤ) : ℝ) / QDr := div_pos (by norm_num) QDr_pos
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
  have h0 := (iv250).2; have h1 := (iv252).2; have h2 := (iv254).1
  have c0 : ((357129418923727 : ℤ) : ℝ) / QDr ≤ ((387314482371420 : ℤ) : ℝ) / QDr := by
    rw [div_le_div_iff_of_pos_right QDr_pos]; exact_mod_cast (by norm_num : (357129418923727 : ℤ) ≤ 387314482371420)
  have c1 : ((376000384086379 : ℤ) : ℝ) / QDr ≤ ((387314482371420 : ℤ) : ℝ) / QDr := by
    rw [div_le_div_iff_of_pos_right QDr_pos]; exact_mod_cast (by norm_num : (376000384086379 : ℤ) ≤ 387314482371420)
  have c2 : (0 : ℝ) < ((387314482371420 : ℤ) : ℝ) / QDr := div_pos (by norm_num) QDr_pos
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

private theorem iv255 : QIv (wW 0) (279283600194410) (279283636298121) :=
  by rw [wW_0]; exact iv249
private theorem iv256 : QIv (wW 1) (387314482371420) (387314489715434) :=
  by rw [wW_1]; exact iv254
private theorem iv257 : QIv ((wW 0 ^ 2)) (77999329337551) (77999349503902) :=
  qsq_pos iv255 (by norm_num) (by norm_num) (by norm_num)
private theorem iv258 : QIv ((wW 1 ^ 2)) (150012508254641) (150012513943528) :=
  qsq_pos iv256 (by norm_num) (by norm_num) (by norm_num)
private theorem iv259 : QIv ((effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 * secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0)) (111158029112) (111166609819) :=
  qmul_pp iv146 iv153 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv260 : QIv ((effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 * secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 / wW 0 ^ 2)) (1425114822354) (1425225200821) :=
  qdiv_pos iv259 iv257 (by norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)
private theorem iv261 : QIv ((preAct wFirstA wFirstB (wYt 0) 0 - effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 * secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 / wW 0 ^ 2)) (1512845040304063) (1512845260140109) :=
  qsub iv139 iv260
private theorem iv262 : QIv (wT 0 0) (1512845040304063) (1512845260140109) :=
  by unfold wT curvTarget; exact iv261
private theorem iv263 : QIv ((effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 * secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1)) (2309221407134) (2309222905173) :=
  qmul_pp iv165 iv172 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv264 : QIv ((effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 * secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 / wW 1 ^ 2)) (15393525156196) (15393535726056) :=
  qdiv_pos iv263 iv258 (by norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)
private theorem iv265 : QIv ((preAct wFirstA wFirstB (wYt 0) 1 - effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 * secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 / wW 1 ^ 2)) (1289675496905276) (1289675518514633) :=
  qsub iv158 iv264
private theorem iv266 : QIv (wT 0 1) (1289675496905276) (1289675518514633) :=
  by unfold wT curvTarget; exact iv265
private theorem iv267 : QIv ((effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 * secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0)) (-84967296750) (-84964239482) :=
  qmul_pn iv184 iv191 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv268 : QIv ((effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 * secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 / wW 0 ^ 2)) (-1089333683657) (-1089294205943) :=
  qdiv_pos iv267 iv257 (by norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)
private theorem iv269 : QIv ((preAct wFirstA wFirstB (wYt 1) 0 - effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 * secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 / wW 0 ^ 2)) (2086978119675111) (2086978302554896) :=
  qsub iv177 iv268
private theorem iv270 : QIv (wT 1 0) (2086978119675111) (2086978302554896) :=
  by unfold wT curvTarget; exact iv269
private theorem iv271 : QIv ((effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 * secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1)) (-6936334301237) (-6936332146277) :=
  qmul_pn iv203 iv210 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv272 : QIv ((effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 * secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 / wW 1 ^ 2)) (-46238372932628) (-46238356813940) :=
  qdiv_pos iv271 iv258 (by norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)
private theorem iv273 : QIv ((preAct wFirstA wFirstB (wYt 1) 1 - effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 * secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 / wW 1 ^ 2)) (1305873300088094) (1305873330668237) :=
  qsub iv196 iv272
private theorem iv274 : QIv (wT 1 1) (1305873300088094) (1305873330668237) :=
  by unfold wT curvTarget; exact iv273
private theorem iv275 : QIv ((effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 * secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0)) (28551038716) (28552811492) :=
  qmul_pp iv222 iv229 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv276 : QIv ((effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 * secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 / wW 0 ^ 2)) (366042010575) (366064833307) :=
  qdiv_pos iv275 iv257 (by norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)
private theorem iv277 : QIv ((preAct wFirstA wFirstB (wYt 2) 0 - effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 * secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 / wW 0 ^ 2)) (2400142707280502) (2400142889699924) :=
  qsub iv215 iv276
private theorem iv278 : QIv (wT 2 0) (2400142707280502) (2400142889699924) :=
  by unfold wT curvTarget; exact iv277
private theorem iv279 : QIv ((effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 * secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1)) (4976482716304) (4976485410023) :=
  qmul_pp iv241 iv248 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv280 : QIv ((effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 * secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 / wW 1 ^ 2)) (33173783876306) (33173803090977) :=
  qdiv_pos iv279 iv258 (by norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)
private theorem iv281 : QIv ((preAct wFirstA wFirstB (wYt 2) 1 - effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 * secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 / wW 1 ^ 2)) (1201454130890420) (1201454166198314) :=
  qsub iv234 iv280
private theorem iv282 : QIv (wT 2 1) (1201454130890420) (1201454166198314) :=
  by unfold wT curvTarget; exact iv281
private theorem iv283 : QIv ((wT 0 0 + wT 1 0)) (3599823159979174) (3599823562695005) :=
  qadd iv262 iv270
private theorem iv284 : QIv ((wT 0 0 + wT 1 0 + wT 2 0)) (5999965867259676) (5999966452394929) :=
  qadd iv283 iv278
private theorem iv285 : QIv ((((1 : ℝ) / (3 : ℝ)) * (wT 0 0 + wT 1 0 + wT 2 0))) (1999988622419892) (1999988817464977) :=
  by simpa only [Int.cast_ofNat, Int.cast_one] using qscale_pos iv284 (p := 1) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv286 : QIv (meanVec wT 0) (1999988622419892) (1999988817464977) :=
  by simp only [meanVec, Fin.sum_univ_three, div_eq_inv_mul]; simpa only [one_div] using iv285
private theorem iv287 : QIv ((wT 0 0 - meanVec wT 0)) (-487143777160914) (-487143362279783) :=
  qsub iv262 iv286
private theorem iv288 : QIv (centered wT 0 0) (-487143777160914) (-487143362279783) :=
  by unfold centered; exact iv287
private theorem iv289 : QIv ((wT 1 0 - meanVec wT 0)) (86989302210134) (86989680135004) :=
  qsub iv270 iv286
private theorem iv290 : QIv (centered wT 1 0) (86989302210134) (86989680135004) :=
  by unfold centered; exact iv289
private theorem iv291 : QIv ((wT 2 0 - meanVec wT 0)) (400153889815525) (400154267280032) :=
  qsub iv278 iv286
private theorem iv292 : QIv (centered wT 2 0) (400153889815525) (400154267280032) :=
  by unfold centered; exact iv291
private theorem iv293 : QIv ((wT 0 1 + wT 1 1)) (2595548796993370) (2595548849182870) :=
  qadd iv266 iv274
private theorem iv294 : QIv ((wT 0 1 + wT 1 1 + wT 2 1)) (3797002927883790) (3797003015381184) :=
  qadd iv293 iv282
private theorem iv295 : QIv ((((1 : ℝ) / (3 : ℝ)) * (wT 0 1 + wT 1 1 + wT 2 1))) (1265667642627930) (1265667671793728) :=
  by simpa only [Int.cast_ofNat, Int.cast_one] using qscale_pos iv294 (p := 1) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv296 : QIv (meanVec wT 1) (1265667642627930) (1265667671793728) :=
  by simp only [meanVec, Fin.sum_univ_three, div_eq_inv_mul]; simpa only [one_div] using iv295
private theorem iv297 : QIv ((wT 0 1 - meanVec wT 1)) (24007825111548) (24007875886703) :=
  qsub iv266 iv296
private theorem iv298 : QIv (centered wT 0 1) (24007825111548) (24007875886703) :=
  by unfold centered; exact iv297
private theorem iv299 : QIv ((wT 1 1 - meanVec wT 1)) (40205628294366) (40205688040307) :=
  qsub iv274 iv296
private theorem iv300 : QIv (centered wT 1 1) (40205628294366) (40205688040307) :=
  by unfold centered; exact iv299
private theorem iv301 : QIv ((wT 2 1 - meanVec wT 1)) (-64213540903308) (-64213476429616) :=
  qsub iv282 iv296
private theorem iv302 : QIv (centered wT 2 1) (-64213540903308) (-64213476429616) :=
  by unfold centered; exact iv301
private theorem iv303 : QIv (centered wYt 0 0) (-233333333333334) (-233333333333333) :=
  by simp only [centered, meanVec, wYt_eval, Fin.sum_univ_three]; norm_num; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := -7) (den := 30) (lo := -233333333333334) (hi := -233333333333333) (by norm_num) (by norm_num) (by norm_num)
private theorem iv304 : QIv (centered wYt 0 1) (-264102564102565) (-264102564102564) :=
  by simp only [centered, meanVec, wYt_eval, Fin.sum_univ_three]; norm_num; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := -103) (den := 390) (lo := -264102564102565) (hi := -264102564102564) (by norm_num) (by norm_num) (by norm_num)
private theorem iv305 : QIv (centered wYt 1 0) (66666666666666) (66666666666667) :=
  by simp only [centered, meanVec, wYt_eval, Fin.sum_univ_three]; norm_num; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := 1) (den := 15) (lo := 66666666666666) (hi := 66666666666667) (by norm_num) (by norm_num) (by norm_num)
private theorem iv306 : QIv (centered wYt 1 1) (35897435897435) (35897435897436) :=
  by simp only [centered, meanVec, wYt_eval, Fin.sum_univ_three]; norm_num; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := 7) (den := 195) (lo := 35897435897435) (hi := 35897435897436) (by norm_num) (by norm_num) (by norm_num)
private theorem iv307 : QIv (centered wYt 2 0) (166666666666666) (166666666666667) :=
  by simp only [centered, meanVec, wYt_eval, Fin.sum_univ_three]; norm_num; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := 1) (den := 6) (lo := 166666666666666) (hi := 166666666666667) (by norm_num) (by norm_num) (by norm_num)
private theorem iv308 : QIv (centered wYt 2 1) (228205128205128) (228205128205129) :=
  by simp only [centered, meanVec, wYt_eval, Fin.sum_univ_three]; norm_num; simpa only [neg_div, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero] using qpt (num := 89) (den := 390) (lo := 228205128205128) (hi := 228205128205129) (by norm_num) (by norm_num) (by norm_num)

private lemma wM1_entry (r c : Fin 2) : wM1 r c = wW r * (wCovTY r 0 * wSmh 0 c + wCovTY r 1 * wSmh 1 c) := by
  simp [wM1, wCovTY, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]; ring

private theorem iv309 : QIv ((centered wT 0 0 * centered wYt 0 0)) (113666784531949) (113666881337547) :=
  qmul_nn iv288 iv303 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv310 : QIv ((centered wT 1 0 * centered wYt 1 0)) (5799286814008) (5799312009001) :=
  qmul_pp iv290 iv305 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv311 : QIv ((centered wT 2 0 * centered wYt 2 0)) (66692314969253) (66692377880006) :=
  qmul_pp iv292 iv307 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv312 : QIv ((centered wT 0 0 * centered wYt 0 0 + centered wT 1 0 * centered wYt 1 0)) (119466071345957) (119466193346548) :=
  qadd iv309 iv310
private theorem iv313 : QIv ((centered wT 0 0 * centered wYt 0 0 + centered wT 1 0 * centered wYt 1 0 + centered wT 2 0 * centered wYt 2 0)) (186158386315210) (186158571226554) :=
  qadd iv312 iv311
private theorem iv314 : QIv ((((1 : ℝ) / (3 : ℝ)) * (centered wT 0 0 * centered wYt 0 0 + centered wT 1 0 * centered wYt 1 0 + centered wT 2 0 * centered wYt 2 0))) (62052795438403) (62052857075518) :=
  by simpa only [Int.cast_ofNat, Int.cast_one] using qscale_pos iv313 (p := 1) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv315 : QIv (wCovTY 0 0) (62052795438403) (62052857075518) :=
  by simp only [wCovTY, crossCovMat, Matrix.of_apply, Fin.sum_univ_three, div_eq_inv_mul]; simpa only [one_div] using iv314
private theorem iv316 : QIv ((centered wT 0 0 * centered wYt 0 1)) (128655811063634) (128655920634806) :=
  qmul_nn iv288 iv304 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv317 : QIv ((centered wT 1 0 * centered wYt 1 1)) (3122692899850) (3122706466385) :=
  qmul_pp iv290 iv306 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv318 : QIv ((centered wT 2 0 * centered wYt 2 1)) (91317169727132) (91317255866470) :=
  qmul_pp iv292 iv308 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv319 : QIv ((centered wT 0 0 * centered wYt 0 1 + centered wT 1 0 * centered wYt 1 1)) (131778503963484) (131778627101191) :=
  qadd iv316 iv317
private theorem iv320 : QIv ((centered wT 0 0 * centered wYt 0 1 + centered wT 1 0 * centered wYt 1 1 + centered wT 2 0 * centered wYt 2 1)) (223095673690616) (223095882967661) :=
  qadd iv319 iv318
private theorem iv321 : QIv ((((1 : ℝ) / (3 : ℝ)) * (centered wT 0 0 * centered wYt 0 1 + centered wT 1 0 * centered wYt 1 1 + centered wT 2 0 * centered wYt 2 1))) (74365224563538) (74365294322554) :=
  by simpa only [Int.cast_ofNat, Int.cast_one] using qscale_pos iv320 (p := 1) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv322 : QIv (wCovTY 0 1) (74365224563538) (74365294322554) :=
  by simp only [wCovTY, crossCovMat, Matrix.of_apply, Fin.sum_univ_three, div_eq_inv_mul]; simpa only [one_div] using iv321
private theorem iv323 : QIv ((centered wT 0 1 * centered wYt 0 0)) (-5601837706898) (-5601825859361) :=
  qmul_pn iv298 iv303 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv324 : QIv ((centered wT 1 1 * centered wYt 1 0)) (2680375219624) (2680379202688) :=
  qmul_pp iv300 iv305 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv325 : QIv ((centered wT 2 1 * centered wYt 2 0)) (-10702256817219) (-10702246071602) :=
  qmul_np iv302 iv307 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv326 : QIv ((centered wT 0 1 * centered wYt 0 0 + centered wT 1 1 * centered wYt 1 0)) (-2921462487274) (-2921446656673) :=
  qadd iv323 iv324
private theorem iv327 : QIv ((centered wT 0 1 * centered wYt 0 0 + centered wT 1 1 * centered wYt 1 0 + centered wT 2 1 * centered wYt 2 0)) (-13623719304493) (-13623692728275) :=
  qadd iv326 iv325
private theorem iv328 : QIv ((((1 : ℝ) / (3 : ℝ)) * (centered wT 0 1 * centered wYt 0 0 + centered wT 1 1 * centered wYt 1 0 + centered wT 2 1 * centered wYt 2 0))) (-4541239768165) (-4541230909425) :=
  by simpa only [Int.cast_ofNat, Int.cast_one] using qscale_pos iv327 (p := 1) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv329 : QIv (wCovTY 1 0) (-4541239768165) (-4541230909425) :=
  by simp only [wCovTY, crossCovMat, Matrix.of_apply, Fin.sum_univ_three, div_eq_inv_mul]; simpa only [one_div] using iv328
private theorem iv330 : QIv ((centered wT 0 1 * centered wYt 0 1)) (-6340541580335) (-6340528170485) :=
  qmul_pn iv298 iv304 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv331 : QIv ((centered wT 1 1 * centered wYt 1 1)) (1443278964413) (1443281109140) :=
  qmul_pp iv300 iv306 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv332 : QIv ((centered wT 2 1 * centered wYt 2 1)) (-14653859334345) (-14653844621117) :=
  qmul_np iv302 iv308 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv333 : QIv ((centered wT 0 1 * centered wYt 0 1 + centered wT 1 1 * centered wYt 1 1)) (-4897262615922) (-4897247061345) :=
  qadd iv330 iv331
private theorem iv334 : QIv ((centered wT 0 1 * centered wYt 0 1 + centered wT 1 1 * centered wYt 1 1 + centered wT 2 1 * centered wYt 2 1)) (-19551121950267) (-19551091682462) :=
  qadd iv333 iv332
private theorem iv335 : QIv ((((1 : ℝ) / (3 : ℝ)) * (centered wT 0 1 * centered wYt 0 1 + centered wT 1 1 * centered wYt 1 1 + centered wT 2 1 * centered wYt 2 1))) (-6517040650089) (-6517030560820) :=
  by simpa only [Int.cast_ofNat, Int.cast_one] using qscale_pos iv334 (p := 1) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv336 : QIv (wCovTY 1 1) (-6517040650089) (-6517030560820) :=
  by simp only [wCovTY, crossCovMat, Matrix.of_apply, Fin.sum_univ_three, div_eq_inv_mul]; simpa only [one_div] using iv335
private theorem iv337 : QIv ((wCovTY 0 0 * wSmh 0 0)) (1901836106682387) (1901837995820089) :=
  qmul_pp iv315 iv12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv338 : QIv ((wCovTY 0 1 * wSmh 1 0)) (-1672088360423508) (-1672086791873162) :=
  qmul_pn iv322 iv18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv339 : QIv ((wCovTY 0 0 * wSmh 0 0 + wCovTY 0 1 * wSmh 1 0)) (229747746258879) (229751203946927) :=
  qadd iv337 iv338
private theorem iv340 : QIv ((wW 0 * (wCovTY 0 0 * wSmh 0 0 + wCovTY 0 1 * wSmh 1 0))) (64164777711731) (64165751682169) :=
  qmul_pp iv255 iv339 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv341 : QIv (wM1 0 0) (64164777711731) (64165751682169) :=
  by rw [wM1_entry]; exact iv340
private theorem iv342 : QIv ((wCovTY 0 0 * wSmh 0 1)) (-1395245739187895) (-1395244353262321) :=
  qmul_pn iv315 iv15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv343 : QIv ((wCovTY 0 1 * wSmh 1 1)) (1681975752930253) (1681977330761900) :=
  qmul_pp iv322 iv21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv344 : QIv ((wCovTY 0 0 * wSmh 0 1 + wCovTY 0 1 * wSmh 1 1)) (286730013742358) (286732977499579) :=
  qadd iv342 iv343
private theorem iv345 : QIv ((wW 0 * (wCovTY 0 0 * wSmh 0 1 + wCovTY 0 1 * wSmh 1 1))) (80078990521758) (80079828602670) :=
  qmul_pp iv255 iv344 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv346 : QIv (wM1 0 1) (80078990521758) (80079828602670) :=
  by rw [wM1_entry]; exact iv345
private theorem iv347 : QIv ((wCovTY 1 0 * wSmh 0 0)) (-139182992472282) (-139182720960569) :=
  qmul_np iv329 iv12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv348 : QIv ((wCovTY 1 1 * wSmh 1 0)) (146534092876575) (146534319734626) :=
  qmul_nn iv336 iv18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv349 : QIv ((wCovTY 1 0 * wSmh 0 0 + wCovTY 1 1 * wSmh 1 0)) (7351100404293) (7351598774057) :=
  qadd iv347 iv348
private theorem iv350 : QIv ((wW 1 * (wCovTY 1 0 * wSmh 0 0 + wCovTY 1 1 * wSmh 1 0))) (2847187647949) (2847380727767) :=
  qmul_pp iv256 iv349 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv351 : QIv (wM1 1 0) (2847187647949) (2847380727767) :=
  by rw [wM1_entry]; exact iv350
private theorem iv352 : QIv ((wCovTY 1 0 * wSmh 0 1)) (102108643751998) (102108842940975) :=
  qmul_nn iv329 iv15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv353 : QIv ((wCovTY 1 1 * wSmh 1 1)) (-147400944714328) (-147400716514197) :=
  qmul_np iv336 iv21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv354 : QIv ((wCovTY 1 0 * wSmh 0 1 + wCovTY 1 1 * wSmh 1 1)) (-45292300962330) (-45291873573222) :=
  qadd iv352 iv353
private theorem iv355 : QIv ((wW 1 * (wCovTY 1 0 * wSmh 0 1 + wCovTY 1 1 * wSmh 1 1))) (-17542364435263) (-17542198568644) :=
  qmul_pn iv256 iv354 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv356 : QIv (wM1 1 1) (-17542364435263) (-17542198568644) :=
  by rw [wM1_entry]; exact iv355
private theorem iv357 : QIv ((wM1 0 0 ^ 2)) (4117118698795) (4117243688938) :=
  qsq_pos iv341 (by norm_num) (by norm_num) (by norm_num)
private theorem iv358 : QIv ((wM1 1 0 ^ 2)) (8106477502) (8107577009) :=
  qsq_pos iv351 (by norm_num) (by norm_num) (by norm_num)
private theorem iv359 : QIv ((wM1 0 0 ^ 2 + wM1 1 0 ^ 2)) (4125225176297) (4125351265947) :=
  qadd iv357 iv358
private theorem iv360 : QIv ((wM1 0 0 * wM1 0 1)) (5138250626208) (5138382396870) :=
  qmul_pp iv341 iv346 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv361 : QIv ((wM1 1 0 * wM1 1 1)) (-49949790413) (-49945931082) :=
  qmul_pn iv351 iv356 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv362 : QIv ((wM1 0 0 * wM1 0 1 + wM1 1 0 * wM1 1 1)) (5088300835795) (5088436465788) :=
  qadd iv360 iv361
private theorem iv363 : QIv ((wM1 0 1 ^ 2)) (6412644722983) (6412778949034) :=
  qsq_pos iv346 (by norm_num) (by norm_num) (by norm_num)
private theorem iv364 : QIv ((wM1 1 1 ^ 2)) (307728730621) (307734549980) :=
  qsq_neg iv356 (by norm_num) (by norm_num) (by norm_num)
private theorem iv365 : QIv ((wM1 0 1 ^ 2 + wM1 1 1 ^ 2)) (6720373453604) (6720513499014) :=
  qadd iv363 iv364

private def p1 : ℝ := wM1 0 0 ^ 2 + wM1 1 0 ^ 2
private def q1 : ℝ := wM1 0 0 * wM1 0 1 + wM1 1 0 * wM1 1 1
private def w1 : ℝ := wM1 0 1 ^ 2 + wM1 1 1 ^ 2
private def del1 : ℝ := Real.sqrt ((p1 - w1) ^ 2 + 4 * q1 ^ 2)
private def lam1_1 : ℝ := (p1 + w1 + del1) / 2
private def nrm1 : ℝ := Real.sqrt (q1 ^ 2 + (lam1_1 - p1) ^ 2)

private theorem iv366 : QIv (p1) (4125225176297) (4125351265947) :=
  iv359
private theorem iv367 : QIv (q1) (5088300835795) (5088436465788) :=
  iv362
private theorem iv368 : QIv (w1) (6720373453604) (6720513499014) :=
  iv365
private theorem iv369 : QIv ((p1 - w1)) (-2595288322717) (-2595022187657) :=
  qsub iv366 iv368
private theorem iv370 : QIv (((p1 - w1) ^ 2)) (6734140154) (6735521479) :=
  qsq_neg iv369 (by norm_num) (by norm_num) (by norm_num)
private theorem iv371 : QIv ((q1 ^ 2)) (25890805395) (25892185667) :=
  qsq_pos iv367 (by norm_num) (by norm_num) (by norm_num)
private theorem iv372 : QIv ((((4 : ℝ) / (1 : ℝ)) * q1 ^ 2)) (103563221580) (103568742668) :=
  by simpa only [Int.cast_ofNat, Int.cast_one] using qscale_pos iv371 (p := 4) (q := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv373 : QIv ((q1 ^ 2)) (25890805395) (25892185667) :=
  qsq_pos iv367 (by norm_num) (by norm_num) (by norm_num)
private theorem iv374 : QIv ((((4 : ℝ) / (1 : ℝ)) * q1 ^ 2)) (103563221580) (103568742668) :=
  by simpa only [Int.cast_ofNat, Int.cast_one] using qscale_pos iv373 (p := 4) (q := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv375 : QIv ((4 * q1 ^ 2)) (103563221580) (103568742668) :=
  by simpa only [div_one] using iv374
private theorem iv376 : QIv ((p1 - w1)) (-2595288322717) (-2595022187657) :=
  qsub iv366 iv368
private theorem iv377 : QIv (((p1 - w1) ^ 2)) (6734140154) (6735521479) :=
  qsq_neg iv376 (by norm_num) (by norm_num) (by norm_num)
private theorem iv378 : QIv (((p1 - w1) ^ 2 + 4 * q1 ^ 2)) (110297361734) (110304264147) :=
  qadd iv377 iv375
private theorem iv379 : QIv (del1) (10502255078505) (10502583689122) :=
  qsqrt iv378 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv380 : QIv ((p1 + w1)) (10845598629901) (10845864764961) :=
  qadd iv366 iv368
private theorem iv381 : QIv ((p1 + w1 + del1)) (21347853708406) (21348448454083) :=
  qadd iv380 iv379
private theorem iv382 : QIv ((((1 : ℝ) / (2 : ℝ)) * (p1 + w1 + del1))) (10673926854203) (10674224227042) :=
  by simpa only [Int.cast_ofNat, Int.cast_one] using qscale_pos iv381 (p := 1) (q := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv383 : QIv (lam1_1) (10673926854203) (10674224227042) :=
  by change QIv ((p1 + w1 + del1) / 2) _ _; rw [div_eq_inv_mul]; simpa only [one_div] using iv382
private theorem iv384 : QIv ((p1 + w1)) (10845598629901) (10845864764961) :=
  qadd iv366 iv368
private theorem iv385 : QIv ((p1 + w1 - del1)) (343014940779) (343609686456) :=
  qsub iv384 iv379
private theorem iv386 : QIv ((((1 : ℝ) / (2 : ℝ)) * (p1 + w1 - del1))) (171507470389) (171804843228) :=
  by simpa only [Int.cast_ofNat, Int.cast_one] using qscale_pos iv385 (p := 1) (q := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv387 : QIv (lam2Of2 wM1) (171507470389) (171804843228) :=
  by change QIv ((p1 + w1 - del1) / 2) _ _; rw [div_eq_inv_mul]; simpa only [one_div] using iv386
private theorem iv388 : QIv ((lam1_1 - p1)) (6548575588256) (6548999050745) :=
  qsub iv383 iv366
private theorem iv389 : QIv (((lam1_1 - p1) ^ 2)) (42883842235) (42889388567) :=
  qsq_pos iv388 (by norm_num) (by norm_num) (by norm_num)
private theorem iv390 : QIv ((q1 ^ 2 + (lam1_1 - p1) ^ 2)) (68774647630) (68781574234) :=
  qadd iv373 iv389
private theorem iv391 : QIv (nrm1) (8293048150710) (8293465755280) :=
  qsqrt iv390 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv392 : QIv ((q1 / nrm1)) (613531301139762) (613578550771150) :=
  qdiv_pos iv367 iv391 (by norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)
private theorem iv393 : QIv (((lam1_1 - p1) / nrm1)) (789606635089422) (789697458851040) :=
  qdiv_pos iv388 iv391 (by norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)

private lemma v1_0_eq : topRightSingVec2 wM1 0 = q1 / nrm1 := by
  have hqne : q1 ≠ 0 := by have h := (iv367).1; have hpos : (0 : ℝ) < (5088300835795 : ℝ) / QDr := div_pos (by norm_num) QDr_pos; intro hz; linarith
  have heq : topRightSingVec2 wM1 =
      ![q1 / nrm1, (lam1_1 - p1) / nrm1] := by
    unfold topRightSingVec2; dsimp only
    exact if_pos hqne
  simpa using congrFun heq 0
private lemma v1_1_eq : topRightSingVec2 wM1 1 = (lam1_1 - p1) / nrm1 := by
  have hqne : q1 ≠ 0 := by have h := (iv367).1; have hpos : (0 : ℝ) < (5088300835795 : ℝ) / QDr := div_pos (by norm_num) QDr_pos; intro hz; linarith
  have heq : topRightSingVec2 wM1 =
      ![q1 / nrm1, (lam1_1 - p1) / nrm1] := by
    unfold topRightSingVec2; dsimp only
    exact if_pos hqne
  simpa using congrFun heq 1

private theorem iv394 : QIv (topRightSingVec2 wM1 0) (613531301139762) (613578550771150) :=
  by rw [v1_0_eq]; exact iv392
private theorem iv395 : QIv (topRightSingVec2 wM1 1) (789606635089422) (789697458851040) :=
  by rw [v1_1_eq]; exact iv393
private theorem iv396 : QIv ((wM1 0 0 * topRightSingVec2 wM1 0)) (39367099556821) (39370728926287) :=
  qmul_pp iv341 iv394 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv397 : QIv ((wM1 0 1 * topRightSingVec2 wM1 1)) (63230902247243) (63238837152756) :=
  qmul_pp iv346 iv395 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv398 : QIv ((wM1 0 0 * topRightSingVec2 wM1 0 + wM1 0 1 * topRightSingVec2 wM1 1)) (102598001804064) (102609566079043) :=
  qadd iv396 iv397
private theorem iv399 : QIv (((wM1.mulVec (topRightSingVec2 wM1)) 0)) (102598001804064) (102609566079043) :=
  by simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact iv398
private theorem iv400 : QIv ((wM1 1 0 * topRightSingVec2 wM1 0)) (1746838742235) (1747091740437) :=
  qmul_pp iv351 iv394 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv401 : QIv ((wM1 1 1 * topRightSingVec2 wM1 1)) (-13853160616767) (-13851436383857) :=
  qmul_np iv356 iv395 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv402 : QIv ((wM1 1 0 * topRightSingVec2 wM1 0 + wM1 1 1 * topRightSingVec2 wM1 1)) (-12106321874532) (-12104344643420) :=
  qadd iv400 iv401
private theorem iv403 : QIv (((wM1.mulVec (topRightSingVec2 wM1)) 1)) (-12106321874532) (-12104344643420) :=
  by simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact iv402
private theorem iv404 : QIv ((bestRank1Approx2 wM1 0 0)) (62947085541187) (62959028850036) :=
  qmul_pp iv399 iv394 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv405 : QIv ((bestRank1Approx2 wM1 0 1)) (81012062971405) (81030513586429) :=
  qmul_pp iv399 iv395 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv406 : QIv ((bestRank1Approx2 wM1 1 0)) (-7428179430945) (-7426394318521) :=
  qmul_np iv403 iv394 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv407 : QIv ((bestRank1Approx2 wM1 1 1)) (-9560331620351) (-9557670843853) :=
  qmul_np iv403 iv395 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma wCurvA_entry (r c : Fin 2) :
    wCurvA r c = (bestRank1Approx2 wM1 r 0 * wSmh 0 c + bestRank1Approx2 wM1 r 1 * wSmh 1 c) / wW r := by
  simp [wCurvA, closedFormCurvUpdate2, closedFormRRR2, wM1, wCovTY, wW, wT, wFirstA, wFirstB, wSmh, wS, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]; ring

private theorem iv408 : QIv ((bestRank1Approx2 wM1 0 0 * wSmh 0 0)) (1929244915508922) (1929610962170707) :=
  qmul_pp iv404 iv12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv409 : QIv ((bestRank1Approx2 wM1 0 1 * wSmh 1 0)) (-1821954445837707) (-1821539587514406) :=
  qmul_pn iv405 iv18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv410 : QIv ((bestRank1Approx2 wM1 0 0 * wSmh 0 0 + bestRank1Approx2 wM1 0 1 * wSmh 1 0)) (107290469671215) (108071374656301) :=
  qadd iv408 iv409
private theorem iv411 : QIv (((bestRank1Approx2 wM1 0 0 * wSmh 0 0 + bestRank1Approx2 wM1 0 1 * wSmh 1 0) / wW 0)) (384163107775809) (386959257833515) :=
  qdiv_pos iv410 iv255 (by norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)
private theorem iv412 : QIv (wCurvA 0 0) (384163107775809) (386959257833515) :=
  by rw [wCurvA_entry]; exact iv411
private theorem iv413 : QIv ((bestRank1Approx2 wM1 0 0 * wSmh 0 1)) (-1415620825315353) (-1415352282442182) :=
  qmul_pn iv404 iv15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv414 : QIv ((bestRank1Approx2 wM1 0 1 * wSmh 1 1)) (1832312433835798) (1832729745695800) :=
  qmul_pp iv405 iv21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv415 : QIv ((bestRank1Approx2 wM1 0 0 * wSmh 0 1 + bestRank1Approx2 wM1 0 1 * wSmh 1 1)) (416691608520445) (417377463253618) :=
  qadd iv413 iv414
private theorem iv416 : QIv (((bestRank1Approx2 wM1 0 0 * wSmh 0 1 + bestRank1Approx2 wM1 0 1 * wSmh 1 1) / wW 0)) (1492001515175232) (1494457472487037) :=
  qdiv_pos iv415 iv255 (by norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)
private theorem iv417 : QIv (wCurvA 0 1) (1492001515175232) (1494457472487037) :=
  by rw [wCurvA_entry]; exact iv416
private theorem iv418 : QIv ((bestRank1Approx2 wM1 1 0 * wSmh 0 0)) (-227663874756770) (-227609163417048) :=
  qmul_np iv406 iv12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv419 : QIv ((bestRank1Approx2 wM1 1 1 * wSmh 1 0)) (214902264773279) (214962091790303) :=
  qmul_nn iv407 iv18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv420 : QIv ((bestRank1Approx2 wM1 1 0 * wSmh 0 0 + bestRank1Approx2 wM1 1 1 * wSmh 1 0)) (-12761609983491) (-12647071626745) :=
  qadd iv418 iv419
private theorem iv421 : QIv (((bestRank1Approx2 wM1 1 0 * wSmh 0 0 + bestRank1Approx2 wM1 1 1 * wSmh 1 0) / wW 1)) (-32948961539872) (-32653236484999) :=
  qdiv_pos iv420 iv256 (by norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)
private theorem iv422 : QIv (wCurvA 1 0) (-32948961539872) (-32653236484999) :=
  by rw [wCurvA_entry]; exact iv421
private theorem iv423 : QIv ((bestRank1Approx2 wM1 1 0 * wSmh 0 1)) (166980950089530) (167021087978852) :=
  qmul_nn iv406 iv15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv424 : QIv ((bestRank1Approx2 wM1 1 1 * wSmh 1 1)) (-216233408426378) (-216173227583196) :=
  qmul_np iv407 iv21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv425 : QIv ((bestRank1Approx2 wM1 1 0 * wSmh 0 1 + bestRank1Approx2 wM1 1 1 * wSmh 1 1)) (-49252458336848) (-49152139604344) :=
  qadd iv423 iv424
private theorem iv426 : QIv (((bestRank1Approx2 wM1 1 0 * wSmh 0 1 + bestRank1Approx2 wM1 1 1 * wSmh 1 1) / wW 1)) (-127163998710528) (-126904985249730) :=
  qdiv_pos iv425 iv256 (by norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)
private theorem iv427 : QIv (wCurvA 1 1) (-127163998710528) (-126904985249730) :=
  by rw [wCurvA_entry]; exact iv426
private theorem iv428 : QIv ((wCurvA 0 0 * meanVec wYt 0)) (281719612368926) (283770122411245) :=
  qmul_pp iv412 iv109 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv429 : QIv ((wCurvA 0 1 * meanVec wYt 1)) (692441728837735) (693581544923473) :=
  qmul_pp iv417 iv110 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv430 : QIv ((wCurvA 0 0 * meanVec wYt 0 + wCurvA 0 1 * meanVec wYt 1)) (974161341206661) (977351667334718) :=
  qadd iv428 iv429
private theorem iv431 : QIv ((meanVec wT 0 - (wCurvA 0 0 * meanVec wYt 0 + wCurvA 0 1 * meanVec wYt 1))) (1022636955085174) (1025827476258316) :=
  qsub iv286 iv430
private theorem iv432 : QIv (wCurvB 0) (1022636955085174) (1025827476258316) :=
  by simp only [wCurvB, closedFormCurvUpdate2, closedFormBias2, optBias, wCurvA, wT, wW, wFirstA, wFirstB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact iv431
private theorem iv433 : QIv ((wCurvA 1 0 * meanVec wYt 0)) (-24162571795907) (-23945706755665) :=
  qmul_np iv422 iv109 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv434 : QIv ((wCurvA 1 1 * meanVec wYt 1)) (-59017137863092) (-58896929051797) :=
  qmul_np iv427 iv110 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv435 : QIv ((wCurvA 1 0 * meanVec wYt 0 + wCurvA 1 1 * meanVec wYt 1)) (-83179709658999) (-82842635807462) :=
  qadd iv433 iv434
private theorem iv436 : QIv ((meanVec wT 1 - (wCurvA 1 0 * meanVec wYt 0 + wCurvA 1 1 * meanVec wYt 1))) (1348510278435392) (1348847381452727) :=
  qsub iv296 iv435
private theorem iv437 : QIv (wCurvB 1) (1348510278435392) (1348847381452727) :=
  by simp only [wCurvB, closedFormCurvUpdate2, closedFormBias2, optBias, wCurvA, wT, wW, wFirstA, wFirstB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact iv436
private theorem iv438 : QIv ((wCurvA 0 0 * wYt 0 0)) (192081553887904) (193479628916758) :=
  qmul_pp iv412 iv123 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv439 : QIv ((wCurvA 0 1 * wYt 0 1)) (298400303035046) (298891494497408) :=
  qmul_pp iv417 iv124 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv440 : QIv ((wCurvA 0 0 * wYt 0 0 + wCurvA 0 1 * wYt 0 1)) (490481856922950) (492371123414166) :=
  qadd iv438 iv439
private theorem iv441 : QIv ((wCurvA 0 0 * wYt 0 0 + wCurvA 0 1 * wYt 0 1 + wCurvB 0)) (1513118812008124) (1518198599672482) :=
  qadd iv440 iv432
private theorem iv442 : QIv (preAct wCurvA wCurvB (wYt 0) 0) (1513118812008124) (1518198599672482) :=
  by simp only [preAct, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact iv441
private theorem iv443 : QIv ((preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)) (-1151562954339) (3928334167598) :=
  qsub iv442 iv139
private theorem iv444 : QIv ((wCurvA 1 0 * wYt 0 0)) (-16474480769936) (-16326618242499) :=
  qmul_np iv422 iv123 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv445 : QIv ((wCurvA 1 1 * wYt 0 1)) (-25432799742106) (-25380997049946) :=
  qmul_np iv427 iv124 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv446 : QIv ((wCurvA 1 0 * wYt 0 0 + wCurvA 1 1 * wYt 0 1)) (-41907280512042) (-41707615292445) :=
  qadd iv444 iv445
private theorem iv447 : QIv ((wCurvA 1 0 * wYt 0 0 + wCurvA 1 1 * wYt 0 1 + wCurvB 1)) (1306602997923350) (1307139766160282) :=
  qadd iv446 iv437
private theorem iv448 : QIv (preAct wCurvA wCurvB (wYt 0) 1) (1306602997923350) (1307139766160282) :=
  by simp only [preAct, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact iv447
private theorem iv449 : QIv ((preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)) (1533954252521) (2070733528950) :=
  qsub iv448 iv158
private theorem iv450 : QIv ((wCurvA 0 0 * wYt 1 0)) (307330486220647) (309567406266812) :=
  qmul_pp iv412 iv125 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv451 : QIv ((wCurvA 0 1 * wYt 1 1)) (746000757587616) (747228736243519) :=
  qmul_pp iv417 iv126 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv452 : QIv ((wCurvA 0 0 * wYt 1 0 + wCurvA 0 1 * wYt 1 1)) (1053331243808263) (1056796142510331) :=
  qadd iv450 iv451
private theorem iv453 : QIv ((wCurvA 0 0 * wYt 1 0 + wCurvA 0 1 * wYt 1 1 + wCurvB 0)) (2075968198893437) (2082623618768647) :=
  qadd iv452 iv432
private theorem iv454 : QIv (preAct wCurvA wCurvB (wYt 1) 0) (2075968198893437) (2082623618768647) :=
  by simp only [preAct, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact iv453
private theorem iv455 : QIv ((preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)) (-9920769977802) (-3265206700521) :=
  qsub iv454 iv177
private theorem iv456 : QIv ((wCurvA 1 0 * wYt 1 0)) (-26359169231898) (-26122589187999) :=
  qmul_np iv422 iv125 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv457 : QIv ((wCurvA 1 1 * wYt 1 1)) (-63581999355264) (-63452492624865) :=
  qmul_np iv427 iv126 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv458 : QIv ((wCurvA 1 0 * wYt 1 0 + wCurvA 1 1 * wYt 1 1)) (-89941168587162) (-89575081812864) :=
  qadd iv456 iv457
private theorem iv459 : QIv ((wCurvA 1 0 * wYt 1 0 + wCurvA 1 1 * wYt 1 1 + wCurvB 1)) (1258569109848230) (1259272299639863) :=
  qadd iv458 iv437
private theorem iv460 : QIv (preAct wCurvA wCurvB (wYt 1) 1) (1258569109848230) (1259272299639863) :=
  by simp only [preAct, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact iv459
private theorem iv461 : QIv ((preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)) (-1065847887379) (-362643634291) :=
  qsub iv460 iv196
private theorem iv462 : QIv ((wCurvA 0 0 * wYt 2 0)) (345746796998228) (348263332050164) :=
  qmul_pp iv412 iv127 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv463 : QIv ((wCurvA 0 1 * wYt 2 1)) (1032924125890544) (1034624404029489) :=
  qmul_pp iv417 iv128 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv464 : QIv ((wCurvA 0 0 * wYt 2 0 + wCurvA 0 1 * wYt 2 1)) (1378670922888772) (1382887736079653) :=
  qadd iv462 iv463
private theorem iv465 : QIv ((wCurvA 0 0 * wYt 2 0 + wCurvA 0 1 * wYt 2 1 + wCurvB 0)) (2401307877973946) (2408715212337969) :=
  qadd iv464 iv432
private theorem iv466 : QIv (preAct wCurvA wCurvB (wYt 2) 0) (2401307877973946) (2408715212337969) :=
  by simp only [preAct, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact iv465
private theorem iv467 : QIv ((preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)) (798946263447) (8206440224160) :=
  qsub iv466 iv215
private theorem iv468 : QIv ((wCurvA 1 0 * wYt 2 0)) (-29654065385885) (-29387912836499) :=
  qmul_np iv422 iv127 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv469 : QIv ((wCurvA 1 1 * wYt 2 1)) (-88036614491905) (-87857297480582) :=
  qmul_np iv427 iv128 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv470 : QIv ((wCurvA 1 0 * wYt 2 0 + wCurvA 1 1 * wYt 2 1)) (-117690679877790) (-117245210317081) :=
  qadd iv468 iv469
private theorem iv471 : QIv ((wCurvA 1 0 * wYt 2 0 + wCurvA 1 1 * wYt 2 1 + wCurvB 1)) (1230819598557602) (1231602171135646) :=
  qadd iv470 iv437
private theorem iv472 : QIv (preAct wCurvA wCurvB (wYt 2) 1) (1230819598557602) (1231602171135646) :=
  by simp only [preAct, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact iv471
private theorem iv473 : QIv ((preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)) (-3808351517018) (-3025762845751) :=
  qsub iv472 iv234
private theorem iv474 : QIv ((effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 * secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 * secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0)) (26190732362) (26202370337) :=
  qadd iv259 iv267
private theorem iv475 : QIv (((effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 * secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 * secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0) + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 * secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0)) (54741771078) (54755181829) :=
  qadd iv474 iv275
private theorem iv476 : QIv (curvBiasNum psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0) (54741771078) (54755181829) :=
  by simp only [curvBiasNum, Fin.sum_univ_three]; exact iv475
private theorem iv477 : QIv ((((3 : ℝ) / (1 : ℝ)) * wW 0 ^ 2)) (233997988012653) (233998048511706) :=
  by simpa only [Int.cast_ofNat, Int.cast_one] using qscale_pos iv257 (p := 3) (q := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv478 : QIv (((3 : ℝ) * wW 0 ^ 2)) (233997988012653) (233998048511706) :=
  by simpa only [div_one] using iv477
private theorem iv479 : QIv ((curvBiasNum psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 ^ 2)) (2996661) (2998130) :=
  qsq_pos iv476 (by norm_num) (by norm_num) (by norm_num)
private theorem iv480 : QIv ((curvBiasNum psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 ^ 2 / ((3 : ℝ) * wW 0 ^ 2))) (12806350) (12812632) :=
  qdiv_pos iv479 iv478 (by norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)
private theorem iv481 : QIv ((effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 * secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 * secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1)) (-4627112894103) (-4627109241104) :=
  qadd iv263 iv271
private theorem iv482 : QIv (((effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 * secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 * secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1) + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 * secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1)) (349369822201) (349376168919) :=
  qadd iv481 iv279
private theorem iv483 : QIv (curvBiasNum psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1) (349369822201) (349376168919) :=
  by simp only [curvBiasNum, Fin.sum_univ_three]; exact iv482
private theorem iv484 : QIv ((((3 : ℝ) / (1 : ℝ)) * wW 1 ^ 2)) (450037524763923) (450037541830584) :=
  by simpa only [Int.cast_ofNat, Int.cast_one] using qscale_pos iv258 (p := 3) (q := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv485 : QIv (((3 : ℝ) * wW 1 ^ 2)) (450037524763923) (450037541830584) :=
  by simpa only [div_one] using iv484
private theorem iv486 : QIv ((curvBiasNum psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 ^ 2)) (122059272) (122063708) :=
  qsq_pos iv483 (by norm_num) (by norm_num) (by norm_num)
private theorem iv487 : QIv ((curvBiasNum psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 ^ 2 / ((3 : ℝ) * wW 1 ^ 2))) (271220199) (271230068) :=
  qdiv_pos iv486 iv485 (by norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)
private theorem iv488 : QIv ((curvBiasNum psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 ^ 2 / ((3 : ℝ) * wW 0 ^ 2) + curvBiasNum psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 ^ 2 / ((3 : ℝ) * wW 1 ^ 2))) (284026549) (284042700) :=
  qadd iv480 iv487
private theorem iv489 : QIv (biasGain psi2_d1 psi2_d2 wW wYt wU wFirstA wFirstB) (284026549) (284042700) :=
  by simp only [biasGain, Fin.sum_univ_two, Nat.cast_ofNat]; exact iv488
private theorem iv490 : QIv ((wFirstA 0 0 * centered wYt 0 0)) (-130944482212209) (-130944468145948) :=
  qmul_pn iv96 iv303 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv491 : QIv ((wFirstA 0 1 * centered wYt 0 1)) (-355007901340064) (-355007887378454) :=
  qmul_pn iv100 iv304 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv492 : QIv ((wFirstA 0 0 * centered wYt 0 0 + wFirstA 0 1 * centered wYt 0 1)) (-485952383552273) (-485952355524402) :=
  qadd iv490 iv491
private theorem iv493 : QIv (((wFirstA.mulVec (centered wYt 0)) 0)) (-485952383552273) (-485952355524402) :=
  by simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact iv492
private theorem iv494 : QIv ((centered wT 0 0 - (wFirstA.mulVec (centered wYt 0)) 0)) (-1191421636512) (-1190978727510) :=
  qsub iv288 iv493
private theorem iv495 : QIv (((centered wT 0 0 - (wFirstA.mulVec (centered wYt 0)) 0) ^ 2)) (1418430329) (1419485516) :=
  qsq_neg iv494 (by norm_num) (by norm_num) (by norm_num)
private theorem iv496 : QIv ((wW 0 ^ 2 * (centered wT 0 0 - (wFirstA.mulVec (centered wYt 0)) 0) ^ 2)) (110636614) (110718947) :=
  qmul_pp iv257 iv495 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv497 : QIv ((wFirstA 1 0 * centered wYt 0 0)) (10407888400127) (10407889820217) :=
  qmul_nn iv104 iv303 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv498 : QIv ((wFirstA 1 1 * centered wYt 0 1)) (28217171443682) (28217172848821) :=
  qmul_nn iv108 iv304 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv499 : QIv ((wFirstA 1 0 * centered wYt 0 0 + wFirstA 1 1 * centered wYt 0 1)) (38625059843809) (38625062669038) :=
  qadd iv497 iv498
private theorem iv500 : QIv (((wFirstA.mulVec (centered wYt 0)) 1)) (38625059843809) (38625062669038) :=
  by simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact iv499
private theorem iv501 : QIv ((centered wT 0 1 - (wFirstA.mulVec (centered wYt 0)) 1)) (-14617237557490) (-14617183957106) :=
  qsub iv298 iv500
private theorem iv502 : QIv (((centered wT 0 1 - (wFirstA.mulVec (centered wYt 0)) 1) ^ 2)) (213662066835) (213663633813) :=
  qsq_neg iv501 (by norm_num) (by norm_num) (by norm_num)
private theorem iv503 : QIv ((wW 1 ^ 2 * (centered wT 0 1 - (wFirstA.mulVec (centered wYt 0)) 1) ^ 2)) (32051982564) (32052218847) :=
  qmul_pp iv258 iv502 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv504 : QIv (((wW 0 ^ 2 * (centered wT 0 0 - (wFirstA.mulVec (centered wYt 0)) 0) ^ 2) + (wW 1 ^ 2 * (centered wT 0 1 - (wFirstA.mulVec (centered wYt 0)) 1) ^ 2))) (32162619178) (32162937794) :=
  qadd iv496 iv503
private theorem iv505 : QIv ((wFirstA 0 0 * centered wYt 1 0)) (37412705184556) (37412709203489) :=
  qmul_pp iv96 iv305 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv506 : QIv ((wFirstA 0 1 * centered wYt 1 1)) (48253499255322) (48253501153019) :=
  qmul_pp iv100 iv306 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv507 : QIv ((wFirstA 0 0 * centered wYt 1 0 + wFirstA 0 1 * centered wYt 1 1)) (85666204439878) (85666210356508) :=
  qadd iv505 iv506
private theorem iv508 : QIv (((wFirstA.mulVec (centered wYt 1)) 0)) (85666204439878) (85666210356508) :=
  by simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact iv507
private theorem iv509 : QIv ((centered wT 1 0 - (wFirstA.mulVec (centered wYt 1)) 0)) (1323091853626) (1323475695126) :=
  qsub iv290 iv508
private theorem iv510 : QIv (((centered wT 1 0 - (wFirstA.mulVec (centered wYt 1)) 0) ^ 2)) (1750572053) (1751587916) :=
  qsq_pos iv509 (by norm_num) (by norm_num) (by norm_num)
private theorem iv511 : QIv ((wW 0 ^ 2 * (centered wT 1 0 - (wFirstA.mulVec (centered wYt 1)) 0) ^ 2)) (136543446) (136622719) :=
  qmul_pp iv257 iv510 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv512 : QIv ((wFirstA 1 0 * centered wYt 1 0)) (-2973682805777) (-2973682400036) :=
  qmul_np iv104 iv305 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv513 : QIv ((wFirstA 1 1 * centered wYt 1 1)) (-3835343882365) (-3835343691374) :=
  qmul_np iv108 iv306 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv514 : QIv ((wFirstA 1 0 * centered wYt 1 0 + wFirstA 1 1 * centered wYt 1 1)) (-6809026688142) (-6809026091410) :=
  qadd iv512 iv513
private theorem iv515 : QIv (((wFirstA.mulVec (centered wYt 1)) 1)) (-6809026688142) (-6809026091410) :=
  by simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact iv514
private theorem iv516 : QIv ((centered wT 1 1 - (wFirstA.mulVec (centered wYt 1)) 1)) (47014654385776) (47014714728449) :=
  qsub iv300 iv515
private theorem iv517 : QIv (((centered wT 1 1 - (wFirstA.mulVec (centered wYt 1)) 1) ^ 2)) (2210377727013) (2210383400998) :=
  qsq_pos iv516 (by norm_num) (by norm_num) (by norm_num)
private theorem iv518 : QIv ((wW 1 ^ 2 * (centered wT 1 1 - (wFirstA.mulVec (centered wYt 1)) 1) ^ 2)) (331584307019) (331585170763) :=
  qmul_pp iv258 iv517 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv519 : QIv (((wW 0 ^ 2 * (centered wT 1 0 - (wFirstA.mulVec (centered wYt 1)) 0) ^ 2) + (wW 1 ^ 2 * (centered wT 1 1 - (wFirstA.mulVec (centered wYt 1)) 1) ^ 2))) (331720850465) (331721793482) :=
  qadd iv511 iv518
private theorem iv520 : QIv ((wFirstA 0 0 * centered wYt 2 0)) (93531762961391) (93531773008721) :=
  qmul_pp iv96 iv307 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv521 : QIv ((wFirstA 0 1 * centered wYt 2 1)) (306754388123130) (306754400187046) :=
  qmul_pp iv100 iv308 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv522 : QIv ((wFirstA 0 0 * centered wYt 2 0 + wFirstA 0 1 * centered wYt 2 1)) (400286151084521) (400286173195767) :=
  qadd iv520 iv521
private theorem iv523 : QIv (((wFirstA.mulVec (centered wYt 2)) 0)) (400286151084521) (400286173195767) :=
  by simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact iv522
private theorem iv524 : QIv ((centered wT 2 0 - (wFirstA.mulVec (centered wYt 2)) 0)) (-132283380242) (-131883804489) :=
  qsub iv292 iv523
private theorem iv525 : QIv (((centered wT 2 0 - (wFirstA.mulVec (centered wYt 2)) 0) ^ 2)) (17393337) (17498893) :=
  qsq_neg iv524 (by norm_num) (by norm_num) (by norm_num)
private theorem iv526 : QIv ((wW 0 ^ 2 * (centered wT 2 0 - (wFirstA.mulVec (centered wYt 2)) 0) ^ 2)) (1356668) (1364903) :=
  qmul_pp iv257 iv525 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv527 : QIv ((wFirstA 1 0 * centered wYt 2 0)) (-7434207014441) (-7434206000090) :=
  qmul_np iv104 iv307 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv528 : QIv ((wFirstA 1 1 * centered wYt 2 1)) (-24381828966457) (-24381827752308) :=
  qmul_np iv108 iv308 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv529 : QIv ((wFirstA 1 0 * centered wYt 2 0 + wFirstA 1 1 * centered wYt 2 1)) (-31816035980898) (-31816033752398) :=
  qadd iv527 iv528
private theorem iv530 : QIv (((wFirstA.mulVec (centered wYt 2)) 1)) (-31816035980898) (-31816033752398) :=
  by simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact iv529
private theorem iv531 : QIv ((centered wT 2 1 - (wFirstA.mulVec (centered wYt 2)) 1)) (-32397507150910) (-32397440448718) :=
  qsub iv302 iv530
private theorem iv532 : QIv (((centered wT 2 1 - (wFirstA.mulVec (centered wYt 2)) 1) ^ 2)) (1049594147628) (1049598469594) :=
  qsq_neg iv531 (by norm_num) (by norm_num) (by norm_num)
private theorem iv533 : QIv ((wW 1 ^ 2 * (centered wT 2 1 - (wFirstA.mulVec (centered wYt 2)) 1) ^ 2)) (157452250735) (157452905056) :=
  qmul_pp iv258 iv532 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv534 : QIv (((wW 0 ^ 2 * (centered wT 2 0 - (wFirstA.mulVec (centered wYt 2)) 0) ^ 2) + (wW 1 ^ 2 * (centered wT 2 1 - (wFirstA.mulVec (centered wYt 2)) 1) ^ 2))) (157453607403) (157454269959) :=
  qadd iv526 iv533
private theorem iv535 : QIv ((((wW 0 ^ 2 * (centered wT 0 0 - (wFirstA.mulVec (centered wYt 0)) 0) ^ 2) + (wW 1 ^ 2 * (centered wT 0 1 - (wFirstA.mulVec (centered wYt 0)) 1) ^ 2)) + ((wW 0 ^ 2 * (centered wT 1 0 - (wFirstA.mulVec (centered wYt 1)) 0) ^ 2) + (wW 1 ^ 2 * (centered wT 1 1 - (wFirstA.mulVec (centered wYt 1)) 1) ^ 2)))) (363883469643) (363884731276) :=
  qadd iv504 iv519
private theorem iv536 : QIv (((((wW 0 ^ 2 * (centered wT 0 0 - (wFirstA.mulVec (centered wYt 0)) 0) ^ 2) + (wW 1 ^ 2 * (centered wT 0 1 - (wFirstA.mulVec (centered wYt 0)) 1) ^ 2)) + ((wW 0 ^ 2 * (centered wT 1 0 - (wFirstA.mulVec (centered wYt 1)) 0) ^ 2) + (wW 1 ^ 2 * (centered wT 1 1 - (wFirstA.mulVec (centered wYt 1)) 1) ^ 2))) + ((wW 0 ^ 2 * (centered wT 2 0 - (wFirstA.mulVec (centered wYt 2)) 0) ^ 2) + (wW 1 ^ 2 * (centered wT 2 1 - (wFirstA.mulVec (centered wYt 2)) 1) ^ 2)))) (521337077046) (521339001235) :=
  qadd iv535 iv534
private theorem iv537 : QIv (weightedCenteredLoss wW wT wYt wFirstA) (521337077046) (521339001235) :=
  by simp only [weightedCenteredLoss, Fin.sum_univ_three, Fin.sum_univ_two]; exact iv536
private theorem iv538 : QIv ((wCurvA 0 0 * centered wYt 0 0)) (-90290493494488) (-89638058481021) :=
  qmul_pn iv412 iv303 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv539 : QIv ((wCurvA 0 1 * centered wYt 0 1)) (-394690050426065) (-394041425802689) :=
  qmul_pn iv417 iv304 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv540 : QIv ((wCurvA 0 0 * centered wYt 0 0 + wCurvA 0 1 * centered wYt 0 1)) (-484980543920553) (-483679484283710) :=
  qadd iv538 iv539
private theorem iv541 : QIv (((wCurvA.mulVec (centered wYt 0)) 0)) (-484980543920553) (-483679484283710) :=
  by simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact iv540
private theorem iv542 : QIv ((centered wT 0 0 - (wCurvA.mulVec (centered wYt 0)) 0)) (-3464292877204) (-2162818359230) :=
  qsub iv288 iv541
private theorem iv543 : QIv (((centered wT 0 0 - (wCurvA.mulVec (centered wYt 0)) 0) ^ 2)) (4677783255) (12001325140) :=
  qsq_neg iv542 (by norm_num) (by norm_num) (by norm_num)
private theorem iv544 : QIv ((wW 0 ^ 2 * (centered wT 0 0 - (wCurvA.mulVec (centered wYt 0)) 0) ^ 2)) (364863956) (936095555) :=
  qmul_pp iv257 iv543 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv545 : QIv ((wCurvA 1 0 * centered wYt 0 0)) (7619088513166) (7688091025971) :=
  qmul_nn iv422 iv303 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv546 : QIv ((wCurvA 1 1 * centered wYt 0 1)) (33515932001851) (33584338120986) :=
  qmul_nn iv427 iv304 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv547 : QIv ((wCurvA 1 0 * centered wYt 0 0 + wCurvA 1 1 * centered wYt 0 1)) (41135020515017) (41272429146957) :=
  qadd iv545 iv546
private theorem iv548 : QIv (((wCurvA.mulVec (centered wYt 0)) 1)) (41135020515017) (41272429146957) :=
  by simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact iv547
private theorem iv549 : QIv ((centered wT 0 1 - (wCurvA.mulVec (centered wYt 0)) 1)) (-17264604035409) (-17127144628314) :=
  qsub iv298 iv548
private theorem iv550 : QIv (((centered wT 0 1 - (wCurvA.mulVec (centered wYt 0)) 1) ^ 2)) (293339083119) (298066552500) :=
  qsq_neg iv549 (by norm_num) (by norm_num) (by norm_num)
private theorem iv551 : QIv ((wW 1 ^ 2 * (centered wT 0 1 - (wCurvA.mulVec (centered wYt 0)) 1) ^ 2)) (44004531627) (44713712864) :=
  qmul_pp iv258 iv550 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv552 : QIv (((wW 0 ^ 2 * (centered wT 0 0 - (wCurvA.mulVec (centered wYt 0)) 0) ^ 2) + (wW 1 ^ 2 * (centered wT 0 1 - (wCurvA.mulVec (centered wYt 0)) 1) ^ 2))) (44369395583) (45649808419) :=
  qadd iv544 iv551
private theorem iv553 : QIv ((wCurvA 0 0 * centered wYt 1 0)) (25610873851720) (25797283855568) :=
  qmul_pp iv412 iv305 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv554 : QIv ((wCurvA 0 1 * centered wYt 1 1)) (53559028749878) (53647191320048) :=
  qmul_pp iv417 iv306 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv555 : QIv ((wCurvA 0 0 * centered wYt 1 0 + wCurvA 0 1 * centered wYt 1 1)) (79169902601598) (79444475175616) :=
  qadd iv553 iv554
private theorem iv556 : QIv (((wCurvA.mulVec (centered wYt 1)) 0)) (79169902601598) (79444475175616) :=
  by simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact iv555
private theorem iv557 : QIv ((centered wT 1 0 - (wCurvA.mulVec (centered wYt 1)) 0)) (7544827034518) (7819777533406) :=
  qsub iv290 iv556
private theorem iv558 : QIv (((centered wT 1 0 - (wCurvA.mulVec (centered wYt 1)) 0) ^ 2)) (56924414980) (61148920672) :=
  qsq_pos iv557 (by norm_num) (by norm_num) (by norm_num)
private theorem iv559 : QIv ((wW 0 ^ 2 * (centered wT 1 0 - (wCurvA.mulVec (centered wYt 1)) 0) ^ 2)) (4440066191) (4769576036) :=
  qmul_pp iv257 iv558 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv560 : QIv ((wCurvA 1 0 * centered wYt 1 0)) (-2196597435992) (-2176882432333) :=
  qmul_np iv422 iv305 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv561 : QIv ((wCurvA 1 1 * centered wYt 1 1)) (-4564861492173) (-4555563573067) :=
  qmul_np iv427 iv306 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv562 : QIv ((wCurvA 1 0 * centered wYt 1 0 + wCurvA 1 1 * centered wYt 1 1)) (-6761458928165) (-6732446005400) :=
  qadd iv560 iv561
private theorem iv563 : QIv (((wCurvA.mulVec (centered wYt 1)) 1)) (-6761458928165) (-6732446005400) :=
  by simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact iv562
private theorem iv564 : QIv ((centered wT 1 1 - (wCurvA.mulVec (centered wYt 1)) 1)) (46938074299766) (46967146968472) :=
  qsub iv300 iv563
private theorem iv565 : QIv (((centered wT 1 1 - (wCurvA.mulVec (centered wYt 1)) 1) ^ 2)) (2203182818970) (2205912894359) :=
  qsq_pos iv564 (by norm_num) (by norm_num) (by norm_num)
private theorem iv566 : QIv ((wW 1 ^ 2 * (centered wT 1 1 - (wCurvA.mulVec (centered wYt 1)) 1) ^ 2)) (330504980817) (330914538824) :=
  qmul_pp iv258 iv565 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv567 : QIv (((wW 0 ^ 2 * (centered wT 1 0 - (wCurvA.mulVec (centered wYt 1)) 0) ^ 2) + (wW 1 ^ 2 * (centered wT 1 1 - (wCurvA.mulVec (centered wYt 1)) 1) ^ 2))) (334945047008) (335684114860) :=
  qadd iv559 iv566
private theorem iv568 : QIv ((wCurvA 0 0 * centered wYt 2 0)) (64027184629301) (64493209638920) :=
  qmul_pp iv412 iv307 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv569 : QIv ((wCurvA 0 1 * centered wYt 2 1)) (340482397052809) (341042859106018) :=
  qmul_pp iv417 iv308 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv570 : QIv ((wCurvA 0 0 * centered wYt 2 0 + wCurvA 0 1 * centered wYt 2 1)) (404509581682110) (405536068744938) :=
  qadd iv568 iv569
private theorem iv571 : QIv (((wCurvA.mulVec (centered wYt 2)) 0)) (404509581682110) (405536068744938) :=
  by simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact iv570
private theorem iv572 : QIv ((centered wT 2 0 - (wCurvA.mulVec (centered wYt 2)) 0)) (-5382178929413) (-4355314402078) :=
  qsub iv292 iv571
private theorem iv573 : QIv (((centered wT 2 0 - (wCurvA.mulVec (centered wYt 2)) 0) ^ 2)) (18968763540) (28967850029) :=
  qsq_neg iv572 (by norm_num) (by norm_num) (by norm_num)
private theorem iv574 : QIv ((wW 0 ^ 2 * (centered wT 2 0 - (wCurvA.mulVec (centered wYt 2)) 0) ^ 2)) (1479550834) (2259473459) :=
  qmul_pp iv257 iv573 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv575 : QIv ((wCurvA 1 0 * centered wYt 2 0)) (-5491493589979) (-5442206080833) :=
  qmul_np iv422 iv307 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv576 : QIv ((wCurvA 1 1 * centered wYt 2 1)) (-29019476628813) (-28960368428784) :=
  qmul_np iv427 iv308 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv577 : QIv ((wCurvA 1 0 * centered wYt 2 0 + wCurvA 1 1 * centered wYt 2 1)) (-34510970218792) (-34402574509617) :=
  qadd iv575 iv576
private theorem iv578 : QIv (((wCurvA.mulVec (centered wYt 2)) 1)) (-34510970218792) (-34402574509617) :=
  by simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact iv577
private theorem iv579 : QIv ((centered wT 2 1 - (wCurvA.mulVec (centered wYt 2)) 1)) (-29810966393691) (-29702506210824) :=
  qsub iv302 iv578
private theorem iv580 : QIv (((centered wT 2 1 - (wCurvA.mulVec (centered wYt 2)) 1) ^ 2)) (882238875204) (888693717326) :=
  qsq_neg iv579 (by norm_num) (by norm_num) (by norm_num)
private theorem iv581 : QIv ((wW 1 ^ 2 * (centered wT 2 1 - (wCurvA.mulVec (centered wYt 2)) 1) ^ 2)) (132346866549) (133315178662) :=
  qmul_pp iv258 iv580 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv582 : QIv (((wW 0 ^ 2 * (centered wT 2 0 - (wCurvA.mulVec (centered wYt 2)) 0) ^ 2) + (wW 1 ^ 2 * (centered wT 2 1 - (wCurvA.mulVec (centered wYt 2)) 1) ^ 2))) (133826417383) (135574652121) :=
  qadd iv574 iv581
private theorem iv583 : QIv ((((wW 0 ^ 2 * (centered wT 0 0 - (wCurvA.mulVec (centered wYt 0)) 0) ^ 2) + (wW 1 ^ 2 * (centered wT 0 1 - (wCurvA.mulVec (centered wYt 0)) 1) ^ 2)) + ((wW 0 ^ 2 * (centered wT 1 0 - (wCurvA.mulVec (centered wYt 1)) 0) ^ 2) + (wW 1 ^ 2 * (centered wT 1 1 - (wCurvA.mulVec (centered wYt 1)) 1) ^ 2)))) (379314442591) (381333923279) :=
  qadd iv552 iv567
private theorem iv584 : QIv (((((wW 0 ^ 2 * (centered wT 0 0 - (wCurvA.mulVec (centered wYt 0)) 0) ^ 2) + (wW 1 ^ 2 * (centered wT 0 1 - (wCurvA.mulVec (centered wYt 0)) 1) ^ 2)) + ((wW 0 ^ 2 * (centered wT 1 0 - (wCurvA.mulVec (centered wYt 1)) 0) ^ 2) + (wW 1 ^ 2 * (centered wT 1 1 - (wCurvA.mulVec (centered wYt 1)) 1) ^ 2))) + ((wW 0 ^ 2 * (centered wT 2 0 - (wCurvA.mulVec (centered wYt 2)) 0) ^ 2) + (wW 1 ^ 2 * (centered wT 2 1 - (wCurvA.mulVec (centered wYt 2)) 1) ^ 2)))) (513140859974) (516908575400) :=
  qadd iv583 iv582
private theorem iv585 : QIv (weightedCenteredLoss wW wT wYt wCurvA) (513140859974) (516908575400) :=
  by simp only [weightedCenteredLoss, Fin.sum_univ_three, Fin.sum_univ_two]; exact iv584
private theorem iv586 : QIv ((weightedCenteredLoss wW wT wYt wFirstA - weightedCenteredLoss wW wT wYt wCurvA)) (4428501646) (8198141261) :=
  qsub iv537 iv585
private theorem iv587 : QIv (matGain psi2_d1 psi2_d2 wW wYt wU wFirstA wFirstB wCurvA) (4428501646) (8198141261) :=
  by unfold matGain; exact iv586
private theorem iv588 : QIv ((effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 ^ 2)) (77999329337551) (77999349503902) :=
  qsq_pos iv146 (by norm_num) (by norm_num) (by norm_num)
private theorem iv589 : QIv ((wW 0 ^ 2 - effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 ^ 2)) (-20166351) (20166351) :=
  qsub iv257 iv588
private theorem iv590 : QIv ((preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0) ^ 2) (0) (15431809333) :=
  qsq_mix iv443 (by norm_num) (by norm_num) (by norm_num)
private theorem iv591 : QIv (((wW 0 ^ 2 - effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 ^ 2) * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0) ^ 2)) (-312) (312) :=
  qmul_gen iv589 iv590 (by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num) (by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num)
private theorem iv592 : QIv ((effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 ^ 2)) (127541418521935) (127541421860799) :=
  qsq_pos iv165 (by norm_num) (by norm_num) (by norm_num)
private theorem iv593 : QIv ((wW 1 ^ 2 - effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 ^ 2)) (22471086393842) (22471095421593) :=
  qsub iv258 iv592
private theorem iv594 : QIv ((preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1) ^ 2) (2353015648) (4287937348) :=
  qsq_pos iv449 (by norm_num) (by norm_num) (by norm_num)
private theorem iv595 : QIv (((wW 1 ^ 2 - effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 ^ 2) * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1) ^ 2)) (52874817) (96354650) :=
  qmul_pp iv593 iv594 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv596 : QIv ((((wW 0 ^ 2 - effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 ^ 2) * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0) ^ 2) + ((wW 1 ^ 2 - effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 ^ 2) * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1) ^ 2))) (52874505) (96354962) :=
  qadd iv591 iv595
private theorem iv597 : QIv ((effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 ^ 2)) (21228270126604) (21228276667047) :=
  qsq_pos iv184 (by norm_num) (by norm_num) (by norm_num)
private theorem iv598 : QIv ((wW 0 ^ 2 - effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 ^ 2)) (56771052670504) (56771079377298) :=
  qsub iv257 iv597
private theorem iv599 : QIv ((preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0) ^ 2) (10661574797) (98421676953) :=
  qsq_neg iv455 (by norm_num) (by norm_num) (by norm_num)
private theorem iv600 : QIv (((wW 0 ^ 2 - effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 ^ 2) * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0) ^ 2)) (605268824) (5587504835) :=
  qmul_pp iv598 iv599 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv601 : QIv ((effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 ^ 2)) (141376284330643) (141376288833105) :=
  qsq_pos iv203 (by norm_num) (by norm_num) (by norm_num)
private theorem iv602 : QIv ((wW 1 ^ 2 - effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 ^ 2)) (8636219421536) (8636229612885) :=
  qsub iv258 iv601
private theorem iv603 : QIv ((preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1) ^ 2) (131510405) (1136031720) :=
  qsq_neg iv461 (by norm_num) (by norm_num) (by norm_num)
private theorem iv604 : QIv (((wW 1 ^ 2 - effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 ^ 2) * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1) ^ 2)) (1135752) (9811031) :=
  qmul_pp iv602 iv603 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv605 : QIv ((((wW 0 ^ 2 - effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 ^ 2) * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0) ^ 2) + ((wW 1 ^ 2 - effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 ^ 2) * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1) ^ 2))) (606404576) (5597315866) :=
  qadd iv600 iv604
private theorem iv606 : QIv ((effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 ^ 2)) (11021697777621) (11021701318794) :=
  qsq_pos iv222 (by norm_num) (by norm_num) (by norm_num)
private theorem iv607 : QIv ((wW 0 ^ 2 - effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 ^ 2)) (66977628018757) (66977651726281) :=
  qsub iv257 iv606
private theorem iv608 : QIv ((preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0) ^ 2) (638315131) (67345661153) :=
  qsq_pos iv467 (by norm_num) (by norm_num) (by norm_num)
private theorem iv609 : QIv (((wW 0 ^ 2 - effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 ^ 2) * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0) ^ 2)) (42752833) (4510654238) :=
  qmul_pp iv607 iv608 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv610 : QIv ((effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 ^ 2)) (150012508254641) (150012513943528) :=
  qsq_pos iv241 (by norm_num) (by norm_num) (by norm_num)
private theorem iv611 : QIv ((wW 1 ^ 2 - effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 ^ 2)) (-5688887) (5688887) :=
  qsub iv258 iv610
private theorem iv612 : QIv ((preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1) ^ 2) (9155240798) (14503541278) :=
  qsq_neg iv473 (by norm_num) (by norm_num) (by norm_num)
private theorem iv613 : QIv (((wW 1 ^ 2 - effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 ^ 2) * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1) ^ 2)) (-83) (83) :=
  qmul_gen iv611 iv612 (by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num) (by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num)
private theorem iv614 : QIv ((((wW 0 ^ 2 - effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 ^ 2) * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0) ^ 2) + ((wW 1 ^ 2 - effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 ^ 2) * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1) ^ 2))) (42752750) (4510654321) :=
  qadd iv609 iv613
private theorem iv615 : QIv (((((wW 0 ^ 2 - effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 ^ 2) * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0) ^ 2) + ((wW 1 ^ 2 - effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 ^ 2) * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1) ^ 2)) + (((wW 0 ^ 2 - effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 ^ 2) * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0) ^ 2) + ((wW 1 ^ 2 - effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 ^ 2) * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1) ^ 2)))) (659279081) (5693670828) :=
  qadd iv596 iv605
private theorem iv616 : QIv ((((((wW 0 ^ 2 - effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 ^ 2) * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0) ^ 2) + ((wW 1 ^ 2 - effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 ^ 2) * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1) ^ 2)) + (((wW 0 ^ 2 - effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 ^ 2) * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0) ^ 2) + ((wW 1 ^ 2 - effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 ^ 2) * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1) ^ 2))) + (((wW 0 ^ 2 - effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 ^ 2) * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0) ^ 2) + ((wW 1 ^ 2 - effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 ^ 2) * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1) ^ 2)))) (702031831) (10204325149) :=
  qadd iv615 iv614
private theorem iv617 : QIv (slackGain psi2_d1 psi2_d2 wW wYt wU wFirstA wFirstB wCurvA wCurvB) (702031831) (10204325149) :=
  by simp only [slackGain, Fin.sum_univ_three, Fin.sum_univ_two]; exact iv616
private theorem iv618 : QIv ((biasGain psi2_d1 psi2_d2 wW wYt wU wFirstA wFirstB + matGain psi2_d1 psi2_d2 wW wYt wU wFirstA wFirstB wCurvA)) (4712528195) (8482183961) :=
  qadd iv489 iv587
private theorem iv619 : QIv (((biasGain psi2_d1 psi2_d2 wW wYt wU wFirstA wFirstB + matGain psi2_d1 psi2_d2 wW wYt wU wFirstA wFirstB wCurvA) + slackGain psi2_d1 psi2_d2 wW wYt wU wFirstA wFirstB wCurvA wCurvB)) (5414560026) (18686509110) :=
  qadd iv618 iv617
private theorem iv620 : QIv (totalGain psi2_d1 psi2_d2 wW wYt wU wFirstA wFirstB wCurvA wCurvB) (5414560026) (18686509110) :=
  by unfold totalGain; exact iv619
private theorem iv621 : QIv (|res0 wYt wU wFirstA wFirstB 0 0|) (1423917897831) (1424027355411) :=
  qabs_pos iv141 (by norm_num)
private theorem iv622 : QIv (|(preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)|) (0) (3928334167598) :=
  qabs_mix iv443 (by norm_num) (by norm_num)
private theorem iv623 : QIv ((|res0 wYt wU wFirstA wFirstB 0 0| ^ 2)) (2027542179) (2027853909) :=
  qsq_pos iv621 (by norm_num) (by norm_num) (by norm_num)
private theorem iv624 : QIv ((|res0 wYt wU wFirstA wFirstB 0 0| ^ 2 * |res0 wYt wU wFirstA wFirstB 0 0|)) (2887053) (2887720) :=
  qmul_pp iv623 iv621 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv625 : QIv ((((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 0 0| ^ 3)) (2887053) (2887720) :=
  by simpa only [div_self (by norm_num : (6 : ℝ) ≠ 0), one_mul, show |res0 wYt wU wFirstA wFirstB 0 0| ^ 3 = |res0 wYt wU wFirstA wFirstB 0 0| ^ 2 * |res0 wYt wU wFirstA wFirstB 0 0| by ring] using iv624
private theorem iv626 : QIv ((res0 wYt wU wFirstA wFirstB 0 0 ^ 2)) (2027542179) (2027853909) :=
  qsq_pos iv141 (by norm_num) (by norm_num) (by norm_num)
private theorem iv627 : QIv ((res0 wYt wU wFirstA wFirstB 0 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)|)) (0) (7966088) :=
  qmul_pp iv626 iv622 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv628 : QIv ((((3 : ℝ) / (1 : ℝ)) * (res0 wYt wU wFirstA wFirstB 0 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)|))) (0) (23898264) :=
  by simpa only [Int.cast_ofNat, Int.cast_one] using qscale_pos iv627 (p := 3) (q := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv629 : QIv ((((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)|)) (0) (23898264) :=
  by rw [show (6 : ℝ) / 2 * res0 wYt wU wFirstA wFirstB 0 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)| = ((3 : ℝ) / (1 : ℝ)) * (res0 wYt wU wFirstA wFirstB 0 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)|) by ring]; exact iv628
private theorem iv630 : QIv (((preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0) ^ 2)) (0) (15431809333) :=
  qsq_mix iv443 (by norm_num) (by norm_num) (by norm_num)
private theorem iv631 : QIv ((((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0) ^ 2)) (0) (15431809333) :=
  by simpa only [div_self (by norm_num : (2 : ℝ) ≠ 0), one_mul] using iv630
private theorem iv632 : QIv ((((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0) ^ 2)) (0) (15455707597) :=
  qadd iv629 iv631
private theorem iv633 : QIv ((effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0))) (-321612689315) (1097119450921) :=
  qmul_gen iv146 iv443 (by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num) (by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num)
private theorem iv634 : QIv (|effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)|) (0) (1097119450921) :=
  qabs_mix iv633 (by norm_num) (by norm_num)
private theorem iv635 : QIv ((secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0))) (76398611868) (1495161424636) :=
  qadd iv153 iv633
private theorem iv636 : QIv (|secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)|) (76398611868) (1495161424636) :=
  qabs_pos iv635 (by norm_num)
private theorem iv637 : QIv ((|effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 0 0| ^ 3))) (0) (3169) :=
  qmul_pp iv634 iv625 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv638 : QIv ((2 * |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 0 0| ^ 3))) (0) (6338) :=
  by rw [show 2 * |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 0 0| ^ 3) = |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 0 0| ^ 3) + |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 0 0| ^ 3) by ring, show (0 : ℤ) = 0 + 0 by norm_num, show (6338 : ℤ) = 3169 + 3169 by norm_num]; exact qadd iv637 iv637
private theorem iv639 : QIv ((|secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0) ^ 2))) (0) (23108778) :=
  qmul_pp iv636 iv632 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv640 : QIv ((2 * |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0) ^ 2))) (0) (46217556) :=
  by rw [show 2 * |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0) ^ 2) = |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0) ^ 2) + |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0) ^ 2) by ring, show (0 : ℤ) = 0 + 0 by norm_num, show (46217556 : ℤ) = 23108778 + 23108778 by norm_num]; exact qadd iv639 iv639
private theorem iv641 : QIv (((((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 0 0| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0) ^ 2))) (0) (45) :=
  qmul_pp iv625 iv632 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv642 : QIv ((2 * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 0 0| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0) ^ 2))) (0) (90) :=
  by rw [show 2 * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 0 0| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0) ^ 2) = (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 0 0| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0) ^ 2) + (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 0 0| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0) ^ 2) by ring, show (0 : ℤ) = 0 + 0 by norm_num, show (90 : ℤ) = 45 + 45 by norm_num]; exact qadd iv641 iv641
private theorem iv643 : QIv (((((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0) ^ 2) ^ 2)) (0) (238879) :=
  qsq_pos iv632 (by norm_num) (by norm_num) (by norm_num)
private theorem iv644 : QIv ((2 * |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 0 0| ^ 3) + 2 * |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0) ^ 2))) (0) (46223894) :=
  qadd iv638 iv640
private theorem iv645 : QIv (((2 * |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 0 0| ^ 3) + 2 * |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0) ^ 2)) + 2 * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 0 0| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0) ^ 2))) (0) (46223984) :=
  qadd iv644 iv642
private theorem iv646 : QIv ((((2 * |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 0 0| ^ 3) + 2 * |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 0 * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0) ^ 2)) + 2 * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 0 0| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0) ^ 2)) + (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 0 - preAct wFirstA wFirstB (wYt 0) 0) ^ 2) ^ 2)) (0) (46462863) :=
  qadd iv645 iv643
private theorem iv647 : QIv (|res0 wYt wU wFirstA wFirstB 0 1|) (17915380238384) (17915391277882) :=
  qabs_pos iv160 (by norm_num)
private theorem iv648 : QIv (|(preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)|) (1533954252521) (2070733528950) :=
  qabs_pos iv449 (by norm_num)
private theorem iv649 : QIv ((|res0 wYt wU wFirstA wFirstB 0 1| ^ 2)) (320960849085) (320961244640) :=
  qsq_pos iv647 (by norm_num) (by norm_num) (by norm_num)
private theorem iv650 : QIv ((|res0 wYt wU wFirstA wFirstB 0 1| ^ 2 * |res0 wYt wU wFirstA wFirstB 0 1|)) (5750135652) (5750146283) :=
  qmul_pp iv649 iv647 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv651 : QIv ((((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 0 1| ^ 3)) (5750135652) (5750146283) :=
  by simpa only [div_self (by norm_num : (6 : ℝ) ≠ 0), one_mul, show |res0 wYt wU wFirstA wFirstB 0 1| ^ 3 = |res0 wYt wU wFirstA wFirstB 0 1| ^ 2 * |res0 wYt wU wFirstA wFirstB 0 1| by ring] using iv650
private theorem iv652 : QIv ((res0 wYt wU wFirstA wFirstB 0 1 ^ 2)) (320960849085) (320961244640) :=
  qsq_pos iv160 (by norm_num) (by norm_num) (by norm_num)
private theorem iv653 : QIv ((res0 wYt wU wFirstA wFirstB 0 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)|)) (492339259) (664625211) :=
  qmul_pp iv652 iv648 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv654 : QIv ((((3 : ℝ) / (1 : ℝ)) * (res0 wYt wU wFirstA wFirstB 0 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)|))) (1477017777) (1993875633) :=
  by simpa only [Int.cast_ofNat, Int.cast_one] using qscale_pos iv653 (p := 3) (q := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv655 : QIv ((((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)|)) (1477017777) (1993875633) :=
  by rw [show (6 : ℝ) / 2 * res0 wYt wU wFirstA wFirstB 0 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)| = ((3 : ℝ) / (1 : ℝ)) * (res0 wYt wU wFirstA wFirstB 0 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)|) by ring]; exact iv654
private theorem iv656 : QIv (((preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1) ^ 2)) (2353015648) (4287937348) :=
  qsq_pos iv449 (by norm_num) (by norm_num) (by norm_num)
private theorem iv657 : QIv ((((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1) ^ 2)) (2353015648) (4287937348) :=
  by simpa only [div_self (by norm_num : (2 : ℝ) ≠ 0), one_mul] using iv656
private theorem iv658 : QIv ((((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1) ^ 2)) (3830033425) (6281812981) :=
  qadd iv655 iv657
private theorem iv659 : QIv ((effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1))) (547820183687) (739519861940) :=
  qmul_pp iv165 iv449 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv660 : QIv (|effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)|) (547820183687) (739519861940) :=
  qabs_pos iv659 (by norm_num)
private theorem iv661 : QIv ((secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1))) (7013883506950) (7205587295229) :=
  qadd iv172 iv659
private theorem iv662 : QIv (|secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)|) (7013883506950) (7205587295229) :=
  qabs_pos iv661 (by norm_num)
private theorem iv663 : QIv ((|effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 0 1| ^ 3))) (3150040) (4252348) :=
  qmul_pp iv660 iv651 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv664 : QIv ((2 * |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 0 1| ^ 3))) (6300080) (8504696) :=
  by rw [show 2 * |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 0 1| ^ 3) = |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 0 1| ^ 3) + |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 0 1| ^ 3) by ring, show (6300080 : ℤ) = 3150040 + 3150040 by norm_num, show (8504696 : ℤ) = 4252348 + 4252348 by norm_num]; exact qadd iv663 iv663
private theorem iv665 : QIv ((|secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1) ^ 2))) (26863408) (45264152) :=
  qmul_pp iv662 iv658 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv666 : QIv ((2 * |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1) ^ 2))) (53726816) (90528304) :=
  by rw [show 2 * |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1) ^ 2) = |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1) ^ 2) + |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1) ^ 2) by ring, show (53726816 : ℤ) = 26863408 + 26863408 by norm_num, show (90528304 : ℤ) = 45264152 + 45264152 by norm_num]; exact qadd iv665 iv665
private theorem iv667 : QIv (((((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 0 1| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1) ^ 2))) (22023) (36122) :=
  qmul_pp iv651 iv658 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv668 : QIv ((2 * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 0 1| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1) ^ 2))) (44046) (72244) :=
  by rw [show 2 * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 0 1| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1) ^ 2) = (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 0 1| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1) ^ 2) + (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 0 1| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1) ^ 2) by ring, show (44046 : ℤ) = 22023 + 22023 by norm_num, show (72244 : ℤ) = 36122 + 36122 by norm_num]; exact qadd iv667 iv667
private theorem iv669 : QIv (((((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1) ^ 2) ^ 2)) (14669) (39462) :=
  qsq_pos iv658 (by norm_num) (by norm_num) (by norm_num)
private theorem iv670 : QIv ((2 * |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 0 1| ^ 3) + 2 * |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1) ^ 2))) (60026896) (99033000) :=
  qadd iv664 iv666
private theorem iv671 : QIv (((2 * |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 0 1| ^ 3) + 2 * |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1) ^ 2)) + 2 * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 0 1| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1) ^ 2))) (60070942) (99105244) :=
  qadd iv670 iv668
private theorem iv672 : QIv ((((2 * |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 0 1| ^ 3) + 2 * |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 1 * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1) ^ 2)) + 2 * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 0 1| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1) ^ 2)) + (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 0 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 0) 1 - preAct wFirstA wFirstB (wYt 0) 1) ^ 2) ^ 2)) (60085611) (99144706) :=
  qadd iv671 iv669
private theorem iv673 : QIv ((∑ k : Fin 2, let e := res0 wYt wU wFirstA wFirstB 0 k; let d := preAct wCurvA wCurvB (wYt 0) k - preAct wFirstA wFirstB (wYt 0) k; let s := effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 k; let r0 := secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 0 k; let etaB := ((6 : ℝ) / 6) * |e| ^ 3; let xiB := ((6 : ℝ) / 2) * e ^ 2 * |d| + ((2 : ℝ) / 2) * d ^ 2; 2 * |s * d| * etaB + 2 * |r0 + s * d| * xiB + 2 * etaB * xiB + xiB ^ 2)) (60085611) (145607569) :=
  by rw [Fin.sum_univ_two]; dsimp only; exact qadd iv646 iv672
private theorem iv674 : QIv (|res0 wYt wU wFirstA wFirstB 1 0|) (4011051532760) (4011194934832) :=
  qabs_neg iv179 (by norm_num)
private theorem iv675 : QIv (|(preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)|) (3265206700521) (9920769977802) :=
  qabs_neg iv455 (by norm_num)
private theorem iv676 : QIv ((|res0 wYt wU wFirstA wFirstB 1 0| ^ 2)) (16088534398) (16089684806) :=
  qsq_pos iv674 (by norm_num) (by norm_num) (by norm_num)
private theorem iv677 : QIv ((|res0 wYt wU wFirstA wFirstB 1 0| ^ 2 * |res0 wYt wU wFirstA wFirstB 1 0|)) (64531940) (64538863) :=
  qmul_pp iv676 iv674 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv678 : QIv ((((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 1 0| ^ 3)) (64531940) (64538863) :=
  by simpa only [div_self (by norm_num : (6 : ℝ) ≠ 0), one_mul, show |res0 wYt wU wFirstA wFirstB 1 0| ^ 3 = |res0 wYt wU wFirstA wFirstB 1 0| ^ 2 * |res0 wYt wU wFirstA wFirstB 1 0| by ring] using iv677
private theorem iv679 : QIv ((res0 wYt wU wFirstA wFirstB 1 0 ^ 2)) (16088534398) (16089684806) :=
  qsq_neg iv179 (by norm_num) (by norm_num) (by norm_num)
private theorem iv680 : QIv ((res0 wYt wU wFirstA wFirstB 1 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)|)) (52532390) (159622062) :=
  qmul_pp iv679 iv675 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv681 : QIv ((((3 : ℝ) / (1 : ℝ)) * (res0 wYt wU wFirstA wFirstB 1 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)|))) (157597170) (478866186) :=
  by simpa only [Int.cast_ofNat, Int.cast_one] using qscale_pos iv680 (p := 3) (q := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv682 : QIv ((((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)|)) (157597170) (478866186) :=
  by rw [show (6 : ℝ) / 2 * res0 wYt wU wFirstA wFirstB 1 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)| = ((3 : ℝ) / (1 : ℝ)) * (res0 wYt wU wFirstA wFirstB 1 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)|) by ring]; exact iv681
private theorem iv683 : QIv (((preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0) ^ 2)) (10661574797) (98421676953) :=
  qsq_neg iv455 (by norm_num) (by norm_num) (by norm_num)
private theorem iv684 : QIv ((((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0) ^ 2)) (10661574797) (98421676953) :=
  by simpa only [div_self (by norm_num : (2 : ℝ) ≠ 0), one_mul] using iv683
private theorem iv685 : QIv ((((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0) ^ 2)) (10819171967) (98900543139) :=
  qadd iv682 iv684
private theorem iv686 : QIv ((effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0))) (-1445448922786) (-475738152525) :=
  qmul_pn iv184 iv455 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv687 : QIv (|effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)|) (475738152525) (1445448922786) :=
  qabs_neg iv686 (by norm_num)
private theorem iv688 : QIv ((secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0))) (-2028617925442) (-1058886261604) :=
  qadd iv191 iv686
private theorem iv689 : QIv (|secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)|) (1058886261604) (2028617925442) :=
  qabs_neg iv688 (by norm_num)
private theorem iv690 : QIv ((|effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 1 0| ^ 3))) (30700) (93288) :=
  qmul_pp iv687 iv678 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv691 : QIv ((2 * |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 1 0| ^ 3))) (61400) (186576) :=
  by rw [show 2 * |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 1 0| ^ 3) = |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 1 0| ^ 3) + |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 1 0| ^ 3) by ring, show (61400 : ℤ) = 30700 + 30700 by norm_num, show (186576 : ℤ) = 93288 + 93288 by norm_num]; exact qadd iv690 iv690
private theorem iv692 : QIv ((|secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0) ^ 2))) (11456272) (200631415) :=
  qmul_pp iv689 iv685 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv693 : QIv ((2 * |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0) ^ 2))) (22912544) (401262830) :=
  by rw [show 2 * |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0) ^ 2) = |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0) ^ 2) + |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0) ^ 2) by ring, show (22912544 : ℤ) = 11456272 + 11456272 by norm_num, show (401262830 : ℤ) = 200631415 + 200631415 by norm_num]; exact qadd iv692 iv692
private theorem iv694 : QIv (((((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 1 0| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0) ^ 2))) (698) (6383) :=
  qmul_pp iv678 iv685 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv695 : QIv ((2 * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 1 0| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0) ^ 2))) (1396) (12766) :=
  by rw [show 2 * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 1 0| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0) ^ 2) = (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 1 0| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0) ^ 2) + (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 1 0| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0) ^ 2) by ring, show (1396 : ℤ) = 698 + 698 by norm_num, show (12766 : ℤ) = 6383 + 6383 by norm_num]; exact qadd iv694 iv694
private theorem iv696 : QIv (((((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0) ^ 2) ^ 2)) (117054) (9781318) :=
  qsq_pos iv685 (by norm_num) (by norm_num) (by norm_num)
private theorem iv697 : QIv ((2 * |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 1 0| ^ 3) + 2 * |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0) ^ 2))) (22973944) (401449406) :=
  qadd iv691 iv693
private theorem iv698 : QIv (((2 * |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 1 0| ^ 3) + 2 * |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0) ^ 2)) + 2 * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 1 0| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0) ^ 2))) (22975340) (401462172) :=
  qadd iv697 iv695
private theorem iv699 : QIv ((((2 * |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 1 0| ^ 3) + 2 * |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 0 * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0) ^ 2)) + 2 * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 1 0| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0) ^ 2)) + (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 0 - preAct wFirstA wFirstB (wYt 1) 0) ^ 2) ^ 2)) (23092394) (411243490) :=
  qadd iv698 iv696
private theorem iv700 : QIv (|res0 wYt wU wFirstA wFirstB 1 1|) (50465021860391) (50465036321847) :=
  qabs_neg iv198 (by norm_num)
private theorem iv701 : QIv (|(preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)|) (362643634291) (1065847887379) :=
  qabs_neg iv461 (by norm_num)
private theorem iv702 : QIv ((|res0 wYt wU wFirstA wFirstB 1 1| ^ 2)) (2546718431369) (2546719890966) :=
  qsq_pos iv700 (by norm_num) (by norm_num) (by norm_num)
private theorem iv703 : QIv ((|res0 wYt wU wFirstA wFirstB 1 1| ^ 2 * |res0 wYt wU wFirstA wFirstB 1 1|)) (128520201311) (128520311800) :=
  qmul_pp iv702 iv700 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv704 : QIv ((((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 1 1| ^ 3)) (128520201311) (128520311800) :=
  by simpa only [div_self (by norm_num : (6 : ℝ) ≠ 0), one_mul, show |res0 wYt wU wFirstA wFirstB 1 1| ^ 3 = |res0 wYt wU wFirstA wFirstB 1 1| ^ 2 * |res0 wYt wU wFirstA wFirstB 1 1| by ring] using iv703
private theorem iv705 : QIv ((res0 wYt wU wFirstA wFirstB 1 1 ^ 2)) (2546718431369) (2546719890966) :=
  qsq_neg iv198 (by norm_num) (by norm_num) (by norm_num)
private theorem iv706 : QIv ((res0 wYt wU wFirstA wFirstB 1 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)|)) (923551227) (2714416016) :=
  qmul_pp iv705 iv701 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv707 : QIv ((((3 : ℝ) / (1 : ℝ)) * (res0 wYt wU wFirstA wFirstB 1 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)|))) (2770653681) (8143248048) :=
  by simpa only [Int.cast_ofNat, Int.cast_one] using qscale_pos iv706 (p := 3) (q := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv708 : QIv ((((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)|)) (2770653681) (8143248048) :=
  by rw [show (6 : ℝ) / 2 * res0 wYt wU wFirstA wFirstB 1 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)| = ((3 : ℝ) / (1 : ℝ)) * (res0 wYt wU wFirstA wFirstB 1 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)|) by ring]; exact iv707
private theorem iv709 : QIv (((preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1) ^ 2)) (131510405) (1136031720) :=
  qsq_neg iv461 (by norm_num) (by norm_num) (by norm_num)
private theorem iv710 : QIv ((((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1) ^ 2)) (131510405) (1136031720) :=
  by simpa only [div_self (by norm_num : (2 : ℝ) ≠ 0), one_mul] using iv709
private theorem iv711 : QIv ((((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1) ^ 2)) (2902164086) (9279279768) :=
  qadd iv708 iv710
private theorem iv712 : QIv ((effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1))) (-400759215033) (-136354143608) :=
  qmul_pn iv203 iv461 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv713 : QIv (|effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)|) (136354143608) (400759215033) :=
  qabs_neg iv712 (by norm_num)
private theorem iv714 : QIv ((secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1))) (-18848437980285) (-18584027471346) :=
  qadd iv210 iv712
private theorem iv715 : QIv (|secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)|) (18584027471346) (18848437980285) :=
  qabs_neg iv714 (by norm_num)
private theorem iv716 : QIv ((|effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 1 1| ^ 3))) (17524261) (51505700) :=
  qmul_pp iv713 iv704 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv717 : QIv ((2 * |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 1 1| ^ 3))) (35048522) (103011400) :=
  by rw [show 2 * |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 1 1| ^ 3) = |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 1 1| ^ 3) + |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 1 1| ^ 3) by ring, show (35048522 : ℤ) = 17524261 + 17524261 by norm_num, show (103011400 : ℤ) = 51505700 + 51505700 by norm_num]; exact qadd iv716 iv716
private theorem iv718 : QIv ((|secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1) ^ 2))) (53933897) (174899930) :=
  qmul_pp iv715 iv711 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv719 : QIv ((2 * |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1) ^ 2))) (107867794) (349799860) :=
  by rw [show 2 * |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1) ^ 2) = |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1) ^ 2) + |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1) ^ 2) by ring, show (107867794 : ℤ) = 53933897 + 53933897 by norm_num, show (349799860 : ℤ) = 174899930 + 174899930 by norm_num]; exact qadd iv718 iv718
private theorem iv720 : QIv (((((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 1 1| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1) ^ 2))) (372986) (1192576) :=
  qmul_pp iv704 iv711 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv721 : QIv ((2 * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 1 1| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1) ^ 2))) (745972) (2385152) :=
  by rw [show 2 * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 1 1| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1) ^ 2) = (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 1 1| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1) ^ 2) + (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 1 1| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1) ^ 2) by ring, show (745972 : ℤ) = 372986 + 372986 by norm_num, show (2385152 : ℤ) = 1192576 + 1192576 by norm_num]; exact qadd iv720 iv720
private theorem iv722 : QIv (((((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1) ^ 2) ^ 2)) (8422) (86106) :=
  qsq_pos iv711 (by norm_num) (by norm_num) (by norm_num)
private theorem iv723 : QIv ((2 * |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 1 1| ^ 3) + 2 * |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1) ^ 2))) (142916316) (452811260) :=
  qadd iv717 iv719
private theorem iv724 : QIv (((2 * |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 1 1| ^ 3) + 2 * |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1) ^ 2)) + 2 * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 1 1| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1) ^ 2))) (143662288) (455196412) :=
  qadd iv723 iv721
private theorem iv725 : QIv ((((2 * |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 1 1| ^ 3) + 2 * |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 1 * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1) ^ 2)) + 2 * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 1 1| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1) ^ 2)) + (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 1 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 1) 1 - preAct wFirstA wFirstB (wYt 1) 1) ^ 2) ^ 2)) (143670710) (455282518) :=
  qadd iv724 iv722
private theorem iv726 : QIv ((∑ k : Fin 2, let e := res0 wYt wU wFirstA wFirstB 1 k; let d := preAct wCurvA wCurvB (wYt 1) k - preAct wFirstA wFirstB (wYt 1) k; let s := effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 k; let r0 := secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 1 k; let etaB := ((6 : ℝ) / 6) * |e| ^ 3; let xiB := ((6 : ℝ) / 2) * e ^ 2 * |d| + ((2 : ℝ) / 2) * d ^ 2; 2 * |s * d| * etaB + 2 * |r0 + s * d| * xiB + 2 * etaB * xiB + xiB ^ 2)) (166763104) (866526008) :=
  by rw [Fin.sum_univ_two]; dsimp only; exact qadd iv699 iv725
private theorem iv727 : QIv (|res0 wYt wU wFirstA wFirstB 2 0|) (2587070808830) (2587230405521) :=
  qabs_pos iv217 (by norm_num)
private theorem iv728 : QIv (|(preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)|) (798946263447) (8206440224160) :=
  qabs_pos iv467 (by norm_num)
private theorem iv729 : QIv ((|res0 wYt wU wFirstA wFirstB 2 0| ^ 2)) (6692935369) (6693761172) :=
  qsq_pos iv727 (by norm_num) (by norm_num) (by norm_num)
private theorem iv730 : QIv ((|res0 wYt wU wFirstA wFirstB 2 0| ^ 2 * |res0 wYt wU wFirstA wFirstB 2 0|)) (17315097) (17318303) :=
  qmul_pp iv729 iv727 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv731 : QIv ((((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 2 0| ^ 3)) (17315097) (17318303) :=
  by simpa only [div_self (by norm_num : (6 : ℝ) ≠ 0), one_mul, show |res0 wYt wU wFirstA wFirstB 2 0| ^ 3 = |res0 wYt wU wFirstA wFirstB 2 0| ^ 2 * |res0 wYt wU wFirstA wFirstB 2 0| by ring] using iv730
private theorem iv732 : QIv ((res0 wYt wU wFirstA wFirstB 2 0 ^ 2)) (6692935369) (6693761172) :=
  qsq_pos iv217 (by norm_num) (by norm_num) (by norm_num)
private theorem iv733 : QIv ((res0 wYt wU wFirstA wFirstB 2 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)|)) (5347295) (54931951) :=
  qmul_pp iv732 iv728 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv734 : QIv ((((3 : ℝ) / (1 : ℝ)) * (res0 wYt wU wFirstA wFirstB 2 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)|))) (16041885) (164795853) :=
  by simpa only [Int.cast_ofNat, Int.cast_one] using qscale_pos iv733 (p := 3) (q := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv735 : QIv ((((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)|)) (16041885) (164795853) :=
  by rw [show (6 : ℝ) / 2 * res0 wYt wU wFirstA wFirstB 2 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)| = ((3 : ℝ) / (1 : ℝ)) * (res0 wYt wU wFirstA wFirstB 2 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)|) by ring]; exact iv734
private theorem iv736 : QIv (((preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0) ^ 2)) (638315131) (67345661153) :=
  qsq_pos iv467 (by norm_num) (by norm_num) (by norm_num)
private theorem iv737 : QIv ((((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0) ^ 2)) (638315131) (67345661153) :=
  by simpa only [div_self (by norm_num : (2 : ℝ) ≠ 0), one_mul] using iv736
private theorem iv738 : QIv ((((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0) ^ 2)) (654357016) (67510457006) :=
  qadd iv735 iv737
private theorem iv739 : QIv ((effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0))) (83876793396) (861547307083) :=
  qmul_pp iv222 iv467 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv740 : QIv (|effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)|) (83876793396) (861547307083) :=
  qabs_pos iv739 (by norm_num)
private theorem iv741 : QIv ((secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0))) (355832179107) (1133519535206) :=
  qadd iv229 iv739
private theorem iv742 : QIv (|secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)|) (355832179107) (1133519535206) :=
  qabs_pos iv741 (by norm_num)
private theorem iv743 : QIv ((|effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 2 0| ^ 3))) (1452) (14921) :=
  qmul_pp iv740 iv731 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv744 : QIv ((2 * |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 2 0| ^ 3))) (2904) (29842) :=
  by rw [show 2 * |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 2 0| ^ 3) = |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 2 0| ^ 3) + |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 2 0| ^ 3) by ring, show (2904 : ℤ) = 1452 + 1452 by norm_num, show (29842 : ℤ) = 14921 + 14921 by norm_num]; exact qadd iv743 iv743
private theorem iv745 : QIv ((|secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0) ^ 2))) (232841) (76524422) :=
  qmul_pp iv742 iv738 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv746 : QIv ((2 * |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0) ^ 2))) (465682) (153048844) :=
  by rw [show 2 * |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0) ^ 2) = |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0) ^ 2) + |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0) ^ 2) by ring, show (465682 : ℤ) = 232841 + 232841 by norm_num, show (153048844 : ℤ) = 76524422 + 76524422 by norm_num]; exact qadd iv745 iv745
private theorem iv747 : QIv (((((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 2 0| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0) ^ 2))) (11) (1170) :=
  qmul_pp iv731 iv738 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv748 : QIv ((2 * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 2 0| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0) ^ 2))) (22) (2340) :=
  by rw [show 2 * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 2 0| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0) ^ 2) = (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 2 0| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0) ^ 2) + (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 2 0| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0) ^ 2) by ring, show (22 : ℤ) = 11 + 11 by norm_num, show (2340 : ℤ) = 1170 + 1170 by norm_num]; exact qadd iv747 iv747
private theorem iv749 : QIv (((((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0) ^ 2) ^ 2)) (428) (4557662) :=
  qsq_pos iv738 (by norm_num) (by norm_num) (by norm_num)
private theorem iv750 : QIv ((2 * |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 2 0| ^ 3) + 2 * |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0) ^ 2))) (468586) (153078686) :=
  qadd iv744 iv746
private theorem iv751 : QIv (((2 * |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 2 0| ^ 3) + 2 * |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0) ^ 2)) + 2 * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 2 0| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0) ^ 2))) (468608) (153081026) :=
  qadd iv750 iv748
private theorem iv752 : QIv ((((2 * |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 2 0| ^ 3) + 2 * |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 0 * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0) ^ 2)) + 2 * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 2 0| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0) ^ 2)) + (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 0 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 0 - preAct wFirstA wFirstB (wYt 2) 0) ^ 2) ^ 2)) (469036) (157638688) :=
  qadd iv751 iv749
private theorem iv753 : QIv (|res0 wYt wU wFirstA wFirstB 2 1|) (32549635286375) (32549651379599) :=
  qabs_pos iv236 (by norm_num)
private theorem iv754 : QIv (|(preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)|) (3025762845751) (3808351517018) :=
  qabs_neg iv473 (by norm_num)
private theorem iv755 : QIv ((|res0 wYt wU wFirstA wFirstB 2 1| ^ 2)) (1059478757276) (1059479804934) :=
  qsq_pos iv753 (by norm_num) (by norm_num) (by norm_num)
private theorem iv756 : QIv ((|res0 wYt wU wFirstA wFirstB 2 1| ^ 2 * |res0 wYt wU wFirstA wFirstB 2 1|)) (34485647142) (34485698295) :=
  qmul_pp iv755 iv753 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv757 : QIv ((((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 2 1| ^ 3)) (34485647142) (34485698295) :=
  by simpa only [div_self (by norm_num : (6 : ℝ) ≠ 0), one_mul, show |res0 wYt wU wFirstA wFirstB 2 1| ^ 3 = |res0 wYt wU wFirstA wFirstB 2 1| ^ 2 * |res0 wYt wU wFirstA wFirstB 2 1| by ring] using iv756
private theorem iv758 : QIv ((res0 wYt wU wFirstA wFirstB 2 1 ^ 2)) (1059478757276) (1059479804934) :=
  qsq_pos iv236 (by norm_num) (by norm_num) (by norm_num)
private theorem iv759 : QIv ((res0 wYt wU wFirstA wFirstB 2 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)|)) (3205731459) (4034871523) :=
  qmul_pp iv758 iv754 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv760 : QIv ((((3 : ℝ) / (1 : ℝ)) * (res0 wYt wU wFirstA wFirstB 2 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)|))) (9617194377) (12104614569) :=
  by simpa only [Int.cast_ofNat, Int.cast_one] using qscale_pos iv759 (p := 3) (q := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv761 : QIv ((((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)|)) (9617194377) (12104614569) :=
  by rw [show (6 : ℝ) / 2 * res0 wYt wU wFirstA wFirstB 2 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)| = ((3 : ℝ) / (1 : ℝ)) * (res0 wYt wU wFirstA wFirstB 2 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)|) by ring]; exact iv760
private theorem iv762 : QIv (((preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1) ^ 2)) (9155240798) (14503541278) :=
  qsq_neg iv473 (by norm_num) (by norm_num) (by norm_num)
private theorem iv763 : QIv ((((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1) ^ 2)) (9155240798) (14503541278) :=
  by simpa only [div_self (by norm_num : (2 : ℝ) ≠ 0), one_mul] using iv762
private theorem iv764 : QIv ((((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1) ^ 2)) (18772435175) (26608155847) :=
  qadd iv761 iv763
private theorem iv765 : QIv ((effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1))) (-1475029724471) (-1171921770380) :=
  qmul_pn iv241 iv473 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv766 : QIv (|effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)|) (1171921770380) (1475029724471) :=
  qabs_neg iv765 (by norm_num)
private theorem iv767 : QIv ((secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1))) (11373657693141) (11676772358463) :=
  qadd iv248 iv765
private theorem iv768 : QIv (|secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)|) (11373657693141) (11676772358463) :=
  qabs_pos iv767 (by norm_num)
private theorem iv769 : QIv ((|effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 2 1| ^ 3))) (40414480) (50867431) :=
  qmul_pp iv766 iv757 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv770 : QIv ((2 * |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 2 1| ^ 3))) (80828960) (101734862) :=
  by rw [show 2 * |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 2 1| ^ 3) = |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 2 1| ^ 3) + |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 2 1| ^ 3) by ring, show (80828960 : ℤ) = 40414480 + 40414480 by norm_num, show (101734862 : ℤ) = 50867431 + 50867431 by norm_num]; exact qadd iv769 iv769
private theorem iv771 : QIv ((|secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1) ^ 2))) (213511251) (310697379) :=
  qmul_pp iv768 iv764 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv772 : QIv ((2 * |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1) ^ 2))) (427022502) (621394758) :=
  by rw [show 2 * |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1) ^ 2) = |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1) ^ 2) + |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1) ^ 2) by ring, show (427022502 : ℤ) = 213511251 + 213511251 by norm_num, show (621394758 : ℤ) = 310697379 + 310697379 by norm_num]; exact qadd iv771 iv771
private theorem iv773 : QIv (((((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 2 1| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1) ^ 2))) (647379) (917601) :=
  qmul_pp iv757 iv764 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem iv774 : QIv ((2 * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 2 1| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1) ^ 2))) (1294758) (1835202) :=
  by rw [show 2 * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 2 1| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1) ^ 2) = (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 2 1| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1) ^ 2) + (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 2 1| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1) ^ 2) by ring, show (1294758 : ℤ) = 647379 + 647379 by norm_num, show (1835202 : ℤ) = 917601 + 917601 by norm_num]; exact qadd iv773 iv773
private theorem iv775 : QIv (((((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1) ^ 2) ^ 2)) (352404) (707994) :=
  qsq_pos iv764 (by norm_num) (by norm_num) (by norm_num)
private theorem iv776 : QIv ((2 * |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 2 1| ^ 3) + 2 * |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1) ^ 2))) (507851462) (723129620) :=
  qadd iv770 iv772
private theorem iv777 : QIv (((2 * |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 2 1| ^ 3) + 2 * |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1) ^ 2)) + 2 * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 2 1| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1) ^ 2))) (509146220) (724964822) :=
  qadd iv776 iv774
private theorem iv778 : QIv ((((2 * |effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)| * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 2 1| ^ 3) + 2 * |secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 + effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 1 * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)| * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1) ^ 2)) + 2 * (((6 : ℝ) / 6) * |res0 wYt wU wFirstA wFirstB 2 1| ^ 3) * (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1) ^ 2)) + (((6 : ℝ) / 2) * res0 wYt wU wFirstA wFirstB 2 1 ^ 2 * |(preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1)| + ((2 : ℝ) / 2) * (preAct wCurvA wCurvB (wYt 2) 1 - preAct wFirstA wFirstB (wYt 2) 1) ^ 2) ^ 2)) (509498624) (725672816) :=
  qadd iv777 iv775
private theorem iv779 : QIv ((∑ k : Fin 2, let e := res0 wYt wU wFirstA wFirstB 2 k; let d := preAct wCurvA wCurvB (wYt 2) k - preAct wFirstA wFirstB (wYt 2) k; let s := effSlope psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 k; let r0 := secondOrderRes psi2_d1 psi2_d2 wYt wU wFirstA wFirstB 2 k; let etaB := ((6 : ℝ) / 6) * |e| ^ 3; let xiB := ((6 : ℝ) / 2) * e ^ 2 * |d| + ((2 : ℝ) / 2) * d ^ 2; 2 * |s * d| * etaB + 2 * |r0 + s * d| * xiB + 2 * etaB * xiB + xiB ^ 2)) (509967660) (883311504) :=
  by rw [Fin.sum_univ_two]; dsimp only; exact qadd iv752 iv778
private theorem iv780 : QIv (taylorRemBound psi2_d1 psi2_d2 2 6 wYt wU wFirstA wFirstB wCurvA wCurvB) (736816375) (1895445081) :=
  by unfold taylorRemBound; rw [Fin.sum_univ_three]; exact qadd (qadd iv673 iv726) iv779

theorem witness_second_singular_value_pos : 0 < lam2Of2 wM0 := by
  have h := (iv72).1
  have hc : (0 : ℝ) < ((1317323174886 : ℤ) : ℝ) / QDr := div_pos (by norm_num) QDr_pos
  linarith

theorem witness_A_changed : wCurvA ≠ wFirstA := by
  intro heq
  have h00 := congrFun (congrFun heq 0) 0
  have hf := (iv96).1
  have hc := (iv412).2
  have hlt : ((386959257833515 : ℤ) : ℝ) / QDr < ((561190577768352 : ℤ) : ℝ) / QDr := by
    rw [div_lt_div_iff_of_pos_right QDr_pos]; exact_mod_cast (by norm_num : (386959257833515 : ℤ) < 561190577768352)
  linarith

theorem witness_b_changed : wCurvB ≠ wFirstB := by
  intro heq
  have h0 := congrFun heq 0
  have hf := (iv117).2
  have hc := (iv432).1
  have hlt : ((964834120940915 : ℤ) : ℝ) / QDr < ((1022636955085174 : ℤ) : ℝ) / QDr := by
    rw [div_lt_div_iff_of_pos_right QDr_pos]; exact_mod_cast (by norm_num : (964834120940915 : ℤ) < 1022636955085174)
  linarith

theorem witness_margin :
    taylorRemBound psi2_d1 psi2_d2 2 6 wYt wU wFirstA wFirstB wCurvA wCurvB <
      totalGain psi2_d1 psi2_d2 wW wYt wU wFirstA wFirstB wCurvA wCurvB := by
  have hR := (iv780).2
  have hG := (iv620).1
  have hlt : ((1895445081 : ℤ) : ℝ) / QDr < ((5414560026 : ℤ) : ℝ) / QDr := by
    rw [div_lt_div_iff_of_pos_right QDr_pos]; exact_mod_cast (by norm_num : (1895445081 : ℤ) < 5414560026)
  linarith

/-- **Main Concrete Witness Theorem (`n = 2, r = 1, N = 3`):**
For `ψ₁ = ψ₂ = t² / (1 + t²)`, full-rank `A₁, A₂`, rank-1 `Ã₁`, full-rank positive-definite
covariance `Σ_{ỹỹ}`, nonzero drift `δ_i ≠ 0`, high curvature `|ψ₂''(u_{i,k})| ≥ 1/10`,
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
