/-
Section 2.1, the common normalized problem (eqs. 6-8) and Lemma 1.

Paper objects:
* `psi m z = z^(2m+2) - (m+1) z^2`                         (eq. 6)
* `Sp p v = sgn(v) |v|^(p-1)`
* `balance m p b = ∫_0^b S_p(psi_m(b) - psi_m(z)) dz`      (left side of eq. 7)
* `bMax m = (m+1)^(1/(2m))`                                (right end of the interval in eq. 7)
* `psiStar m b`                                            (flat replacement, eq. 8)
* `modelLoss m p b = ∫_{-b}^b |psi_m(b) - psi_m(z)|^p dz`  (E_{m,p}, eq. 8)

Main results:
* `balance_existsUnique`  : eq. (7) has exactly one root in (1, (m+1)^(1/(2m))).
* `psiStar_convexOn`, `psiStar_continuous`, `psiStar_loss`, `modelLoss_le`, `lemma1_minimizer`:
  psi*_m is continuous convex and minimizes ∫_{-R}^R |v - psi_m|^p over continuous convex v, with
  minimum E_{m,p}, for every R > b.
-/
import Mathlib

open MeasureTheory Set Filter Topology
open scoped Real

namespace PredictConvexFitLoss

noncomputable section

/-! ## Definitions -/

/-- psi_m(z) = z^(2m+2) - (m+1) z^2, eq. (6). -/
def psi (m : ℕ) (z : ℝ) : ℝ := z ^ (2 * m + 2) - (m + 1) * z ^ 2

/-- S_p(v) = sgn(v) |v|^(p-1), with S_p(0) = 0. -/
def Sp (p v : ℝ) : ℝ := Real.sign v * |v| ^ (p - 1)

/-- Left side of the balance equation (7). -/
def balance (m : ℕ) (p b : ℝ) : ℝ := ∫ z in (0 : ℝ)..b, Sp p (psi m b - psi m z)

/-- Right end of the interval in (7): (m+1)^(1/(2m)). -/
def bMax (m : ℕ) : ℝ := ((m : ℝ) + 1) ^ (1 / (2 * (m : ℝ)))

/-- Flat replacement psi*_m, eq. (8), for a given b. -/
def psiStar (m : ℕ) (b z : ℝ) : ℝ := if |z| ≤ b then psi m b else psi m z

/-- E_{m,p} of eq. (8), for a given b. -/
def modelLoss (m : ℕ) (p b : ℝ) : ℝ := ∫ z in (-b)..b, |psi m b - psi m z| ^ p

/-- Auxiliary: P(X) = X^(m+1) - (m+1) X, so that psi m z = P (z^2). -/
def PP (m : ℕ) (X : ℝ) : ℝ := X ^ (m + 1) - (m + 1) * X

lemma psi_eq_PP (m : ℕ) (z : ℝ) : psi m z = PP m (z ^ 2) := by
  unfold psi PP; ring

lemma psi_neg (m : ℕ) (z : ℝ) : psi m (-z) = psi m z := by
  rw [psi_eq_PP, psi_eq_PP, neg_sq]

lemma psi_abs (m : ℕ) (z : ℝ) : psi m |z| = psi m z := by
  rw [psi_eq_PP, psi_eq_PP, sq_abs]

lemma continuous_psi (m : ℕ) : Continuous (psi m) := by
  unfold psi; fun_prop

/-! ## Elementary power inequalities -/

lemma pow_sub_pow_le_of_le_one {X Y : ℝ} (hX : 0 ≤ X) (hXY : X ≤ Y) (hY : Y ≤ 1) (n : ℕ) :
    Y ^ n - X ^ n ≤ n * (Y - X) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hXk : X ^ k ≤ 1 := pow_le_one₀ hX (hXY.trans hY)
    have h1 : Y ^ (k + 1) - X ^ (k + 1) = Y * (Y ^ k - X ^ k) + X ^ k * (Y - X) := by ring
    have hY0 : 0 ≤ Y := hX.trans hXY
    have h2 : Y * (Y ^ k - X ^ k) ≤ 1 * (k * (Y - X)) :=
      mul_le_mul hY ih (sub_nonneg.mpr (pow_le_pow_left₀ hX hXY k)) zero_le_one
    have h3 : X ^ k * (Y - X) ≤ 1 * (Y - X) :=
      mul_le_mul_of_nonneg_right hXk (sub_nonneg.mpr hXY)
    push_cast
    rw [h1]; linarith

lemma pow_sub_pow_lt_of_le_one {X Y : ℝ} (hX : 0 ≤ X) (hXY : X < Y) (hY : Y ≤ 1) {k : ℕ}
    (hk : 1 ≤ k) : Y ^ (k + 1) - X ^ (k + 1) < (k + 1) * (Y - X) := by
  have hXk : X ^ k < 1 := pow_lt_one₀ hX (lt_of_lt_of_le hXY hY) (by omega)
  have h1 : Y ^ (k + 1) - X ^ (k + 1) = Y * (Y ^ k - X ^ k) + X ^ k * (Y - X) := by ring
  have hY0 : 0 ≤ Y := hX.trans hXY.le
  have h2 : Y * (Y ^ k - X ^ k) ≤ 1 * (k * (Y - X)) :=
    mul_le_mul hY (pow_sub_pow_le_of_le_one hX hXY.le hY k)
      (sub_nonneg.mpr (pow_le_pow_left₀ hX hXY.le k)) zero_le_one
  have h3 : X ^ k * (Y - X) < 1 * (Y - X) :=
    mul_lt_mul_of_pos_right hXk (sub_pos.mpr hXY)
  rw [h1]; linarith

lemma le_pow_sub_pow_of_one_le {X Y : ℝ} (hX : 1 ≤ X) (hXY : X ≤ Y) (n : ℕ) :
    n * (Y - X) ≤ Y ^ n - X ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hXk : 1 ≤ X ^ k := one_le_pow₀ hX
    have h1 : Y ^ (k + 1) - X ^ (k + 1) = Y * (Y ^ k - X ^ k) + X ^ k * (Y - X) := by ring
    have hY1 : 1 ≤ Y := hX.trans hXY
    have hk0 : 0 ≤ (k : ℝ) * (Y - X) := mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hXY)
    have h2 : 1 * (k * (Y - X)) ≤ Y * (Y ^ k - X ^ k) :=
      mul_le_mul hY1 ih hk0 (by linarith)
    have h3 : 1 * (Y - X) ≤ X ^ k * (Y - X) :=
      mul_le_mul_of_nonneg_right hXk (sub_nonneg.mpr hXY)
    push_cast
    rw [h1]; linarith

lemma lt_pow_sub_pow_of_one_le {X Y : ℝ} (hX : 1 ≤ X) (hXY : X < Y) {k : ℕ} (hk : 1 ≤ k) :
    (k + 1) * (Y - X) < Y ^ (k + 1) - X ^ (k + 1) := by
  have hXk : 1 ≤ X ^ k := one_le_pow₀ hX
  have h1 : Y ^ (k + 1) - X ^ (k + 1) = Y * (Y ^ k - X ^ k) + X ^ k * (Y - X) := by ring
  have hY1 : 1 < Y := lt_of_le_of_lt hX hXY
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k : ℝ) * (Y - X) := mul_pos (by linarith) (sub_pos.mpr hXY)
  have ih := le_pow_sub_pow_of_one_le hX hXY.le k
  have h2 : 1 * (k * (Y - X)) < Y * (Y ^ k - X ^ k) :=
    mul_lt_mul hY1 ih hk0 (by linarith)
  have h3 : 1 * (Y - X) ≤ X ^ k * (Y - X) :=
    mul_le_mul_of_nonneg_right hXk (sub_nonneg.mpr hXY.le)
  rw [h1]; linarith

/-! ## Monotonicity of P and psi -/

lemma PP_mono {m : ℕ} {X Y : ℝ} (hX : 1 ≤ X) (hXY : X ≤ Y) : PP m X ≤ PP m Y := by
  have := le_pow_sub_pow_of_one_le hX hXY (m + 1)
  push_cast at this
  unfold PP; linarith

lemma PP_strictMono {m : ℕ} (hm : 1 ≤ m) {X Y : ℝ} (hX : 1 ≤ X) (hXY : X < Y) :
    PP m X < PP m Y := by
  have := lt_pow_sub_pow_of_one_le hX hXY hm
  unfold PP; linarith

lemma PP_anti {m : ℕ} {X Y : ℝ} (hX : 0 ≤ X) (hXY : X ≤ Y) (hY : Y ≤ 1) : PP m Y ≤ PP m X := by
  have := pow_sub_pow_le_of_le_one hX hXY hY (m + 1)
  push_cast at this
  unfold PP; linarith

lemma PP_strictAnti {m : ℕ} (hm : 1 ≤ m) {X Y : ℝ} (hX : 0 ≤ X) (hXY : X < Y) (hY : Y ≤ 1) :
    PP m Y < PP m X := by
  have := pow_sub_pow_lt_of_le_one hX hXY hY hm
  unfold PP; linarith

lemma psi_mono {m : ℕ} {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) : psi m x ≤ psi m y := by
  rw [psi_eq_PP, psi_eq_PP]
  exact PP_mono (by nlinarith) (by nlinarith)

lemma psi_strictMono {m : ℕ} (hm : 1 ≤ m) {x y : ℝ} (hx : 1 ≤ x) (hxy : x < y) :
    psi m x < psi m y := by
  rw [psi_eq_PP, psi_eq_PP]
  exact PP_strictMono hm (by nlinarith) (by nlinarith)

lemma psi_anti {m : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    psi m y ≤ psi m x := by
  rw [psi_eq_PP, psi_eq_PP]
  exact PP_anti (by positivity) (by nlinarith) (by nlinarith)

lemma psi_strictAnti {m : ℕ} (hm : 1 ≤ m) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    psi m y < psi m x := by
  rw [psi_eq_PP, psi_eq_PP]
  exact PP_strictAnti hm (by positivity) (by nlinarith) (by nlinarith)

lemma psi_zero (m : ℕ) : psi m 0 = 0 := by
  unfold psi; simp

lemma psi_one (m : ℕ) : psi m 1 = -m := by
  unfold psi; simp

/-! ## The right endpoint (m+1)^(1/(2m)) -/

lemma bMax_pow {m : ℕ} (hm : 1 ≤ m) : bMax m ^ (2 * m) = (m : ℝ) + 1 := by
  unfold bMax
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  have : 1 / (2 * (m : ℝ)) * ((2 * m : ℕ) : ℝ) = 1 := by
    push_cast; field_simp
  rw [this, Real.rpow_one]

lemma one_lt_bMax {m : ℕ} (hm : 1 ≤ m) : 1 < bMax m := by
  unfold bMax
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  exact Real.one_lt_rpow (by linarith) (by positivity)

lemma psi_factor (m : ℕ) (z : ℝ) : psi m z = z ^ 2 * (z ^ (2 * m) - (m + 1)) := by
  unfold psi; ring

lemma psi_bMax {m : ℕ} (hm : 1 ≤ m) : psi m (bMax m) = 0 := by
  rw [psi_factor, bMax_pow hm]; ring

/-- psi_m <= 0 on [0, bMax]. -/
lemma psi_nonpos {m : ℕ} (hm : 1 ≤ m) {z : ℝ} (hz : 0 ≤ z) (hzb : z ≤ bMax m) : psi m z ≤ 0 := by
  rcases le_total z 1 with h | h
  · have := psi_anti (m := m) le_rfl hz h
    rw [psi_zero] at this; exact this
  · have := psi_mono (m := m) h hzb
    rw [psi_bMax hm] at this; exact this

lemma psi_neg_of_lt_bMax {m : ℕ} (hm : 1 ≤ m) {z : ℝ} (hz : 1 ≤ z) (hzb : z < bMax m) :
    psi m z < 0 := by
  have := psi_strictMono hm hz hzb
  rw [psi_bMax hm] at this; exact this

/-! ## The function S_p -/

lemma Sp_of_nonneg {p v : ℝ} (hp : 1 < p) (hv : 0 ≤ v) : Sp p v = v ^ (p - 1) := by
  unfold Sp
  rcases hv.eq_or_lt with h | h
  · subst h
    rw [Real.sign_zero, zero_mul, Real.zero_rpow (by linarith)]
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

lemma Sp_neg (p v : ℝ) : Sp p (-v) = -Sp p v := by
  unfold Sp; rw [Real.sign_neg, abs_neg]; ring

lemma Sp_of_nonpos {p v : ℝ} (hp : 1 < p) (hv : v ≤ 0) : Sp p v = -(-v) ^ (p - 1) := by
  have h := Sp_neg p (-v)
  rw [neg_neg] at h
  rw [h, Sp_of_nonneg hp (by linarith)]

lemma Sp_nonneg {p v : ℝ} (hp : 1 < p) (hv : 0 ≤ v) : 0 ≤ Sp p v := by
  rw [Sp_of_nonneg hp hv]; exact Real.rpow_nonneg hv _

lemma Sp_nonpos {p v : ℝ} (hp : 1 < p) (hv : v ≤ 0) : Sp p v ≤ 0 := by
  rw [Sp_of_nonpos hp hv]
  exact neg_nonpos.mpr (Real.rpow_nonneg (by linarith) _)

lemma Sp_pos {p v : ℝ} (hp : 1 < p) (hv : 0 < v) : 0 < Sp p v := by
  rw [Sp_of_nonneg hp hv.le]; exact Real.rpow_pos_of_pos hv _

lemma Sp_neg' {p v : ℝ} (hp : 1 < p) (hv : v < 0) : Sp p v < 0 := by
  rw [Sp_of_nonpos hp hv.le]
  exact neg_neg_of_pos (Real.rpow_pos_of_pos (by linarith) _)

lemma Sp_strictMono {p : ℝ} (hp : 1 < p) : StrictMono (Sp p) := by
  intro v w hvw
  rcases le_or_gt 0 v with hv | hv
  · rw [Sp_of_nonneg hp hv, Sp_of_nonneg hp (hv.trans hvw.le)]
    exact Real.rpow_lt_rpow hv hvw (by linarith)
  · rcases le_or_gt 0 w with hw | hw
    · exact lt_of_lt_of_le (Sp_neg' hp hv) (Sp_nonneg hp hw)
    · rw [Sp_of_nonpos hp hv.le, Sp_of_nonpos hp hw.le]
      exact neg_lt_neg (Real.rpow_lt_rpow (by linarith) (by linarith) (by linarith))

lemma Sp_eq_max {p : ℝ} (hp : 1 < p) (v : ℝ) :
    Sp p v = (max v 0) ^ (p - 1) - (max (-v) 0) ^ (p - 1) := by
  rcases le_total 0 v with hv | hv
  · rw [Sp_of_nonneg hp hv, max_eq_left hv, max_eq_right (by linarith),
      Real.zero_rpow (by linarith), sub_zero]
  · rw [Sp_of_nonpos hp hv, max_eq_right hv, max_eq_left (by linarith),
      Real.zero_rpow (by linarith), zero_sub]

lemma continuous_Sp {p : ℝ} (hp : 1 < p) : Continuous (Sp p) := by
  have h : Sp p = fun v => (max v 0) ^ (p - 1) - (max (-v) 0) ^ (p - 1) :=
    funext (Sp_eq_max hp)
  rw [h]
  have h1 : Continuous fun x : ℝ => x ^ (p - 1) := Real.continuous_rpow_const (by linarith)
  exact (h1.comp (continuous_id.max continuous_const)).sub
    (h1.comp (continuous_neg.max continuous_const))

/-- For p = 2, S_2(v) = v. -/
lemma Sp_two (v : ℝ) : Sp 2 v = v := by
  rcases le_total 0 v with hv | hv
  · rw [Sp_of_nonneg (by norm_num) hv]; norm_num
  · rw [Sp_of_nonpos (by norm_num) hv]; norm_num

/-! ## Tangent inequality for |.|^p -/

lemma rpow_tangent {a c p : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hp : 1 < p) :
    c ^ p + p * c ^ (p - 1) * (a - c) ≤ a ^ p := by
  rcases hc.eq_or_lt with h | h
  · subst h
    rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    have := Real.rpow_nonneg ha p
    simpa using this
  · have hs : -1 ≤ a / c - 1 := by
      have : 0 ≤ a / c := div_nonneg ha hc
      linarith
    have hB := one_add_mul_self_le_rpow_one_add hs hp.le
    have e1 : 1 + (a / c - 1) = a / c := by ring
    rw [e1, Real.div_rpow ha hc] at hB
    have hcp : 0 < c ^ p := Real.rpow_pos_of_pos h p
    have e2 : c ^ (p - 1) = c ^ p / c := Real.rpow_sub_one h.ne' p
    rw [e2]
    have h3 : (1 + p * (a / c - 1)) * c ^ p ≤ a ^ p / c ^ p * c ^ p :=
      mul_le_mul_of_nonneg_right hB hcp.le
    rw [div_mul_cancel₀ _ hcp.ne'] at h3
    have e3 : c ^ p + p * (c ^ p / c) * (a - c) = (1 + p * (a / c - 1)) * c ^ p := by
      field_simp
    rw [e3]; exact h3

lemma sign_mul_sub_le (A B : ℝ) : Real.sign B * (A - B) ≤ |A| - |B| := by
  rcases lt_trichotomy B 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]
    have := neg_abs_le A; linarith
  · subst h; simp
  · rw [Real.sign_of_pos h, abs_of_pos h]
    have := le_abs_self A; linarith

/-- Tangent (subgradient) inequality for `|.|^p`, p > 1. -/
lemma abs_rpow_tangent {p : ℝ} (hp : 1 < p) (A B : ℝ) :
    |B| ^ p + p * Sp p B * (A - B) ≤ |A| ^ p := by
  have h1 := rpow_tangent (abs_nonneg A) (abs_nonneg B) hp
  have h2 : Sp p B * (A - B) ≤ |B| ^ (p - 1) * (|A| - |B|) := by
    unfold Sp
    have := mul_le_mul_of_nonneg_left (sign_mul_sub_le A B) (Real.rpow_nonneg (abs_nonneg B) (p - 1))
    calc Real.sign B * |B| ^ (p - 1) * (A - B) = |B| ^ (p - 1) * (Real.sign B * (A - B)) := by ring
      _ ≤ _ := this
  have h3 : p * (Sp p B * (A - B)) ≤ p * (|B| ^ (p - 1) * (|A| - |B|)) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  linarith

/-! ## Balance equation (7): existence and uniqueness of the root -/

lemma continuous_integrand (m : ℕ) {p : ℝ} (hp : 1 < p) (b : ℝ) :
    Continuous fun z => Sp p (psi m b - psi m z) :=
  (continuous_Sp hp).comp (continuous_const.sub (continuous_psi m))

lemma continuous_balance (m : ℕ) {p : ℝ} (hp : 1 < p) : Continuous (balance m p) := by
  have hf : Continuous (Function.uncurry fun b z : ℝ => Sp p (psi m b - psi m z)) :=
    (continuous_Sp hp).comp (((continuous_psi m).comp continuous_fst).sub
      ((continuous_psi m).comp continuous_snd))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf continuous_id

lemma balance_one_neg {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp : 1 < p) : balance m p 1 < 0 := by
  have hpos : 0 < ∫ z in (0:ℝ)..1, -Sp p (psi m 1 - psi m z) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact (continuous_integrand m hp 1).neg.intervalIntegrable _ _
    · intro z hz
      have := psi_strictAnti hm hz.1.le hz.2 le_rfl
      exact neg_pos.mpr (Sp_neg' hp (by linarith))
    · norm_num
  rw [intervalIntegral.integral_neg] at hpos
  unfold balance; linarith

lemma psi_neg_of_pos_of_lt_bMax {m : ℕ} (hm : 1 ≤ m) {z : ℝ} (hz : 0 < z) (hzb : z < bMax m) :
    psi m z < 0 := by
  rcases le_total z 1 with h | h
  · have := psi_strictAnti hm le_rfl hz h
    rwa [psi_zero] at this
  · exact psi_neg_of_lt_bMax hm h hzb

lemma balance_bMax_pos {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp : 1 < p) : 0 < balance m p (bMax m) := by
  unfold balance
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · exact (continuous_integrand m hp _).intervalIntegrable _ _
  · intro z hz
    have := psi_neg_of_pos_of_lt_bMax hm hz.1 hz.2
    rw [psi_bMax hm]
    exact Sp_pos hp (by linarith)
  · linarith [one_lt_bMax hm]

/-- The left side of (7) is strictly increasing in b for b >= 1. -/
lemma balance_strictMono {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp : 1 < p) {b₁ b₂ : ℝ} (h1 : 1 ≤ b₁)
    (h12 : b₁ < b₂) : balance m p b₁ < balance m p b₂ := by
  have hint : ∀ b a c, IntervalIntegrable (fun z => Sp p (psi m b - psi m z)) volume a c :=
    fun b a c => (continuous_integrand m hp b).intervalIntegrable _ _
  have hsplit : balance m p b₂ = (∫ z in (0:ℝ)..b₁, Sp p (psi m b₂ - psi m z))
      + ∫ z in b₁..b₂, Sp p (psi m b₂ - psi m z) := by
    unfold balance
    rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _ _) (hint _ _ _)]
  have htail : 0 ≤ ∫ z in b₁..b₂, Sp p (psi m b₂ - psi m z) := by
    apply intervalIntegral.integral_nonneg h12.le
    intro z hz
    have := psi_mono (m := m) (h1.trans hz.1) hz.2
    exact Sp_nonneg hp (by linarith)
  have hpos : 0 < ∫ z in (0:ℝ)..b₁,
      (Sp p (psi m b₂ - psi m z) - Sp p (psi m b₁ - psi m z)) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact (hint _ _ _).sub (hint _ _ _)
    · intro z _
      have := psi_strictMono hm h1 h12
      exact sub_pos.mpr (Sp_strictMono hp (by linarith))
    · linarith
  rw [intervalIntegral.integral_sub (hint _ _ _) (hint _ _ _)] at hpos
  rw [hsplit]; unfold balance; linarith

/-- **Lemma 1, first sentence.** Equation (7) has exactly one solution in (1, (m+1)^(1/(2m))). -/
theorem balance_existsUnique (m : ℕ) (hm : 1 ≤ m) (p : ℝ) (hp : 1 < p) :
    ∃! b : ℝ, b ∈ Ioo 1 (bMax m) ∧ balance m p b = 0 := by
  have hI := intermediate_value_Ioo (one_lt_bMax hm).le (continuous_balance m hp).continuousOn
  obtain ⟨b, hb, hb0⟩ := hI ⟨balance_one_neg hm hp, balance_bMax_pos hm hp⟩
  refine ⟨b, ⟨hb, hb0⟩, ?_⟩
  rintro b' ⟨hb', hb'0⟩
  rcases lt_trichotomy b' b with h | h | h
  · have := balance_strictMono hm hp hb'.1.le h; linarith
  · exact h
  · have := balance_strictMono hm hp hb.1.le h; linarith

/-! ## The flat replacement psi*_m: continuity, convexity, loss -/

lemma psiStar_eq_PP (m : ℕ) {b : ℝ} (hb : 0 ≤ b) (z : ℝ) :
    psiStar m b z = PP m (max (z ^ 2) (b ^ 2)) := by
  unfold psiStar
  split_ifs with h
  · have : z ^ 2 ≤ b ^ 2 := by
      rw [← sq_abs z]; exact pow_le_pow_left₀ (abs_nonneg z) h 2
    rw [max_eq_right this, psi_eq_PP]
  · have h := not_le.mp h
    have : b ^ 2 ≤ z ^ 2 := by
      rw [← sq_abs z]; exact pow_le_pow_left₀ hb h.le 2
    rw [max_eq_left this, psi_eq_PP]

lemma continuous_PP (m : ℕ) : Continuous (PP m) := by
  unfold PP; fun_prop

lemma continuous_psiStar (m : ℕ) {b : ℝ} (hb : 0 ≤ b) : Continuous (psiStar m b) := by
  have : psiStar m b = fun z => PP m (max (z ^ 2) (b ^ 2)) := funext (psiStar_eq_PP m hb)
  rw [this]
  exact (continuous_PP m).comp ((continuous_pow 2).max continuous_const)

/-- **Lemma 1 (from its proof).** psi*_m is convex on the whole line (only b >= 1 is needed). -/
theorem psiStar_convexOn (m : ℕ) {b : ℝ} (hb : 1 ≤ b) : ConvexOn ℝ univ (psiStar m b) := by
  have hb0 : (0:ℝ) ≤ b := by linarith
  have hb2 : (1:ℝ) ≤ b ^ 2 := by nlinarith
  set g : ℝ → ℝ := fun z => max (z ^ 2) (b ^ 2) with hg
  have hgc : ConvexOn ℝ univ g := by
    have h1 : ConvexOn ℝ univ (fun z : ℝ => z ^ 2) := Even.convexOn_pow (n := 2) (by decide)
    have h2 : ConvexOn ℝ univ (fun _ : ℝ => b ^ 2) := convexOn_const _ convex_univ
    exact h1.sup h2
  have himg : g '' univ = Ici (b ^ 2) := by
    ext X; constructor
    · rintro ⟨z, -, rfl⟩
      show b ^ 2 ≤ max (z ^ 2) (b ^ 2)
      exact le_max_right _ _
    · intro hX
      have hX' : b ^ 2 ≤ X := hX
      have hX0 : 0 ≤ X := by nlinarith
      refine ⟨Real.sqrt X, mem_univ _, ?_⟩
      simp only [hg]
      rw [Real.sq_sqrt hX0]; exact max_eq_left hX'
  have hPc : ConvexOn ℝ (Ici (b ^ 2)) (PP m) := by
    have h1 : ConvexOn ℝ (Ici (b ^ 2)) (fun X : ℝ => X ^ (m + 1)) :=
      (convexOn_pow (m + 1)).subset (Ici_subset_Ici.mpr (by positivity)) (convex_Ici _)
    have h2 : ConcaveOn ℝ (Ici (b ^ 2)) (fun X : ℝ => ((m:ℝ) + 1) • X) :=
      (concaveOn_id (convex_Ici _)).smul (by positivity)
    exact h1.sub h2
  have hPm : MonotoneOn (PP m) (Ici (b ^ 2)) := fun X hX Y _ hXY => PP_mono (hb2.trans hX) hXY
  have hcomp := ConvexOn.comp (f := g) (s := univ) (g := PP m) (by rw [himg]; exact hPc) hgc
    (by rw [himg]; exact hPm)
  have e : psiStar m b = PP m ∘ g := funext (psiStar_eq_PP m hb0)
  rw [e]; exact hcomp

/-- **Lemma 1.** The loss of psi*_m on [-R, R] is E_{m,p}. -/
theorem psiStar_loss (m : ℕ) (p b R : ℝ) (hp : 0 < p) (hb : 0 ≤ b) (hR : b ≤ R) :
    ∫ z in (-R)..R, |psiStar m b z - psi m z| ^ p = modelLoss m p b := by
  have hc : Continuous fun z => |psiStar m b z - psi m z| ^ p :=
    (Real.continuous_rpow_const hp.le).comp (((continuous_psiStar m hb).sub (continuous_psi m)).abs)
  have hint : ∀ a c, IntervalIntegrable (fun z => |psiStar m b z - psi m z| ^ p) volume a c :=
    fun a c => hc.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-R) (-b)) (hint (-b) R),
    ← intervalIntegral.integral_add_adjacent_intervals (hint (-b) b) (hint b R)]
  have hzero : ∀ z, b ≤ |z| → |psiStar m b z - psi m z| ^ p = 0 := by
    intro z hz
    have : psiStar m b z = psi m z := by
      unfold psiStar; split_ifs with h
      · have : |z| = b := le_antisymm h hz
        rw [← this, psi_abs]
      · rfl
    rw [this, sub_self, abs_zero, Real.zero_rpow hp.ne']
  have h1 : ∫ z in (-R)..(-b), |psiStar m b z - psi m z| ^ p = 0 := by
    have : ∫ z in (-R)..(-b), |psiStar m b z - psi m z| ^ p = ∫ _z in (-R)..(-b), (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro z hz
      rw [uIcc_of_le (by linarith)] at hz
      exact hzero z (by rw [abs_of_nonpos (by linarith [hz.2])]; linarith [hz.2])
    rw [this]; simp
  have h3 : ∫ z in b..R, |psiStar m b z - psi m z| ^ p = 0 := by
    have : ∫ z in b..R, |psiStar m b z - psi m z| ^ p = ∫ _z in b..R, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro z hz
      rw [uIcc_of_le hR] at hz
      exact hzero z (by rw [abs_of_nonneg (by linarith [hz.1])]; exact hz.1)
    rw [this]; simp
  have h2 : ∫ z in (-b)..b, |psiStar m b z - psi m z| ^ p = modelLoss m p b := by
    unfold modelLoss
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le (by linarith)] at hz
    have : psiStar m b z = psi m b := by unfold psiStar; rw [if_pos (abs_le.mpr hz)]
    simp only [this]
  rw [h1, h2, h3]; ring

/-! ## The lower bound -/

/-- An even convex function on [-R, R] is nondecreasing on [0, R]. -/
lemma even_convex_mono {R : ℝ} {w : ℝ → ℝ} (hw : ConvexOn ℝ (Icc (-R) R) w)
    (heven : ∀ z, w (-z) = w z) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ R) :
    w x ≤ w y := by
  rcases eq_or_lt_of_le (hx.trans hxy) with hy0 | hy0
  · have : x = y := by linarith
    rw [this]
  · have hmem1 : -y ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
    have hmem2 : y ∈ Icc (-R) R := ⟨by linarith, hy⟩
    have ha : 0 ≤ (y - x) / (2 * y) := div_nonneg (by linarith) (by linarith)
    have hb : 0 ≤ (y + x) / (2 * y) := div_nonneg (by linarith) (by linarith)
    have hab : (y - x) / (2 * y) + (y + x) / (2 * y) = 1 := by field_simp; ring
    have h := hw.2 hmem1 hmem2 ha hb hab
    have e : ((y - x) / (2 * y)) • (-y) + ((y + x) / (2 * y)) • y = x := by
      simp only [smul_eq_mul]; field_simp; ring
    rw [e, heven y] at h
    simp only [smul_eq_mul] at h
    calc w x ≤ (y - x) / (2 * y) * w y + (y + x) / (2 * y) * w y := h
      _ = ((y - x) / (2 * y) + (y + x) / (2 * y)) * w y := by ring
      _ = w y := by rw [hab, one_mul]

/-- The point c in [0,1] where psi_m(c) = psi_m(b): the residual changes sign there. -/
lemma exists_sign_change {m : ℕ} (hm : 1 ≤ m) {b : ℝ} (hb : b ∈ Ioo 1 (bMax m)) :
    ∃ c ∈ Icc (0:ℝ) 1, psi m c = psi m b := by
  have hI := intermediate_value_Icc' (zero_le_one' ℝ) (continuous_psi m).continuousOn
  have hmem : psi m b ∈ Icc (psi m 1) (psi m 0) := by
    refine ⟨psi_mono le_rfl hb.1.le, ?_⟩
    rw [psi_zero]; exact (psi_neg_of_lt_bMax hm hb.1.le hb.2).le
  obtain ⟨c, hc, hcb⟩ := hI hmem
  exact ⟨c, hc, hcb⟩

/-- Orthogonality inequality (replaces the paper's integration by parts against the second-derivative
measure): for every continuous convex v, ∫_{-b}^{b} s (v - psi*_m) >= 0 where
s = S_p(psi*_m - psi_m). -/
lemma residual_pairing_nonneg (m : ℕ) (hm : 1 ≤ m) (p : ℝ) (hp : 1 < p) (b : ℝ)
    (hb : b ∈ Ioo 1 (bMax m)) (hbal : balance m p b = 0) (R : ℝ) (hR : b < R)
    (v : ℝ → ℝ) (hvc : ContinuousOn v (Icc (-R) R)) (hvx : ConvexOn ℝ (Icc (-R) R) v) :
    0 ≤ ∫ z in (-b)..b, Sp p (psi m b - psi m z) * (v z - psi m b) := by
  have hb0 : 0 < b := by linarith [hb.1]
  set s : ℝ → ℝ := fun z => Sp p (psi m b - psi m z) with hs
  have hsc : Continuous s := continuous_integrand m hp b
  have hseven : ∀ z, s (-z) = s z := fun z => by simp only [hs, psi_neg]
  have hsub : Icc (-b) b ⊆ Icc (-R) R := Icc_subset_Icc (by linarith) hR.le
  have hvcb : ContinuousOn v (Icc (-b) b) := hvc.mono hsub
  have hvnc : ContinuousOn (fun z => v (-z)) (Icc (-b) b) :=
    hvcb.comp continuous_neg.continuousOn
      (fun z hz => ⟨by linarith [hz.2], by linarith [hz.1]⟩)
  set H : ℝ → ℝ := fun z => s z * (v z - psi m b) with hH
  have hHc : ContinuousOn H (Icc (-b) b) := hsc.continuousOn.mul (hvcb.sub continuousOn_const)
  have hHnc : ContinuousOn (fun z => H (-z)) (Icc (-b) b) :=
    hHc.comp continuous_neg.continuousOn
      (fun z hz => ⟨by linarith [hz.2], by linarith [hz.1]⟩)
  have h0b : Icc (0:ℝ) b ⊆ Icc (-b) b := Icc_subset_Icc (by linarith) le_rfl
  have hb0' : Icc (-b) 0 ⊆ Icc (-b) b := Icc_subset_Icc le_rfl hb0.le
  have hHi1 : IntervalIntegrable H volume (-b) 0 :=
    (hHc.mono hb0').intervalIntegrable_of_Icc (by linarith)
  have hHi2 : IntervalIntegrable H volume 0 b :=
    (hHc.mono h0b).intervalIntegrable_of_Icc hb0.le
  have hHni : IntervalIntegrable (fun z => H (-z)) volume 0 b :=
    (hHnc.mono h0b).intervalIntegrable_of_Icc hb0.le
  rw [← intervalIntegral.integral_add_adjacent_intervals hHi1 hHi2]
  have hneg : ∫ z in (-b)..0, H z = ∫ z in (0:ℝ)..b, H (-z) := by
    rw [intervalIntegral.integral_comp_neg]; simp
  rw [hneg, ← intervalIntegral.integral_add hHni hHi2]
  obtain ⟨c, hc, hcb⟩ := exists_sign_change hm hb
  set w : ℝ → ℝ := fun z => v z + v (-z) with hw
  have hwc : ContinuousOn w (Icc (-b) b) := hvcb.add hvnc
  have hcongr : ∫ z in (0:ℝ)..b, (H (-z) + H z)
      = ∫ z in (0:ℝ)..b, (s z * (w z - w c) + (w c - 2 * psi m b) * s z) := by
    apply intervalIntegral.integral_congr
    intro z _
    simp only [hH, hseven, hw]; ring
  have hi1 : IntervalIntegrable (fun z => s z * (w z - w c)) volume 0 b :=
    ((hsc.continuousOn.mul (hwc.sub continuousOn_const)).mono h0b).intervalIntegrable_of_Icc hb0.le
  have hi2 : IntervalIntegrable (fun z => (w c - 2 * psi m b) * s z) volume 0 b :=
    (continuous_const.mul hsc).intervalIntegrable _ _
  rw [hcongr, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
  have hbal' : ∫ z in (0:ℝ)..b, s z = 0 := hbal
  rw [hbal', mul_zero, add_zero]
  -- w is convex and even, hence nondecreasing on [0, R]
  have hvnx : ConvexOn ℝ (Icc (-R) R) (fun z => v (-z)) := by
    refine ⟨convex_Icc _ _, fun x hx y hy a d ha hd had => ?_⟩
    have hx' : -x ∈ Icc (-R) R := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hy' : -y ∈ Icc (-R) R := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have h := hvx.2 hx' hy' ha hd had
    have e : a • (-x) + d • (-y) = -(a • x + d • y) := by simp only [smul_eq_mul]; ring
    rw [e] at h; exact h
  have hwx : ConvexOn ℝ (Icc (-R) R) w := hvx.add hvnx
  have hweven : ∀ z, w (-z) = w z := fun z => by simp only [hw, neg_neg]; ring
  apply intervalIntegral.integral_nonneg hb0.le
  intro z hz
  rcases le_total z c with hzc | hzc
  · -- s z <= 0 and w z <= w c
    have h1 : psi m c ≤ psi m z := psi_anti hz.1 hzc hc.2
    have h2 : s z ≤ 0 := Sp_nonpos hp (by rw [← hcb]; linarith)
    have h3 : w z ≤ w c := even_convex_mono hwx hweven hz.1 hzc (by linarith [hc.2, hb.1])
    exact mul_nonneg_of_nonpos_of_nonpos h2 (by linarith)
  · have h1 : psi m z ≤ psi m b := by
      rcases le_total z 1 with hz1 | hz1
      · rw [← hcb]; exact psi_anti hc.1 hzc hz1
      · exact psi_mono hz1 hz.2
    have h2 : 0 ≤ s z := Sp_nonneg hp (by linarith)
    have h3 : w c ≤ w z := even_convex_mono hwx hweven hc.1 hzc (by linarith [hz.2])
    exact mul_nonneg h2 (by linarith)

/-- **Lemma 1, lower bound.** For every R > b, every continuous convex v on [-R, R] has loss at
least E_{m,p}. -/
theorem modelLoss_le (m : ℕ) (hm : 1 ≤ m) (p : ℝ) (hp : 1 < p) (b : ℝ)
    (hb : b ∈ Ioo 1 (bMax m)) (hbal : balance m p b = 0) (R : ℝ) (hR : b < R)
    (v : ℝ → ℝ) (hvc : ContinuousOn v (Icc (-R) R)) (hvx : ConvexOn ℝ (Icc (-R) R) v) :
    modelLoss m p b ≤ ∫ z in (-R)..R, |v z - psi m z| ^ p := by
  have hb0 : 0 < b := by linarith [hb.1]
  have hp0 : 0 ≤ p := by linarith
  have hsub : Icc (-b) b ⊆ Icc (-R) R := Icc_subset_Icc (by linarith) hR.le
  have hvcb : ContinuousOn v (Icc (-b) b) := hvc.mono hsub
  have hFc : ContinuousOn (fun z => |v z - psi m z| ^ p) (Icc (-R) R) :=
    (Real.continuous_rpow_const hp0).comp_continuousOn
      ((hvc.sub (continuous_psi m).continuousOn).abs)
  have hFi : IntervalIntegrable (fun z => |v z - psi m z| ^ p) volume (-R) R :=
    hFc.intervalIntegrable_of_Icc (by linarith)
  have hFib : IntervalIntegrable (fun z => |v z - psi m z| ^ p) volume (-b) b :=
    (hFc.mono hsub).intervalIntegrable_of_Icc (by linarith)
  have stepa : ∫ z in (-b)..b, |v z - psi m z| ^ p ≤ ∫ z in (-R)..R, |v z - psi m z| ^ p :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) hR.le
      (Eventually.of_forall fun z => Real.rpow_nonneg (abs_nonneg _) _) hFi
  have hGi : IntervalIntegrable (fun z => |psi m b - psi m z| ^ p) volume (-b) b :=
    ((Real.continuous_rpow_const hp0).comp
      ((continuous_const.sub (continuous_psi m)).abs)).intervalIntegrable _ _
  have hHi : IntervalIntegrable (fun z => Sp p (psi m b - psi m z) * (v z - psi m b))
      volume (-b) b :=
    ((continuous_integrand m hp b).continuousOn.mul
      (hvcb.sub continuousOn_const)).intervalIntegrable_of_Icc (by linarith)
  have hle : ∫ z in (-b)..b, (|psi m b - psi m z| ^ p
        + p * (Sp p (psi m b - psi m z) * (v z - psi m b)))
      ≤ ∫ z in (-b)..b, |v z - psi m z| ^ p := by
    apply intervalIntegral.integral_mono_on (by linarith) (hGi.add (hHi.const_mul p)) hFib
    intro z _
    have h := abs_rpow_tangent hp (v z - psi m z) (psi m b - psi m z)
    have e : v z - psi m z - (psi m b - psi m z) = v z - psi m b := by ring
    rw [e] at h
    linarith
  rw [intervalIntegral.integral_add hGi (hHi.const_mul p),
    intervalIntegral.integral_const_mul] at hle
  have hpair := residual_pairing_nonneg m hm p hp b hb hbal R hR v hvc hvx
  have : 0 ≤ p * ∫ z in (-b)..b, Sp p (psi m b - psi m z) * (v z - psi m b) :=
    mul_nonneg hp0 hpair
  unfold modelLoss
  linarith

/-- **Lemma 1, second sentence.** For every R > b, psi*_m is a continuous convex function, and the
minimum of ∫_{-R}^R |v - psi_m|^p over continuous convex v on [-R, R] is E_{m,p}, attained at
psi*_m. -/
theorem lemma1_minimizer (m : ℕ) (hm : 1 ≤ m) (p : ℝ) (hp : 1 < p) (b : ℝ)
    (hb : b ∈ Ioo 1 (bMax m)) (hbal : balance m p b = 0) (R : ℝ) (hR : b < R) :
    (ContinuousOn (psiStar m b) (Icc (-R) R) ∧ ConvexOn ℝ (Icc (-R) R) (psiStar m b)) ∧
    (∫ z in (-R)..R, |psiStar m b z - psi m z| ^ p) = modelLoss m p b ∧
    IsLeast ((fun v : ℝ → ℝ => ∫ z in (-R)..R, |v z - psi m z| ^ p) ''
      {v | ContinuousOn v (Icc (-R) R) ∧ ConvexOn ℝ (Icc (-R) R) v}) (modelLoss m p b) := by
  have hb0 : (0:ℝ) ≤ b := by linarith [hb.1]
  have hfeas : ContinuousOn (psiStar m b) (Icc (-R) R) ∧ ConvexOn ℝ (Icc (-R) R) (psiStar m b) :=
    ⟨(continuous_psiStar m hb0).continuousOn,
      (psiStar_convexOn m hb.1.le).subset (subset_univ _) (convex_Icc _ _)⟩
  have hloss := psiStar_loss m p b R (by linarith) hb0 hR.le
  refine ⟨hfeas, hloss, ⟨psiStar m b, hfeas, hloss⟩, ?_⟩
  rintro _ ⟨v, ⟨hvc, hvx⟩, rfl⟩
  exact modelLoss_le m hm p hp b hb hbal R hR v hvc hvx

/-- **Lemma 1, complete statement**: there is exactly one b in (1, (m+1)^(1/(2m))) solving (7), and
for that b and every R > b the flat replacement psi*_m minimizes the loss over continuous convex
functions on [-R, R], with minimum E_{m,p}. -/
theorem lemma1 (m : ℕ) (hm : 1 ≤ m) (p : ℝ) (hp : 1 < p) :
    ∃! b : ℝ, (b ∈ Ioo 1 (bMax m) ∧ balance m p b = 0) ∧
      ∀ R, b < R →
        (ContinuousOn (psiStar m b) (Icc (-R) R) ∧ ConvexOn ℝ (Icc (-R) R) (psiStar m b)) ∧
        (∫ z in (-R)..R, |psiStar m b z - psi m z| ^ p) = modelLoss m p b ∧
        IsLeast ((fun v : ℝ → ℝ => ∫ z in (-R)..R, |v z - psi m z| ^ p) ''
          {v | ContinuousOn v (Icc (-R) R) ∧ ConvexOn ℝ (Icc (-R) R) v}) (modelLoss m p b) := by
  obtain ⟨b, ⟨hb, hbal⟩, huniq⟩ := balance_existsUnique m hm p hp
  refine ⟨b, ⟨⟨hb, hbal⟩, fun R hR => lemma1_minimizer m hm p hp b hb hbal R hR⟩, ?_⟩
  rintro b' ⟨hb', -⟩
  exact huniq b' hb'

end

end PredictConvexFitLoss

#print axioms PredictConvexFitLoss.balance_existsUnique
#print axioms PredictConvexFitLoss.psiStar_convexOn
#print axioms PredictConvexFitLoss.psiStar_loss
#print axioms PredictConvexFitLoss.modelLoss_le
#print axioms PredictConvexFitLoss.lemma1_minimizer
#print axioms PredictConvexFitLoss.lemma1
