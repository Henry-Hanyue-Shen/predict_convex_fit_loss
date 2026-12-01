/-
Section 4.4 ("Other contact orders and loss powers"):
Table 3 (three interval targets) and the composite angular target
`f_t(θ) = exp((1+t) e^{cos θ - 1})`.

This file establishes the hypotheses of the theorems for these targets (curvature formulas, contact
data `(m, κ, λ)`, positivity away from the contact, the scales `σ, α` of eq. (5) and the resulting
closed-form leading coefficients and exponents).  The asymptotic laws are in `Table3.lean`
(Table 3) and `AngularExamples.lean` (eq. (20)).
-/
import PredictConvexFitLoss.ClosedForms

namespace PredictConvexFitLoss

open Real

/-! Definitions `ContactExpansion` (hypothesis (4)), `sigma`, `alpha` (scales (5)) and
`lawExponent` are in `PredictConvexFitLoss/ClosedForms.lean`. -/

/-! ## Table 3, row 1: `f_t(x) = e^x (x² - 4x + 6) - 6 - 2x - t x²/2` on `[-2,2]` -/

/-- Row 1 curvature: `f_t'' = x² e^x - t` (for all real `t, x`). -/
theorem table3_row1_curvature (t x : ℝ) :
    deriv (deriv fun x : ℝ => exp x * (x ^ 2 - 4 * x + 6) - 6 - 2 * x - t * x ^ 2 / 2) x
      = x ^ 2 * exp x - t := by
  have h1 : ∀ y : ℝ, HasDerivAt
      (fun x : ℝ => exp x * (x ^ 2 - 4 * x + 6) - 6 - 2 * x - t * x ^ 2 / 2)
      (exp y * (y ^ 2 - 2 * y + 2) - 2 - t * y) y := by
    intro y
    have := ((((Real.hasDerivAt_exp y).mul
      (((hasDerivAt_pow 2 y).sub ((hasDerivAt_id' y).const_mul 4)).add_const 6)).sub_const 6).sub
      ((hasDerivAt_id' y).const_mul 2)).sub (((hasDerivAt_pow 2 y).const_mul t).div_const 2)
    convert this using 1
    simp
    ring
  have h1' : deriv (fun x : ℝ => exp x * (x ^ 2 - 4 * x + 6) - 6 - 2 * x - t * x ^ 2 / 2)
      = fun y => exp y * (y ^ 2 - 2 * y + 2) - 2 - t * y := funext fun y => (h1 y).deriv
  rw [h1']
  have h2 : HasDerivAt (fun y : ℝ => exp y * (y ^ 2 - 2 * y + 2) - 2 - t * y)
      (x ^ 2 * exp x - t) x := by
    have := (((Real.hasDerivAt_exp x).mul
      (((hasDerivAt_pow 2 x).sub ((hasDerivAt_id' x).const_mul 2)).add_const 2)).sub_const 2).sub
      ((hasDerivAt_id' x).const_mul t)
    convert this using 1
    simp
    ring
  exact h2.deriv

/-- Row 1 positivity away from zero at `t = 0`: `q_0(x) = x² e^x > 0` for every real `x ≠ 0`
(in particular on `[-2,2] \ {0}`). -/
theorem table3_row1_pos (x : ℝ) (hx : x ≠ 0) : 0 < x ^ 2 * exp x - 0 := by
  have := exp_pos x
  rw [sub_zero]
  positivity

/-- Row 1: `q_0(0) = 0`. -/
theorem table3_row1_zero : (0 : ℝ) ^ 2 * exp 0 - 0 = 0 := by simp

theorem sigma_row1 : sigma 1 1 1 = √3 := by
  rw [sigma, Real.sqrt_eq_rpow]
  norm_num

theorem alpha_row1 : alpha 1 1 1 = 3 / 4 := by
  rw [alpha, sigma_row1, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Row 1 leading coefficient: with `E_{1,2} = (1280/5103) √(5/3)` (the value is taken from the
paper; it is not derived here), `α² σ E_{1,2} = 80 √5 / 567`. -/
theorem table3_row1_coeff :
    alpha 1 1 1 ^ 2 * sigma 1 1 1 * ((1280 / 5103) * √(5 / 3)) = 80 * √5 / 567 := by
  rw [alpha_row1, sigma_row1]
  have h : √3 * √(5 / 3 : ℝ) = √5 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  linear_combination (80 / 567 : ℝ) * h

/-- Row 1 exponent: `2 + 5/(2·1) = 9/2`. -/
theorem table3_row1_exponent : lawExponent 1 2 = 9 / 2 := by
  rw [lawExponent]; norm_num

/-! ## Table 3, row 2: `f_t(x) = x^8/56 - t x²/2` on `[-1,1]` -/

/-- Row 2 curvature: `f_t'' = x^6 - t`. -/
theorem table3_row2_curvature (t x : ℝ) :
    deriv (deriv fun x : ℝ => x ^ 8 / 56 - t * x ^ 2 / 2) x = x ^ 6 - t := by
  have h1 : ∀ y : ℝ, HasDerivAt (fun x : ℝ => x ^ 8 / 56 - t * x ^ 2 / 2)
      (y ^ 7 / 7 - t * y) y := by
    intro y
    have := ((hasDerivAt_pow 8 y).div_const 56).sub
      (((hasDerivAt_pow 2 y).const_mul t).div_const 2)
    convert this using 1
    simp
    ring
  have h1' : deriv (fun x : ℝ => x ^ 8 / 56 - t * x ^ 2 / 2)
      = fun y => y ^ 7 / 7 - t * y := funext fun y => (h1 y).deriv
  rw [h1']
  have h2 : HasDerivAt (fun y : ℝ => y ^ 7 / 7 - t * y) (x ^ 6 - t) x := by
    have := ((hasDerivAt_pow 7 x).div_const 7).sub ((hasDerivAt_id' x).const_mul t)
    convert this using 1
    simp
  exact h2.deriv

/-- Row 2 positivity away from zero at `t = 0`: `q_0(x) = x^6 > 0` for every real `x ≠ 0`. -/
theorem table3_row2_pos (x : ℝ) (hx : x ≠ 0) : 0 < x ^ 6 - 0 := by
  rw [sub_zero]
  positivity

/-- Row 2: `q_0(0) = 0`. -/
theorem table3_row2_zero : (0 : ℝ) ^ 6 - 0 = 0 := by simp

/-- Row 2 contact data `(m, κ, λ) = (3, 1, 1)`; the remainder is identically zero. -/
theorem table3_row2_contact : ContactExpansion (fun t x => x ^ 6 - t) 3 1 1 := by
  intro η hη
  refine ⟨1, one_pos, fun t x ht _ _ => ?_⟩
  have h : x ^ 6 - t - (-1 * t + 1 * x ^ (2 * 3)) = 0 := by ring
  rw [h, abs_zero]
  positivity

theorem sigma_row2 : sigma 3 1 1 = (7 : ℝ) ^ (1 / 6 : ℝ) := by
  rw [sigma]
  norm_num

/-- Row 2 leading coefficient: `α² σ = 7^{5/6} / 64`. -/
theorem table3_row2_coeff :
    alpha 3 1 1 ^ 2 * sigma 3 1 1 = (7 : ℝ) ^ (5 / 6 : ℝ) / 64 := by
  have h : (7 : ℝ) ^ (5 / 6 : ℝ) = ((7 : ℝ) ^ (1 / 6 : ℝ)) ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [alpha, sigma_row2, h]
  push_cast
  ring

/-- Row 2 exponent: `2 + 5/(2·3) = 17/6`. -/
theorem table3_row2_exponent : lawExponent 3 2 = 17 / 6 := by
  rw [lawExponent]; norm_num

/-! ## Table 3, row 3: `f_t(x) = cosh x - 1 - (1+t) x²/2 - x⁴/24` on `[-1,1]` -/

/-- Row 3 curvature: `f_t'' = cosh x - 1 - x²/2 - t`. -/
theorem table3_row3_curvature (t x : ℝ) :
    deriv (deriv fun x : ℝ => cosh x - 1 - (1 + t) * x ^ 2 / 2 - x ^ 4 / 24) x
      = cosh x - 1 - x ^ 2 / 2 - t := by
  have h1 : ∀ y : ℝ, HasDerivAt (fun x : ℝ => cosh x - 1 - (1 + t) * x ^ 2 / 2 - x ^ 4 / 24)
      (sinh y - (1 + t) * y - y ^ 3 / 6) y := by
    intro y
    have := (((Real.hasDerivAt_cosh y).sub_const 1).sub
      (((hasDerivAt_pow 2 y).const_mul (1 + t)).div_const 2)).sub
      ((hasDerivAt_pow 4 y).div_const 24)
    convert this using 1
    simp
    ring
  have h1' : deriv (fun x : ℝ => cosh x - 1 - (1 + t) * x ^ 2 / 2 - x ^ 4 / 24)
      = fun y => sinh y - (1 + t) * y - y ^ 3 / 6 := funext fun y => (h1 y).deriv
  rw [h1']
  have h2 : HasDerivAt (fun y : ℝ => sinh y - (1 + t) * y - y ^ 3 / 6)
      (cosh x - 1 - x ^ 2 / 2 - t) x := by
    have := ((Real.hasDerivAt_sinh x).sub ((hasDerivAt_id' x).const_mul (1 + t))).sub
      ((hasDerivAt_pow 3 x).div_const 6)
    convert this using 1
    simp
    ring
  exact h2.deriv

/-- Row 3 positivity away from zero at `t = 0`: `q_0(x) = cosh x - 1 - x²/2 > 0` for every real
`x ≠ 0`. -/
theorem table3_row3_pos (x : ℝ) (hx : x ≠ 0) : 0 < cosh x - 1 - x ^ 2 / 2 - 0 := by
  have h2 : cosh x = cosh (x / 2) ^ 2 + sinh (x / 2) ^ 2 := by
    rw [← Real.cosh_two_mul]; congr 1; ring
  have h3 := Real.cosh_sq (x / 2)
  have h4 : (x / 2) ^ 2 < sinh (x / 2) ^ 2 := by
    rcases lt_or_gt_of_ne hx with h | h
    · have : sinh (x / 2) < x / 2 := Real.sinh_lt_self_iff.2 (by linarith)
      nlinarith
    · have : x / 2 < sinh (x / 2) := Real.self_lt_sinh_iff.2 (by linarith)
      nlinarith
  nlinarith

/-- Row 3: `q_0(0) = 0`. -/
theorem table3_row3_zero : cosh 0 - 1 - (0 : ℝ) ^ 2 / 2 - 0 = 0 := by simp

theorem sigma_row3 : sigma 2 1 (1 / 24) = (120 : ℝ) ^ (1 / 4 : ℝ) := by
  rw [sigma]
  norm_num

/-- Row 3 leading coefficient: `α² σ = (10/3) · 120^{1/4}`. -/
theorem table3_row3_coeff :
    alpha 2 1 (1 / 24) ^ 2 * sigma 2 1 (1 / 24) = (10 / 3) * (120 : ℝ) ^ (1 / 4 : ℝ) := by
  have h : ((120 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 120 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [alpha, sigma_row3]
  push_cast
  linear_combination (1 / 36 : ℝ) * (120 : ℝ) ^ (1 / 4 : ℝ) * h

/-- Row 3 exponent: `2 + 5/(2·2) = 13/4`. -/
theorem table3_row3_exponent : lawExponent 2 2 = 13 / 4 := by
  rw [lawExponent]; norm_num

/-! ## The composite target `f_t(θ) = exp((1+t) e^{cos θ - 1})` -/

/-- Composite target `f_t(θ) = exp((1+t) e^{cos θ - 1})`. -/
noncomputable def fNest (t θ : ℝ) : ℝ := exp ((1 + t) * exp (cos θ - 1))

/-- The angular operator `L f = f'' + f`. -/
noncomputable def Lop (f : ℝ → ℝ) (θ : ℝ) : ℝ := deriv (deriv f) θ + f θ

/-- The bracket `1 - a z e^{z-1} + (1 - z²){a e^{z-1} + a² e^{2(z-1)}}`. -/
noncomputable def nestBracket (a z : ℝ) : ℝ :=
  1 - a * z * exp (z - 1) + (1 - z ^ 2) * (a * exp (z - 1) + a ^ 2 * exp (2 * (z - 1)))

/-- The displayed formula: `L f_t = f_t · [1 - a z e^{z-1} + (1-z²){a e^{z-1} + a² e^{2(z-1)}}]`
with `z = cos θ`, `a = 1 + t` (for all real `t, θ`). -/
theorem nest_L (t θ : ℝ) :
    Lop (fNest t) θ
      = fNest t θ * (1 - (1 + t) * cos θ * exp (cos θ - 1)
          + (1 - cos θ ^ 2) * ((1 + t) * exp (cos θ - 1)
            + (1 + t) ^ 2 * exp (2 * (cos θ - 1)))) := by
  have hE : ∀ y : ℝ, HasDerivAt (fun x : ℝ => exp (cos x - 1)) (exp (cos y - 1) * (-sin y)) y :=
    fun y => ((Real.hasDerivAt_cos y).sub_const 1).exp
  have h1 : ∀ y : ℝ, HasDerivAt (fNest t)
      (fNest t y * ((1 + t) * (exp (cos y - 1) * (-sin y)))) y :=
    fun y => ((hE y).const_mul (1 + t)).exp
  have h1' : deriv (fNest t)
      = fun y => fNest t y * ((1 + t) * (exp (cos y - 1) * (-sin y))) :=
    funext fun y => (h1 y).deriv
  have h2 : HasDerivAt (fun y => fNest t y * ((1 + t) * (exp (cos y - 1) * (-sin y))))
      (fNest t θ * ((1 + t) * (exp (cos θ - 1) * (-sin θ)))
          * ((1 + t) * (exp (cos θ - 1) * (-sin θ)))
        + fNest t θ * ((1 + t) * (exp (cos θ - 1) * (-sin θ) * (-sin θ)
          + exp (cos θ - 1) * (-cos θ)))) θ :=
    (h1 θ).mul (((hE θ).mul (Real.hasDerivAt_sin θ).neg).const_mul (1 + t))
  rw [Lop, h1', h2.deriv]
  have h3 : exp (2 * (cos θ - 1)) = exp (cos θ - 1) * exp (cos θ - 1) := by
    rw [← Real.exp_add]; ring_nf
  have hs := Real.sin_sq_add_cos_sq θ
  rw [h3]
  linear_combination fNest t θ * ((1 + t) * exp (cos θ - 1)
    + (1 + t) ^ 2 * (exp (cos θ - 1) * exp (cos θ - 1))) * hs

theorem nest_L_eq_bracket (t θ : ℝ) :
    Lop (fNest t) θ = fNest t θ * nestBracket (1 + t) (cos θ) := nest_L t θ

/-- Global positivity at `a = 1`, for ALL real `z < 1` (not only `z = cos θ ∈ [-1,1)`):
`1 - z e^{z-1} + (1-z²)(e^{z-1} + e^{2(z-1)}) > 0`. -/
theorem nest_bracket_pos (z : ℝ) (hz : z < 1) :
    0 < 1 - z * exp (z - 1) + (1 - z ^ 2) * (exp (z - 1) + exp (2 * (z - 1))) := by
  have h3 : exp (2 * (z - 1)) = exp (z - 1) * exp (z - 1) := by
    rw [← Real.exp_add]; ring_nf
  rw [h3]
  have hw0 : 0 < exp (z - 1) := exp_pos _
  have hw1 : exp (z - 1) < 1 := by
    have := Real.exp_lt_exp.2 (show z - 1 < 0 by linarith)
    rwa [Real.exp_zero] at this
  generalize hw : exp (z - 1) = w at *
  rcases le_or_gt (-1) z with h | h
  · have h1 : z * w < 1 := by nlinarith
    have h2 : 0 ≤ 1 - z ^ 2 := by nlinarith
    have h3 : 0 ≤ (1 - z ^ 2) * (w + w * w) := mul_nonneg h2 (by positivity)
    linarith
  · -- `z < -1`: multiply by `R = e^{1-z}`
    have hs : 0 < 1 - z := by linarith
    have hq := Real.quadratic_le_exp_of_nonneg (x := (1 - z) / 2) (by linarith)
    have hR : exp (1 - z) = exp ((1 - z) / 2) * exp ((1 - z) / 2) := by
      rw [← Real.exp_add]; ring_nf
    have hRw : exp (1 - z) * w = 1 := by
      rw [← hw, ← Real.exp_add]; simp
    have hRpos : 0 < exp (1 - z) := exp_pos _
    have hP : 0 ≤ 1 + (1 - z) / 2 + ((1 - z) / 2) ^ 2 / 2 := by positivity
    have hRb : 2 * z ^ 2 + z - 2 ≤ exp (1 - z) := by
      rw [hR]
      have hsq := mul_self_le_mul_self hP hq
      nlinarith [mul_nonneg hs.le (sq_nonneg ((1 - z) - 6)), pow_pos hs 4]
    generalize exp (1 - z) = R at *
    have hneg : 1 - z ^ 2 < 0 := by nlinarith
    have key : 0 < R * (1 - z * w + (1 - z ^ 2) * (w + w * w)) := by
      have e : R * (1 - z * w + (1 - z ^ 2) * (w + w * w))
          = R - z + (1 - z ^ 2) * (1 + w) := by
        linear_combination (-z + (1 - z ^ 2) * (1 + w)) * hRw
      rw [e]
      nlinarith
    exact pos_of_mul_pos_right key hRpos.le

/-- The bracket vanishes at `z = 1` (`a = 1`). -/
theorem nest_bracket_one :
    1 - (1 : ℝ) * exp (1 - 1) + (1 - (1 : ℝ) ^ 2) * (exp (1 - 1) + exp (2 * (1 - 1))) = 0 := by
  simp

/-- "Zero only at `z = 1`", on the half-line `z ≤ 1`. -/
theorem nest_bracket_eq_zero_iff (z : ℝ) (hz : z ≤ 1) :
    1 - z * exp (z - 1) + (1 - z ^ 2) * (exp (z - 1) + exp (2 * (z - 1))) = 0 ↔ z = 1 := by
  constructor
  · intro h
    by_contra hne
    have := nest_bracket_pos z (lt_of_le_of_ne hz hne)
    linarith
  · rintro rfl
    exact nest_bracket_one

/-- Global positivity of the angular curvature at `t = 0`: `L f_0(θ) > 0` whenever `cos θ ≠ 1`. -/
theorem nest_L0_pos (θ : ℝ) (hθ : cos θ ≠ 1) : 0 < Lop (fNest 0) θ := by
  rw [nest_L]
  have hb := nest_bracket_pos (cos θ) (lt_of_le_of_ne (Real.cos_le_one θ) hθ)
  have hf : 0 < fNest 0 θ := exp_pos _
  simp only [add_zero, one_mul, one_pow]
  exact mul_pos hf hb

/-- `L f_0(θ) = 0` when `cos θ = 1`. -/
theorem nest_L0_zero (θ : ℝ) (hθ : cos θ = 1) : Lop (fNest 0) θ = 0 := by
  rw [nest_L, hθ]
  simp

/-! ### Scales and the coefficients of eq. (20) for the composite target -/

theorem sigma_nest : sigma 1 (exp 1) (3 * exp 1) = 1 := by
  have h : (2 * ((1 : ℕ) : ℝ) + 1) * exp 1 / (3 * exp 1) = 1 := by
    have := (exp_pos 1).ne'
    push_cast
    field_simp
    norm_num
  rw [sigma, h, Real.one_rpow]

theorem alpha_nest : alpha 1 (exp 1) (3 * exp 1) = exp 1 / 4 := by
  rw [alpha, sigma_nest]
  push_cast
  ring

/-- `p = 2`: `α² σ = e²/16`. -/
theorem nest_coeff_p2 :
    alpha 1 (exp 1) (3 * exp 1) ^ 2 * sigma 1 (exp 1) (3 * exp 1) = exp 1 ^ 2 / 16 := by
  rw [alpha_nest, sigma_nest]; ring

/-- `p = 3`: `α³ σ = e³/64`. -/
theorem nest_coeff_p3 :
    alpha 1 (exp 1) (3 * exp 1) ^ 3 * sigma 1 (exp 1) (3 * exp 1) = exp 1 ^ 3 / 64 := by
  rw [alpha_nest, sigma_nest]; ring

/-- `p = 3/2`: `α^{3/2} σ = e^{3/2}/8` (real powers). -/
theorem nest_coeff_p32 :
    alpha 1 (exp 1) (3 * exp 1) ^ (3 / 2 : ℝ) * sigma 1 (exp 1) (3 * exp 1)
      = exp 1 ^ (3 / 2 : ℝ) / 8 := by
  have h4 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [alpha_nest, sigma_nest, Real.div_rpow (exp_pos 1).le (by norm_num), h4, mul_one]

/-- Exponents of eq. (20): `ν = p + (2p+1)/(2m)` with `m = 1`. -/
theorem nest_exponent_p2 : lawExponent 1 2 = 9 / 2 := by rw [lawExponent]; norm_num
theorem nest_exponent_p3 : lawExponent 1 3 = 13 / 2 := by rw [lawExponent]; norm_num
theorem nest_exponent_p32 : lawExponent 1 (3 / 2) = 7 / 2 := by rw [lawExponent]; norm_num

/-! ## Contact expansions with a nonzero remainder (Table 3 rows 1 and 3) -/

/-- Row 1 contact data `(m, κ, λ) = (1, 1, 1)`: `x² e^x - t = -t + x² + r`, `r = x²(e^x - 1)`. -/
theorem table3_row1_contact : ContactExpansion (fun t x => x ^ 2 * exp x - t) 1 1 1 := by
  intro η hη
  refine ⟨min 1 (η / 2), lt_min one_pos (by positivity), fun t x ht _ hx => ?_⟩
  have hx1 : |x| ≤ 1 := (hx.trans_le (min_le_left _ _)).le
  have hx2 : |x| < η / 2 := hx.trans_le (min_le_right _ _)
  have he := Real.abs_exp_sub_one_le hx1
  have h : x ^ 2 * exp x - t - (-1 * t + 1 * x ^ (2 * 1)) = x ^ 2 * (exp x - 1) := by ring
  rw [h, abs_mul, abs_pow]
  have h5 : |x| ^ 2 * |exp x - 1| ≤ |x| ^ 2 * η :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h6 := mul_nonneg hη.le ht
  simp only [mul_one]
  linarith

/-- Explicit bound for the row 3 remainder: `|cosh x - 1 - x²/2 - x⁴/24| ≤ x⁶` for `|x| ≤ 1`. -/
theorem cosh_remainder_bound {x : ℝ} (hx : |x| ≤ 1) :
    |cosh x - 1 - x ^ 2 / 2 - x ^ 4 / 24| ≤ x ^ 6 := by
  have h1 := Real.exp_bound hx (n := 6) (by norm_num)
  have h2 := Real.exp_bound (x := -x) (by rwa [abs_neg]) (n := 6) (by norm_num)
  have h6 : |x| ^ 6 = x ^ 6 := by rw [← abs_pow]; exact abs_of_nonneg (by positivity)
  rw [abs_neg, h6] at h2
  rw [h6] at h1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1 h2
  norm_num at h1 h2
  rw [abs_le] at h1 h2 ⊢
  rw [Real.cosh_eq]
  have h0 : 0 ≤ x ^ 6 := by positivity
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- Row 3 contact data `(m, κ, λ) = (2, 1, 1/24)`:
`cosh x - 1 - x²/2 - t = -t + x⁴/24 + r`, `|r| ≤ x⁶`. -/
theorem table3_row3_contact :
    ContactExpansion (fun t x => cosh x - 1 - x ^ 2 / 2 - t) 2 1 (1 / 24) := by
  intro η hη
  refine ⟨min 1 η, lt_min one_pos hη, fun t x ht _ hx => ?_⟩
  have hx1 : |x| ≤ 1 := (hx.trans_le (min_le_left _ _)).le
  have hx2 : |x| < η := hx.trans_le (min_le_right _ _)
  have hb := cosh_remainder_bound hx1
  have h : cosh x - 1 - x ^ 2 / 2 - t - (-1 * t + 1 / 24 * x ^ (2 * 2))
      = cosh x - 1 - x ^ 2 / 2 - x ^ 4 / 24 := by ring
  rw [h]
  have h4 : |x| ^ (2 * 2) = x ^ 4 := by
    rw [show 2 * 2 = 4 from rfl, ← abs_pow]; exact abs_of_nonneg (by positivity)
  rw [h4]
  have hx0 := abs_nonneg x
  have hsq : x ^ 2 ≤ η := by nlinarith [sq_abs x]
  have h7 : x ^ 6 ≤ η * x ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_right hsq (show 0 ≤ x ^ 4 by positivity)]
  have h8 := mul_nonneg hη.le ht
  linarith

/-! ## Composition rules for `L f = f'' + f` -/

/-- Product rule `L(uv) = v Lu + u Lv + 2u'v' - uv`.
"Twice differentiable" is formalized as: `u`, `v` differentiable on `ℝ` with differentiable
derivatives. -/
theorem Lop_mul (u v : ℝ → ℝ) (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u))
    (hv : Differentiable ℝ v) (hv' : Differentiable ℝ (deriv v)) (θ : ℝ) :
    Lop (fun x => u x * v x) θ
      = v θ * Lop u θ + u θ * Lop v θ + 2 * deriv u θ * deriv v θ - u θ * v θ := by
  have h1 : deriv (fun x => u x * v x) = fun x => deriv u x * v x + u x * deriv v x :=
    funext fun x => ((hu x).hasDerivAt.mul (hv x).hasDerivAt).deriv
  have h2 : HasDerivAt (fun x => deriv u x * v x + u x * deriv v x)
      (deriv (deriv u) θ * v θ + deriv u θ * deriv v θ
        + (deriv u θ * deriv v θ + u θ * deriv (deriv v) θ)) θ :=
    ((hu' θ).hasDerivAt.mul (hv θ).hasDerivAt).add ((hu θ).hasDerivAt.mul (hv' θ).hasDerivAt)
  rw [Lop, Lop, Lop, h1, h2.deriv]
  ring

/-- Chain rule `L(χ∘u) = χ'(u) Lu + χ''(u) (u')² + χ(u) - u χ'(u)`.
"Twice differentiable" is formalized as: `χ`, `u` differentiable on `ℝ` with differentiable
derivatives. -/
theorem Lop_comp (χ u : ℝ → ℝ) (hχ : Differentiable ℝ χ) (hχ' : Differentiable ℝ (deriv χ))
    (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u)) (θ : ℝ) :
    Lop (fun x => χ (u x)) θ
      = deriv χ (u θ) * Lop u θ + deriv (deriv χ) (u θ) * deriv u θ ^ 2 + χ (u θ)
        - u θ * deriv χ (u θ) := by
  have h1 : deriv (fun x => χ (u x)) = fun x => deriv χ (u x) * deriv u x :=
    funext fun x => ((hχ (u x)).hasDerivAt.comp x (hu x).hasDerivAt).deriv
  have h2 : HasDerivAt (fun x => deriv χ (u x) * deriv u x)
      (deriv (deriv χ) (u θ) * deriv u θ * deriv u θ + deriv χ (u θ) * deriv (deriv u) θ) θ :=
    ((hχ' (u θ)).hasDerivAt.comp θ (hu θ).hasDerivAt).mul (hu' θ).hasDerivAt
  rw [Lop, Lop, h1, h2.deriv]
  ring

/-! ## Contact data of the composite target: `L f_t = -e t + 3e θ² + o(t + θ²)` -/

/-- `L f_t(θ)` as a function of `(t, u)` with `u = 1 - cos θ`. -/
noncomputable def nestPsi (p : ℝ × ℝ) : ℝ :=
  exp ((1 + p.1) * exp ((1 - p.2) - 1)) * nestBracket (1 + p.1) (1 - p.2)

theorem nest_L_eq_psi (t θ : ℝ) : Lop (fNest t) θ = nestPsi (t, 1 - cos θ) := by
  rw [nest_L_eq_bracket, nestPsi, fNest]
  simp

theorem nestPsi_differentiable : Differentiable ℝ nestPsi := by
  unfold nestPsi nestBracket
  fun_prop

theorem nestPsi_partial_t : HasDerivAt (fun s : ℝ => nestPsi (s, 0)) (-exp 1) 0 := by
  have e : (fun s : ℝ => nestPsi (s, 0)) = fun s => -(s * exp (1 + s)) := by
    funext s
    simp only [nestPsi, nestBracket]
    simp
    ring_nf
  rw [e]
  have := ((hasDerivAt_id' (0 : ℝ)).mul ((hasDerivAt_id' (0 : ℝ)).const_add 1).exp).neg
  convert this using 1
  simp

theorem nestPsi_partial_u : HasDerivAt (fun u : ℝ => nestPsi (0, u)) (6 * exp 1) 0 := by
  have e : (fun u : ℝ => nestPsi (0, u)) = fun u => exp (exp (-u))
      * (1 - (1 - u) * exp (-u) + (1 - (1 - u) ^ 2) * (exp (-u) + exp (2 * (-u)))) := by
    funext u
    simp only [nestPsi, nestBracket]
    rw [show (1 : ℝ) - u - 1 = -u by ring]
    ring_nf
  rw [e]
  have hE : HasDerivAt (fun u : ℝ => exp (-u)) (exp (-0) * -1) 0 :=
    (hasDerivAt_id' (0 : ℝ)).neg.exp
  have hE2 : HasDerivAt (fun u : ℝ => exp (2 * (-u))) (exp (2 * (-0)) * (2 * -1)) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).neg.const_mul 2).exp
  have hg := hE.exp
  have hb := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
    (((hasDerivAt_id' (0 : ℝ)).const_sub 1).mul hE)).add
    (((((hasDerivAt_id' (0 : ℝ)).const_sub 1).pow 2).const_sub 1).mul (hE.add hE2))
  have := hg.mul hb
  convert this using 1
  simp
  ring

/-- The differential of `nestPsi` at the origin is `(t, u) ↦ -e t + 6e u`. -/
theorem nestPsi_hasFDerivAt : ∃ L : ℝ × ℝ →L[ℝ] ℝ,
    HasFDerivAt nestPsi L ((0 : ℝ), (0 : ℝ)) ∧
      ∀ t u : ℝ, L (t, u) = -exp 1 * t + 6 * exp 1 * u := by
  have hF : HasFDerivAt nestPsi (fderiv ℝ nestPsi ((0 : ℝ), (0 : ℝ))) ((0 : ℝ), (0 : ℝ)) :=
    (nestPsi_differentiable _).hasFDerivAt
  refine ⟨_, hF, ?_⟩
  generalize fderiv ℝ nestPsi ((0 : ℝ), (0 : ℝ)) = L at hF
  have hL1 : L ((1 : ℝ), (0 : ℝ)) = -exp 1 := by
    have hc : HasDerivAt (fun s : ℝ => (s, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) 0 :=
      (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have h : HasDerivAt (fun s : ℝ => nestPsi (s, 0)) (L ((1 : ℝ), (0 : ℝ))) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun s : ℝ => (s, (0 : ℝ))) hF hc
    exact h.unique nestPsi_partial_t
  have hL2 : L ((0 : ℝ), (1 : ℝ)) = 6 * exp 1 := by
    have hc : HasDerivAt (fun s : ℝ => ((0 : ℝ), s)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id' (0 : ℝ))
    have h : HasDerivAt (fun s : ℝ => nestPsi (0, s)) (L ((0 : ℝ), (1 : ℝ))) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun s : ℝ => ((0 : ℝ), s)) hF hc
    exact h.unique nestPsi_partial_u
  intro t u
  have e : ((t, u) : ℝ × ℝ) = t • ((1 : ℝ), (0 : ℝ)) + u • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [e, map_add, map_smul, map_smul, hL1, hL2]
  simp only [smul_eq_mul]
  ring

/-- First-order expansion of `nestPsi` at the origin, in `ε`-form. -/
theorem nestPsi_expansion {c : ℝ} (hc : 0 < c) : ∃ ε > 0, ∀ t u : ℝ, |t| < ε → |u| < ε →
    |nestPsi (t, u) - (-exp 1 * t + 6 * exp 1 * u)| ≤ c * (|t| + |u|) := by
  obtain ⟨L, hF, hL⟩ := nestPsi_hasFDerivAt
  have h0 : nestPsi ((0 : ℝ), (0 : ℝ)) = 0 := by simp [nestPsi, nestBracket]
  have hlo := hasFDerivAt_iff_isLittleO_nhds_zero.1 hF
  have hev := hlo.def hc
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  refine ⟨ε, hε, fun t u ht hu => ?_⟩
  have hn : ‖((t, u) : ℝ × ℝ)‖ = max |t| |u| := by
    rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs]
  have hb := hball (y := ((t, u) : ℝ × ℝ)) (by rw [dist_zero_right, hn]; exact max_lt ht hu)
  have e1 : ((0 : ℝ), (0 : ℝ)) + ((t, u) : ℝ × ℝ) = (t, u) := by simp
  rw [e1, h0, hL, Real.norm_eq_abs, sub_zero, hn] at hb
  have h1 : max |t| |u| ≤ |t| + |u| :=
    max_le (by linarith [abs_nonneg u]) (by linarith [abs_nonneg t])
  exact hb.trans (mul_le_mul_of_nonneg_left h1 hc.le)

/-- Contact data of the composite target: `m = 1`, `κ = e`, `λ = 3e`, i.e.
`L f_t(θ) = -e t + 3e θ² + o(t + θ²)` uniformly in the sense of hypothesis (4). -/
theorem nest_contact :
    ContactExpansion (fun t θ => Lop (fNest t) θ) 1 (exp 1) (3 * exp 1) := by
  intro η hη
  obtain ⟨ε, hε, hexp⟩ := nestPsi_expansion (half_pos hη)
  have he := exp_pos 1
  refine ⟨min (min 1 ε) (η / exp 1), by positivity, fun t θ ht htd hθ => ?_⟩
  have hθ1 : |θ| < 1 := hθ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hθε : |θ| < ε := hθ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have htε : t < ε := htd.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hθη : |θ| < η / exp 1 := hθ.trans_le (min_le_right _ _)
  have hθη' : |θ| * exp 1 < η := (lt_div_iff₀ he).1 hθη
  have ha0 := abs_nonneg θ
  have hsq := sq_abs θ
  have hθ2 : θ ^ 2 ≤ |θ| := by nlinarith
  have hc := Real.cos_bound (x := θ) hθ1.le
  have h4 : |θ| ^ 4 = θ ^ 4 := by rw [← abs_pow]; exact abs_of_nonneg (by positivity)
  rw [h4, abs_le] at hc
  have hu0 : 0 ≤ 1 - cos θ := by linarith [Real.cos_le_one θ]
  have hu1 : 1 - cos θ ≤ θ ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have hb := hexp t (1 - cos θ) (by rwa [abs_of_nonneg ht])
    (by rw [abs_of_nonneg hu0]; linarith)
  rw [abs_of_nonneg ht, abs_of_nonneg hu0, abs_le] at hb
  have A1 := mul_le_mul_of_nonneg_left hc.1 he.le
  have A2 := mul_le_mul_of_nonneg_left hc.2 he.le
  have h7 : exp 1 * θ ^ 2 ≤ η := by nlinarith
  have he4 : exp 1 * θ ^ 4 ≤ η * θ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right h7 (sq_nonneg θ)]
  have h8 := mul_nonneg hη.le ht
  have h9 := mul_nonneg hη.le (sq_nonneg θ)
  have h10 := mul_le_mul_of_nonneg_left hu1 (half_pos hη).le
  show |Lop (fNest t) θ - (-exp 1 * t + 3 * exp 1 * θ ^ (2 * 1))| ≤ η * (t + |θ| ^ (2 * 1))
  rw [nest_L_eq_psi]
  simp only [mul_one]
  rw [hsq, abs_le]
  generalize nestPsi (t, 1 - cos θ) = X at hb ⊢
  generalize cos θ = c at *
  generalize exp 1 = E at *
  constructor <;> linarith

/-! ## Axiom audit -/

#print axioms table3_row1_curvature
#print axioms table3_row1_contact
#print axioms table3_row1_pos
#print axioms table3_row1_zero
#print axioms table3_row1_coeff
#print axioms table3_row1_exponent
#print axioms table3_row2_curvature
#print axioms table3_row2_contact
#print axioms table3_row2_pos
#print axioms table3_row2_zero
#print axioms table3_row2_coeff
#print axioms table3_row2_exponent
#print axioms table3_row3_curvature
#print axioms table3_row3_contact
#print axioms table3_row3_pos
#print axioms table3_row3_zero
#print axioms table3_row3_coeff
#print axioms table3_row3_exponent
#print axioms nest_L
#print axioms nest_bracket_pos
#print axioms nest_bracket_one
#print axioms nest_bracket_eq_zero_iff
#print axioms nest_L0_pos
#print axioms nest_L0_zero
#print axioms nest_contact
#print axioms sigma_nest
#print axioms alpha_nest
#print axioms nest_coeff_p2
#print axioms nest_coeff_p3
#print axioms nest_coeff_p32
#print axioms nest_exponent_p2
#print axioms nest_exponent_p3
#print axioms nest_exponent_p32
#print axioms Lop_mul
#print axioms Lop_comp

end PredictConvexFitLoss
