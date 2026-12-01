/-
Closed forms in Theorem 1 (squared loss).

* `b2 m = ((2m+3)/3)^(1/(2m))` is the root b_{m,2} of eq. (7) for p = 2
  (`b2_mem`, `b2_balance`, `balance_two_eq_zero_iff`).
* `modelLoss_one_two` : E_{1,2} = (1280/5103) sqrt(5/3).
* scales of eq. (5): `sigma`, `alpha`; `coeff_ninehalf` : alpha^2 sigma E_{1,2} =
  (80 sqrt 5 / 567) kappa^(9/2) / lambda^(5/2), the coefficient of eq. (10).
* `scale_product` : r_t d_t^2 = alpha^2 sigma t^(2 + 5/(2m)), the exponent of eq. (9).
-/
import PredictConvexFitLoss.Lemma1

open MeasureTheory Set Filter Topology
open scoped Real

namespace PredictConvexFitLoss

noncomputable section

/-! ## Scales of eq. (5) -/

/-- sigma of eq. (5). -/
def sigma (m : ℕ) (κ lam : ℝ) : ℝ := ((2 * (m : ℝ) + 1) * κ / lam) ^ (1 / (2 * (m : ℝ)))

/-- alpha of eq. (5). -/
def alpha (m : ℕ) (κ lam : ℝ) : ℝ := κ * sigma m κ lam ^ 2 / (2 * ((m : ℝ) + 1))

/-- r_t of eq. (5). -/
def rScale (m : ℕ) (κ lam t : ℝ) : ℝ := sigma m κ lam * t ^ (1 / (2 * (m : ℝ)))

/-- d_t of eq. (5). -/
def dScale (m : ℕ) (κ lam t : ℝ) : ℝ := alpha m κ lam * t ^ (1 + 1 / (m : ℝ))

/-- r_t d_t^2 = alpha^2 sigma t^(2 + 5/(2m)): the power of t in eq. (9). -/
theorem scale_product (m : ℕ) (hm : 1 ≤ m) (κ lam t : ℝ) (ht : 0 < t) :
    rScale m κ lam t * dScale m κ lam t ^ 2
      = alpha m κ lam ^ 2 * sigma m κ lam * t ^ (2 + 5 / (2 * (m : ℝ))) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  unfold rScale dScale
  have h1 : (t ^ (1 + 1 / (m : ℝ))) ^ 2 = t ^ (2 * (1 + 1 / (m : ℝ))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; congr 1; push_cast; ring
  have h2 : t ^ (1 / (2 * (m : ℝ))) * t ^ (2 * (1 + 1 / (m : ℝ))) = t ^ (2 + 5 / (2 * (m : ℝ))) := by
    rw [← Real.rpow_add ht]; congr 1; field_simp; ring
  rw [mul_pow, h1]
  calc sigma m κ lam * t ^ (1 / (2 * (m : ℝ))) * (alpha m κ lam ^ 2 * t ^ (2 * (1 + 1 / (m : ℝ))))
      = alpha m κ lam ^ 2 * sigma m κ lam
          * (t ^ (1 / (2 * (m : ℝ))) * t ^ (2 * (1 + 1 / (m : ℝ)))) := by ring
    _ = _ := by rw [h2]

/-- Exponent `ν = p + (2p+1)/(2m)` of the `L^p` law, eq. (12) (`p = 2` gives `2 + 5/(2m)`,
eq. (9)). -/
def lawExponent (m : ℕ) (p : ℝ) : ℝ := p + (2 * p + 1) / (2 * (m : ℝ))

/-- The expansion in hypothesis (4) of the paper:
`q_t(x) = -κ t + λ x^{2m} + r_q(t,x)` with the uniform remainder condition
`r_q = o(t + |x|^{2m})`: for every `η > 0` there is `δ > 0` with
`|r_q(t,x)| ≤ η (t + |x|^{2m})` whenever `0 ≤ t < δ` and `|x| < δ`. -/
def ContactExpansion (q : ℝ → ℝ → ℝ) (m : ℕ) (κ lam : ℝ) : Prop :=
  ∀ η > 0, ∃ δ > 0, ∀ t x : ℝ, 0 ≤ t → t < δ → |x| < δ →
    |q t x - (-κ * t + lam * x ^ (2 * m))| ≤ η * (t + |x| ^ (2 * m))

/-! ## The balance root for p = 2 -/

/-- b_{m,2} = ((2m+3)/3)^(1/(2m)). -/
def b2 (m : ℕ) : ℝ := ((2 * (m : ℝ) + 3) / 3) ^ (1 / (2 * (m : ℝ)))

lemma b2_pow {m : ℕ} (hm : 1 ≤ m) : b2 m ^ (2 * m) = (2 * (m : ℝ) + 3) / 3 := by
  unfold b2
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  have : 1 / (2 * (m : ℝ)) * ((2 * m : ℕ) : ℝ) = 1 := by
    push_cast; field_simp
  rw [this, Real.rpow_one]

theorem b2_mem (m : ℕ) (hm : 1 ≤ m) : b2 m ∈ Ioo 1 (bMax m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  constructor
  · unfold b2
    exact Real.one_lt_rpow (by rw [lt_div_iff₀ (by norm_num)]; linarith) (by positivity)
  · unfold b2 bMax
    apply Real.rpow_lt_rpow (by positivity) _ (by positivity)
    rw [div_lt_iff₀ (by norm_num)]; linarith

/-- For p = 2 the left side of (7) is an explicit polynomial in b. -/
lemma balance_two (m : ℕ) (b : ℝ) :
    balance m 2 b = b * psi m b - b ^ (2 * m + 3) / (2 * m + 3) + (m + 1) * b ^ 3 / 3 := by
  unfold balance
  simp_rw [Sp_two]
  have h1 : IntervalIntegrable (fun _ : ℝ => psi m b) volume 0 b := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun z : ℝ => psi m z) volume 0 b :=
    (continuous_psi m).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const]
  have h3 : ∫ z in (0:ℝ)..b, psi m z = b ^ (2 * m + 3) / (2 * m + 3) - (m + 1) * b ^ 3 / 3 := by
    unfold psi
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      integral_pow, integral_pow]
    have z1 : (0:ℝ) ^ (2 * m + 2 + 1) = 0 := zero_pow (by omega)
    have z2 : (0:ℝ) ^ (2 + 1) = 0 := by norm_num
    rw [z1, z2]
    push_cast; ring
  rw [h3]; simp only [sub_zero, smul_eq_mul]; ring

/-- **Theorem 1, closed form.** b_{m,2} = ((2m+3)/3)^(1/(2m)) solves (7) for p = 2. -/
theorem b2_balance (m : ℕ) (hm : 1 ≤ m) : balance m 2 (b2 m) = 0 := by
  rw [balance_two, psi_factor]
  have h := b2_pow hm
  have e1 : b2 m ^ (2 * m + 3) = b2 m ^ 3 * b2 m ^ (2 * m) := by ring
  rw [e1, h]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  field_simp
  ring

/-- b_{m,2} is THE root of (7) in its interval for p = 2. -/
theorem balance_two_eq_zero_iff (m : ℕ) (hm : 1 ≤ m) (b : ℝ) (hb : b ∈ Ioo 1 (bMax m)) :
    balance m 2 b = 0 ↔ b = b2 m := by
  constructor
  · intro h
    exact (balance_existsUnique m hm 2 (by norm_num)).unique ⟨hb, h⟩ ⟨b2_mem m hm, b2_balance m hm⟩
  · rintro rfl; exact b2_balance m hm

/-! ## E_{1,2} -/

lemma b2_one_sq : b2 1 ^ 2 = 5 / 3 := by
  have := b2_pow (m := 1) le_rfl
  norm_num at this
  exact this

lemma b2_one : b2 1 = Real.sqrt (5 / 3) := by
  have h0 : 0 ≤ b2 1 := by linarith [(b2_mem 1 le_rfl).1]
  rw [← Real.sqrt_sq h0, b2_one_sq]

/-- **Theorem 1, closed form.** E_{1,2} = (1280/5103) sqrt(5/3). -/
theorem modelLoss_one_two : modelLoss 1 2 (b2 1) = 1280 / 5103 * Real.sqrt (5 / 3) := by
  rw [← b2_one]
  set b := b2 1 with hb
  have hb2 : b ^ 2 = 5 / 3 := b2_one_sq
  have hpsi : psi 1 b = -5 / 9 := by
    unfold psi
    have : b ^ (2 * 1 + 2) = (b ^ 2) ^ 2 := by ring
    rw [this, hb2]; norm_num
  unfold modelLoss
  have hint : ∀ z : ℝ, |psi 1 b - psi 1 z| ^ (2 : ℝ)
      = z ^ 8 - 4 * z ^ 6 + 46 / 9 * z ^ 4 - 20 / 9 * z ^ 2 + 25 / 81 := by
    intro z
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, hpsi]
    unfold psi; norm_num; ring
  simp_rw [hint]
  set F : ℝ → ℝ := fun z => z ^ 9 / 9 - 4 * z ^ 7 / 7 + 46 * z ^ 5 / 45 - 20 * z ^ 3 / 27
    + 25 * z / 81 with hF
  have hderiv : ∀ z ∈ uIcc (-b) b, HasDerivAt F
      (z ^ 8 - 4 * z ^ 6 + 46 / 9 * z ^ 4 - 20 / 9 * z ^ 2 + 25 / 81) z := by
    intro z _
    have h := ((((hasDerivAt_pow 9 z).div_const 9).sub
      (((hasDerivAt_pow 7 z).const_mul 4).div_const 7)).add
      (((hasDerivAt_pow 5 z).const_mul 46).div_const 45)).sub
      (((hasDerivAt_pow 3 z).const_mul 20).div_const 27)
    have h' := h.add (((hasDerivAt_id z).const_mul 25).div_const 81)
    convert h' using 1
    · norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [hF]
  have h3 : b ^ 3 = 5 / 3 * b := by rw [show b ^ 3 = b ^ 2 * b by ring, hb2]
  have h5 : b ^ 5 = 25 / 9 * b := by rw [show b ^ 5 = (b ^ 2) ^ 2 * b by ring, hb2]; ring
  have h7 : b ^ 7 = 125 / 27 * b := by rw [show b ^ 7 = (b ^ 2) ^ 3 * b by ring, hb2]; ring
  have h9 : b ^ 9 = 625 / 81 * b := by rw [show b ^ 9 = (b ^ 2) ^ 4 * b by ring, hb2]; ring
  have e3 : (-b) ^ 3 = -b ^ 3 := by ring
  have e5 : (-b) ^ 5 = -b ^ 5 := by ring
  have e7 : (-b) ^ 7 = -b ^ 7 := by ring
  have e9 : (-b) ^ 9 = -b ^ 9 := by ring
  rw [e3, e5, e7, e9, h3, h5, h7, h9]
  ring

/-! ## The coefficient of eq. (10) -/

lemma rpow_nine_half {κ : ℝ} (hκ : 0 ≤ κ) : κ ^ (9 / 2 : ℝ) = Real.sqrt κ ^ 9 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hκ]; norm_num

lemma rpow_five_half {κ : ℝ} (hκ : 0 ≤ κ) : κ ^ (5 / 2 : ℝ) = Real.sqrt κ ^ 5 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hκ]; norm_num

lemma sigma_one (κ lam : ℝ) : sigma 1 κ lam = Real.sqrt (3 * κ / lam) := by
  unfold sigma; rw [Real.sqrt_eq_rpow]; norm_num

/-- **Theorem 1, eq. (10).** With the scales of eq. (5) and E_{1,2} = (1280/5103) sqrt(5/3):
alpha^2 sigma E_{1,2} = (80 sqrt 5 / 567) kappa^(9/2) / lambda^(5/2). -/
theorem coeff_ninehalf (κ lam : ℝ) (hκ : 0 < κ) (hlam : 0 < lam) :
    alpha 1 κ lam ^ 2 * sigma 1 κ lam * modelLoss 1 2 (b2 1)
      = 80 * Real.sqrt 5 / 567 * (κ ^ (9 / 2 : ℝ) / lam ^ (5 / 2 : ℝ)) := by
  rw [modelLoss_one_two, rpow_nine_half hκ.le, rpow_five_half hlam.le]
  unfold alpha
  rw [sigma_one]
  have hq : (0 : ℝ) ≤ 3 * κ / lam := by positivity
  have hs2 : Real.sqrt (3 * κ / lam) ^ 2 = 3 * κ / lam := Real.sq_sqrt hq
  have hprod : Real.sqrt (3 * κ / lam) * Real.sqrt (5 / 3)
      = Real.sqrt 5 * Real.sqrt κ / Real.sqrt lam := by
    rw [← Real.sqrt_mul hq, ← Real.sqrt_mul (by norm_num), ← Real.sqrt_div (by positivity)]
    congr 1; field_simp
  have hk : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
  have hl : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
  have hsl : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  rw [hs2]
  calc (κ * (3 * κ / lam) / (2 * ((1 : ℕ) + 1 : ℝ))) ^ 2 * Real.sqrt (3 * κ / lam)
        * (1280 / 5103 * Real.sqrt (5 / 3))
      = (κ * (3 * κ / lam) / 4) ^ 2 * (1280 / 5103)
        * (Real.sqrt (3 * κ / lam) * Real.sqrt (5 / 3)) := by norm_num; ring
    _ = (κ * (3 * κ / lam) / 4) ^ 2 * (1280 / 5103)
        * (Real.sqrt 5 * Real.sqrt κ / Real.sqrt lam) := by rw [hprod]
    _ = 80 * Real.sqrt 5 / 567 * (Real.sqrt κ ^ 9 / Real.sqrt lam ^ 5) := by
      nth_rewrite 1 [← hk]; nth_rewrite 2 [← hk]; nth_rewrite 1 [← hl]
      field_simp
      ring

end

end PredictConvexFitLoss

#print axioms PredictConvexFitLoss.scale_product
#print axioms PredictConvexFitLoss.b2_mem
#print axioms PredictConvexFitLoss.b2_balance
#print axioms PredictConvexFitLoss.balance_two_eq_zero_iff
#print axioms PredictConvexFitLoss.modelLoss_one_two
#print axioms PredictConvexFitLoss.coeff_ninehalf
