/-
Section 4.5, paragraph "An exact representation counterexample".

Target `f_t(θ) = 1 + (1+t) cos(2θ)/3`, fits `h = a + b cos 2θ` in the span of `1, cos 2θ`.
Feasibility class (smooth support functions): `h ≥ 0` and `L h := h'' + h ≥ 0` pointwise.
All derivatives are genuine `deriv (deriv ·)`; all integrals are interval integrals over `[-π, π]`.
-/
import Mathlib

namespace PredictConvexFitLoss

open Real

noncomputable section

/-- The target `f_t(θ) = 1 + (1+t) cos(2θ)/3`. -/
def fCex (t θ : ℝ) : ℝ := 1 + (1 + t) * Real.cos (2 * θ) / 3

/-- The two-parameter fit `h_{a,b}(θ) = a + b cos 2θ`. -/
def hCex (a b θ : ℝ) : ℝ := a + b * Real.cos (2 * θ)

/-- Pointwise (smooth) support-function feasibility: `h ≥ 0` and `L h = h'' + h ≥ 0`. -/
def Feasible (h : ℝ → ℝ) : Prop :=
  ∀ θ : ℝ, 0 ≤ h θ ∧ 0 ≤ deriv (deriv h) θ + h θ

/-- The paper's average loss `Q(a,b) = (a-1)^2 + (1/2) (b - (1+t)/3)^2`. -/
def QCex (t a b : ℝ) : ℝ := (a - 1) ^ 2 + 1 / 2 * (b - (1 + t) / 3) ^ 2

/-- `a_* = 1 + t/19`. -/
def aStar (t : ℝ) : ℝ := 1 + t / 19

/-- `b_* = 1/3 + t/57`. -/
def bStar (t : ℝ) : ℝ := 1 / 3 + t / 57

theorem fCex_eq_hCex (t : ℝ) : fCex t = hCex 1 ((1 + t) / 3) := by
  funext θ
  simp only [fCex, hCex]
  ring

/-! ### (a) The operator `L h = h'' + h` on the span of `1, cos 2θ` -/

theorem hasDerivAt_hCex (a b θ : ℝ) :
    HasDerivAt (hCex a b) (-(2 * b) * Real.sin (2 * θ)) θ := by
  have h := ((((hasDerivAt_id' θ).const_mul (2 : ℝ)).cos).const_mul b).const_add a
  convert h using 1
  ring

theorem deriv_hCex (a b : ℝ) :
    deriv (hCex a b) = fun θ => -(2 * b) * Real.sin (2 * θ) :=
  funext fun θ => (hasDerivAt_hCex a b θ).deriv

theorem deriv2_hCex (a b θ : ℝ) :
    deriv (deriv (hCex a b)) θ = -(4 * b) * Real.cos (2 * θ) := by
  rw [deriv_hCex]
  have h := (((hasDerivAt_id' θ).const_mul (2 : ℝ)).sin).const_mul (-(2 * b))
  have h' : HasDerivAt (fun θ : ℝ => -(2 * b) * Real.sin (2 * θ))
      (-(4 * b) * Real.cos (2 * θ)) θ := by
    convert h using 1
    ring
  exact h'.deriv

/-- (a) For `h = a + b cos 2θ`: `h'' + h = a - 3 b cos 2θ`. -/
theorem cex_L (a b θ : ℝ) :
    deriv (deriv (hCex a b)) θ + hCex a b θ = a - 3 * b * Real.cos (2 * θ) := by
  rw [deriv2_hCex]
  simp only [hCex]
  ring

/-- (a), fully unfolded form. -/
theorem cex_L' (a b θ : ℝ) :
    deriv (deriv fun θ => a + b * Real.cos (2 * θ)) θ + (a + b * Real.cos (2 * θ))
      = a - 3 * b * Real.cos (2 * θ) :=
  cex_L a b θ

/-! ### (b) Feasibility iff `a ≥ 3|b|` -/

/-- Algebraic core: `a - 3 b cos 2θ ≥ 0` for all `θ` iff `3|b| ≤ a`. -/
theorem cex_L_nonneg_iff_alg (a b : ℝ) :
    (∀ θ : ℝ, 0 ≤ a - 3 * b * Real.cos (2 * θ)) ↔ 3 * |b| ≤ a := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h (π / 2)
    rw [show (2 : ℝ) * 0 = 0 by ring, Real.cos_zero] at h0
    rw [show (2 : ℝ) * (π / 2) = π by ring, Real.cos_pi] at h1
    rcases abs_cases b with ⟨hb, _⟩ | ⟨hb, _⟩ <;> rw [hb] <;> linarith
  · intro h θ
    have hc : |b * Real.cos (2 * θ)| ≤ |b| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg b) (Real.abs_cos_le_one _)
    have := le_abs_self (b * Real.cos (2 * θ))
    linarith

/-- (b), `L`-only version with real derivatives: `h'' + h ≥ 0` everywhere iff `a ≥ 3|b|`. -/
theorem cex_L_nonneg_iff (a b : ℝ) :
    (∀ θ : ℝ, 0 ≤ deriv (deriv (hCex a b)) θ + hCex a b θ) ↔ 3 * |b| ≤ a := by
  simp only [cex_L]
  exact cex_L_nonneg_iff_alg a b

/-- `a ≥ 3|b|` already forces `h ≥ 0`. -/
theorem cex_nonneg_of_le (a b : ℝ) (hab : 3 * |b| ≤ a) (θ : ℝ) : 0 ≤ hCex a b θ := by
  have hc : |b * Real.cos (2 * θ)| ≤ |b| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg b) (Real.abs_cos_le_one _)
  have := neg_abs_le (b * Real.cos (2 * θ))
  have := abs_nonneg b
  simp only [hCex]
  linarith

/-- (b) `h = a + b cos 2θ` is feasible (`h ≥ 0` and `h'' + h ≥ 0` everywhere) iff `a ≥ 3|b|`. -/
theorem cex_feasible_iff (a b : ℝ) : Feasible (hCex a b) ↔ 3 * |b| ≤ a := by
  constructor
  · intro h
    exact (cex_L_nonneg_iff a b).1 fun θ => (h θ).2
  · intro h θ
    exact ⟨cex_nonneg_of_le a b h θ, (cex_L_nonneg_iff a b).2 h θ⟩

/-! ### (c) Integrated loss `= 2π Q(a,b)` -/

theorem integral_sq_const_add_cos (A B : ℝ) :
    ∫ θ in (-π)..π, (A + B * Real.cos (2 * θ)) ^ 2 = 2 * π * (A ^ 2 + 1 / 2 * B ^ 2) := by
  have hd : ∀ x ∈ Set.uIcc (-π) π,
      HasDerivAt (fun θ : ℝ => A ^ 2 * θ + A * B * Real.sin (2 * θ)
        + B ^ 2 * (θ / 2 + Real.sin (4 * θ) / 8)) ((A + B * Real.cos (2 * x)) ^ 2) x := by
    intro x _
    have h2 : HasDerivAt (fun θ : ℝ => Real.sin (2 * θ)) (Real.cos (2 * x) * (2 * 1)) x :=
      ((hasDerivAt_id' x).const_mul (2 : ℝ)).sin
    have h4 : HasDerivAt (fun θ : ℝ => Real.sin (4 * θ)) (Real.cos (4 * x) * (4 * 1)) x :=
      ((hasDerivAt_id' x).const_mul (4 : ℝ)).sin
    have h := (((hasDerivAt_id' x).const_mul (A ^ 2)).add (h2.const_mul (A * B))).add
      ((((hasDerivAt_id' x).div_const 2).add (h4.div_const 8)).const_mul (B ^ 2))
    have hc : Real.cos (4 * x) = 2 * Real.cos (2 * x) ^ 2 - 1 := by
      rw [show 4 * x = 2 * (2 * x) by ring, Real.cos_two_mul]
    convert h using 1
    rw [hc]
    ring
  have hint : IntervalIntegrable (fun x : ℝ => (A + B * Real.cos (2 * x)) ^ 2)
      MeasureTheory.volume (-π) π :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have s4 : Real.sin (4 * π) = 0 := by simpa using Real.sin_nat_mul_pi 4
  have s2' : Real.sin (2 * -π) = 0 := by
    rw [show 2 * -π = -(2 * π) by ring, Real.sin_neg, Real.sin_two_pi, neg_zero]
  have s4' : Real.sin (4 * -π) = 0 := by
    rw [show 4 * -π = -(4 * π) by ring, Real.sin_neg, s4, neg_zero]
  simp only [Real.sin_two_pi, s4, s2', s4']
  ring

/-- (c) Integrated squared loss over `[-π, π]` equals `2π Q(a,b)`. -/
theorem cex_loss (a b t : ℝ) :
    ∫ θ in (-π)..π, (hCex a b θ - fCex t θ) ^ 2 = 2 * π * QCex t a b := by
  have h := integral_sq_const_add_cos (a - 1) (b - (1 + t) / 3)
  have e : ∀ θ : ℝ, (hCex a b θ - fCex t θ) ^ 2
      = ((a - 1) + (b - (1 + t) / 3) * Real.cos (2 * θ)) ^ 2 := by
    intro θ
    simp only [hCex, fCex]
    ring
  simp only [e]
  rw [h]
  rfl

/-- (c), fully unfolded form. -/
theorem cex_loss' (a b t : ℝ) :
    ∫ θ in (-π)..π, (a + b * Real.cos (2 * θ) - (1 + (1 + t) * Real.cos (2 * θ) / 3)) ^ 2
      = 2 * π * ((a - 1) ^ 2 + 1 / 2 * (b - (1 + t) / 3) ^ 2) :=
  cex_loss a b t

/-! ### (d) The displayed identity and its nonnegativity -/

/-- (d) `Q(a,b) - Q(a_*,b_*) = (a-a_*)^2 + (1/2)(b-b_*)^2 + (2t/19)(a-3b)`. -/
theorem cex_Q_identity (t a b : ℝ) :
    QCex t a b - QCex t (aStar t) (bStar t)
      = (a - aStar t) ^ 2 + 1 / 2 * (b - bStar t) ^ 2 + 2 * t / 19 * (a - 3 * b) := by
  simp only [QCex, aStar, bStar]
  ring

/-- `Q(a_*,b_*) = t^2/19`. -/
theorem cex_Q_star (t : ℝ) : QCex t (aStar t) (bStar t) = t ^ 2 / 19 := by
  simp only [QCex, aStar, bStar]
  ring

/-- (d) Nonnegativity of the displayed expression on the feasible set, for `t ≥ 0`. -/
theorem cex_Q_identity_nonneg (t a b : ℝ) (ht : 0 ≤ t) (hab : 3 * |b| ≤ a) :
    0 ≤ (a - aStar t) ^ 2 + 1 / 2 * (b - bStar t) ^ 2 + 2 * t / 19 * (a - 3 * b) := by
  have h1 : 0 ≤ a - 3 * b := by
    have := le_abs_self b
    linarith
  have h2 : 0 ≤ 2 * t / 19 * (a - 3 * b) := mul_nonneg (by positivity) h1
  positivity

/-- (d) `Q(a,b) ≥ Q(a_*,b_*)` on the feasible set, for `t ≥ 0`. -/
theorem cex_Q_min (t a b : ℝ) (ht : 0 ≤ t) (hab : 3 * |b| ≤ a) :
    QCex t (aStar t) (bStar t) ≤ QCex t a b := by
  have h := cex_Q_identity t a b
  have h' := cex_Q_identity_nonneg t a b ht hab
  linarith

/-! ### (e) Exact restricted loss `2π t²/19` -/

/-- `(a_*, b_*)` satisfies `3|b_*| ≤ a_*` (with equality) for `t ≥ 0`. -/
theorem cex_star_le (t : ℝ) (ht : 0 ≤ t) : 3 * |bStar t| ≤ aStar t := by
  have hb : 0 ≤ bStar t := by
    simp only [bStar]
    positivity
  rw [abs_of_nonneg hb]
  simp only [aStar, bStar]
  linarith

/-- (e) `(a_*, b_*)` is feasible for `t ≥ 0`. -/
theorem cex_star_feasible (t : ℝ) (ht : 0 ≤ t) : Feasible (hCex (aStar t) (bStar t)) :=
  (cex_feasible_iff _ _).2 (cex_star_le t ht)

/-- (e) The integrated loss of `(a_*, b_*)` is `2π t²/19` (any real `t`). -/
theorem cex_star_loss (t : ℝ) :
    ∫ θ in (-π)..π, (hCex (aStar t) (bStar t) θ - fCex t θ) ^ 2 = 2 * π * t ^ 2 / 19 := by
  rw [cex_loss, cex_Q_star]
  ring

/-- (e) Every feasible `(a,b)` has integrated loss at least `2π t²/19` (`t ≥ 0`). -/
theorem cex_min (a b t : ℝ) (ht : 0 ≤ t) (hab : Feasible (hCex a b)) :
    2 * π * t ^ 2 / 19 ≤ ∫ θ in (-π)..π, (hCex a b θ - fCex t θ) ^ 2 := by
  rw [cex_loss]
  have h := cex_Q_min t a b ht ((cex_feasible_iff a b).1 hab)
  rw [cex_Q_star] at h
  have hπ : 0 ≤ 2 * π := by positivity
  have := mul_le_mul_of_nonneg_left h hπ
  linarith

/-- (e) The exact integrated error in the span of `1, cos 2θ` is `2π t²/19`: it is the least
element of the set of integrated losses over feasible `(a,b)` (`t ≥ 0`). -/
theorem cex_isLeast (t : ℝ) (ht : 0 ≤ t) :
    IsLeast {L : ℝ | ∃ a b : ℝ, Feasible (hCex a b) ∧
        L = ∫ θ in (-π)..π, (hCex a b θ - fCex t θ) ^ 2} (2 * π * t ^ 2 / 19) := by
  constructor
  · exact ⟨aStar t, bStar t, cex_star_feasible t ht, (cex_star_loss t).symm⟩
  · rintro L ⟨a, b, hab, rfl⟩
    exact cex_min a b t ht hab

/-- (e) Infimum form. -/
theorem cex_sInf (t : ℝ) (ht : 0 ≤ t) :
    sInf {L : ℝ | ∃ a b : ℝ, Feasible (hCex a b) ∧
        L = ∫ θ in (-π)..π, (hCex a b θ - fCex t θ) ^ 2} = 2 * π * t ^ 2 / 19 :=
  (cex_isLeast t ht).csInf_eq

/-! ### (f) Contact data of the full support class -/

/-- (f) `L f_t (θ) = f_t'' + f_t = 1 - (1+t) cos 2θ`. -/
theorem cex_Lf (t θ : ℝ) :
    deriv (deriv (fCex t)) θ + fCex t θ = 1 - (1 + t) * Real.cos (2 * θ) := by
  rw [fCex_eq_hCex, cex_L]
  ring

/-- Remainder bound behind the contact expansion; note that no smallness of `t` is needed. -/
theorem cex_remainder_bound (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t θ : ℝ, 0 ≤ t → |θ| < δ →
      |1 - (1 + t) * Real.cos (2 * θ) - (-(1 * t) + 2 * θ ^ 2)| ≤ η * (t + θ ^ 2) := by
  refine ⟨min (1 / 2) (η / 2), lt_min (by norm_num) (by positivity), ?_⟩
  intro t θ ht hθ
  have hδ1 : |θ| < 1 / 2 := lt_of_lt_of_le hθ (min_le_left _ _)
  have hδ2 : |θ| < η / 2 := lt_of_lt_of_le hθ (min_le_right _ _)
  have habs := abs_nonneg θ
  have hsq : θ ^ 2 ≤ η / 4 := by
    rw [← sq_abs θ]
    nlinarith
  have hθ2 : 0 ≤ θ ^ 2 := sq_nonneg θ
  have hx : |2 * θ| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hb := Real.cos_bound hx
  have h4 : |2 * θ| ^ 4 = 16 * (θ ^ 2) ^ 2 := by
    rw [← abs_pow, abs_of_nonneg (by positivity)]
    ring
  rw [h4] at hb
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  have hu1 : Real.cos (2 * θ) ≤ 1 := Real.cos_le_one _
  have hu2 := Real.one_sub_sq_div_two_le_cos (x := 2 * θ)
  -- products used below
  have p1 : (θ ^ 2) ^ 2 ≤ η / 4 * θ ^ 2 := by nlinarith
  have p2 : t * (1 - Real.cos (2 * θ)) ≤ t * (2 * θ ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith) ht
  have p3 : 0 ≤ t * (1 - Real.cos (2 * θ)) := mul_nonneg ht (by linarith)
  have p4 : t * θ ^ 2 ≤ t * (η / 4) := mul_le_mul_of_nonneg_left hsq ht
  have p5 : 0 ≤ η * θ ^ 2 := by positivity
  have p6 : 0 ≤ η * t := by positivity
  rw [abs_le]
  constructor <;> nlinarith

/-- (f) Contact expansion at `θ = 0` with `(κ, λ) = (1, 2)`:
`L f_t(θ) = -κ t + λ θ² + r(t,θ)`, where for every `η > 0` there is `δ > 0` with
`|r(t,θ)| ≤ η (t + θ²)` whenever `0 ≤ t` and `|θ| < δ`
(in particular whenever `0 ≤ t < δ` and `|θ| < δ`; smallness of `t` is not needed). -/
theorem cex_contact_zero (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t θ : ℝ, 0 ≤ t → |θ| < δ →
      |deriv (deriv (fCex t)) θ + fCex t θ - (-(1 * t) + 2 * θ ^ 2)| ≤ η * (t + θ ^ 2) := by
  obtain ⟨δ, hδ, h⟩ := cex_remainder_bound η hη
  refine ⟨δ, hδ, fun t θ ht hθ => ?_⟩
  rw [cex_Lf]
  exact h t θ ht hθ

/-- (f) The same contact expansion at the second contact `θ = π` (local variable `s = θ - π`). -/
theorem cex_contact_pi (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t s : ℝ, 0 ≤ t → |s| < δ →
      |deriv (deriv (fCex t)) (π + s) + fCex t (π + s) - (-(1 * t) + 2 * s ^ 2)|
        ≤ η * (t + s ^ 2) := by
  obtain ⟨δ, hδ, h⟩ := cex_remainder_bound η hη
  refine ⟨δ, hδ, fun t s ht hs => ?_⟩
  rw [cex_Lf]
  have hc : Real.cos (2 * (π + s)) = Real.cos (2 * s) := by
    rw [show 2 * (π + s) = 2 * s + 2 * π by ring, Real.cos_add_two_pi]
  rw [hc]
  exact h t s ht hs

/-- (f) `L f_t` vanishes at both contacts exactly at the threshold `t = 0`, and the contact value
is `-t` in general. -/
theorem cex_Lf_at_contacts (t : ℝ) :
    deriv (deriv (fCex t)) 0 + fCex t 0 = -t ∧
    deriv (deriv (fCex t)) π + fCex t π = -t := by
  refine ⟨?_, ?_⟩
  · rw [cex_Lf, show (2 : ℝ) * 0 = 0 by ring, Real.cos_zero]
    ring
  · rw [cex_Lf, Real.cos_two_pi]
    ring

/-- (f) Arithmetic of the leading constant: two contacts, each contributing
`(80√5/567) κ^{9/2} / λ^{5/2}` with `(κ, λ) = (1, 2)`, give `20√10/567`. -/
theorem cex_leading_constant :
    2 * (80 * Real.sqrt 5 / 567) * (1 : ℝ) ^ (9 / 2 : ℝ) / (2 : ℝ) ^ (5 / 2 : ℝ)
      = 20 * Real.sqrt 10 / 567 := by
  have h2 : (2 : ℝ) ^ (5 / 2 : ℝ) = 4 * Real.sqrt 2 := by
    rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.sqrt_eq_rpow, Real.rpow_two]
    norm_num
  have h10 : Real.sqrt 10 = Real.sqrt 5 * Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : (0 : ℝ) < 4 * Real.sqrt 2 := by positivity
  rw [h2, h10, Real.one_rpow, div_eq_iff hpos.ne']
  have : 20 * (Real.sqrt 5 * Real.sqrt 2) / 567 * (4 * Real.sqrt 2)
      = 80 * Real.sqrt 5 / 567 * (Real.sqrt 2 * Real.sqrt 2) := by ring
  rw [this, hs]
  ring

end

#print axioms cex_L
#print axioms cex_L_nonneg_iff
#print axioms cex_feasible_iff
#print axioms cex_loss
#print axioms cex_Q_identity
#print axioms cex_Q_identity_nonneg
#print axioms cex_star_feasible
#print axioms cex_star_loss
#print axioms cex_min
#print axioms cex_isLeast
#print axioms cex_sInf
#print axioms cex_Lf
#print axioms cex_contact_zero
#print axioms cex_contact_pi
#print axioms cex_Lf_at_contacts
#print axioms cex_leading_constant

end PredictConvexFitLoss
