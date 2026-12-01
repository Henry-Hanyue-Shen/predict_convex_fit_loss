/-
Section 4.1: analytic facts for the cost--emission target (eqs. (14)-(15)).

`C(P) = 25 + 2P + 0.008P² + |100 sin(0.042(10-P))|`,
`R(P) = 1e-4 (4.091 - 5.554P + 6.490P²) + 0.0002 e^{0.02857P}`, `f_ρ = C + ρ R`, `P ∈ [10,75]`.

The decimal values of `P_*`, `ρ_*`, `κ`, `λ` in eqs. (16)-(17) are numerical and not formalized.
Uniqueness of the contact and the resulting law are in `ValidationDeductions.lean`.
-/
import Mathlib

namespace PredictConvexFitLoss

open Real Set

noncomputable section

/-- Cost with valve-point effect, eq. (14). -/
def costChp (P : ℝ) : ℝ :=
  25 + 2 * P + 0.008 * P ^ 2 + |100 * Real.sin (0.042 * (10 - P))|

/-- Emission, eq. (14). -/
def emisChp (P : ℝ) : ℝ :=
  1e-4 * (4.091 - 5.554 * P + 6.490 * P ^ 2) + 0.0002 * Real.exp (0.02857 * P)

/-- Scalarized target `f_ρ = C + ρ R`, eq. (14). -/
def fChp (ρ P : ℝ) : ℝ := costChp P + ρ * emisChp P

/-- The abs-free (smooth on all of `ℝ`) expression that `f_ρ` equals on `[10,75]`. -/
def fChpSmooth (ρ P : ℝ) : ℝ :=
  25 + 2 * P + 0.008 * P ^ 2 + 100 * Real.sin (0.042 * (P - 10)) + ρ * emisChp P

/-- Curvature `q(P, ρ)` of eq. (15). -/
def qChp (P ρ : ℝ) : ℝ :=
  0.016 - 0.1764 * Real.sin (0.042 * (P - 10))
    + ρ * (0.001298 + 0.0002 * 0.02857 ^ 2 * Real.exp (0.02857 * P))

/-- Symbolic `κ(P) = ∂q/∂ρ`. -/
def kappaChp (P : ℝ) : ℝ := 0.001298 + 0.0002 * 0.02857 ^ 2 * Real.exp (0.02857 * P)

/-- Symbolic `∂²q/∂P²`. -/
def d2qChp (P ρ : ℝ) : ℝ :=
  100 * 0.042 ^ 4 * Real.sin (0.042 * (P - 10))
    + ρ * (0.0002 * 0.02857 ^ 4 * Real.exp (0.02857 * P))

/-- Symbolic `λ(P, ρ) = (1/2) ∂²q/∂P²`. -/
def lambdaChp (P ρ : ℝ) : ℝ := 1 / 2 * d2qChp P ρ

/-! ### (a) Range of the sine argument and removal of the absolute value -/

/-- (a) For `P ∈ [10,75]`: `0.042 (P - 10) ∈ [0, 2.73]`. -/
theorem chp_arg_range (P : ℝ) (hP : P ∈ Icc (10 : ℝ) 75) :
    0.042 * (P - 10) ∈ Icc (0 : ℝ) 2.73 := by
  obtain ⟨h1, h2⟩ := hP
  constructor <;> norm_num <;> linarith

/-- (a) `2.73 < π`, so `[0, 2.73] ⊂ [0, π)`. -/
theorem chp_range_lt_pi : (2.73 : ℝ) < π := by
  have := Real.pi_gt_d2
  norm_num at this ⊢
  linarith

theorem chp_Icc_subset : Icc (0 : ℝ) 2.73 ⊆ Ico 0 π :=
  fun _ hx => ⟨hx.1, lt_of_le_of_lt hx.2 chp_range_lt_pi⟩

/-- (a) The sine is nonnegative on the power interval. -/
theorem chp_sin_nonneg (P : ℝ) (hP : P ∈ Icc (10 : ℝ) 75) :
    0 ≤ Real.sin (0.042 * (P - 10)) := by
  have h := chp_Icc_subset (chp_arg_range P hP)
  exact Real.sin_nonneg_of_nonneg_of_le_pi h.1 h.2.le

/-- (a) On `[10,75]` the absolute sine equals `100 sin(0.042 (P - 10))`. -/
theorem chp_abs_sin (P : ℝ) (hP : P ∈ Icc (10 : ℝ) 75) :
    |100 * Real.sin (0.042 * (10 - P))| = 100 * Real.sin (0.042 * (P - 10)) := by
  have h := chp_sin_nonneg P hP
  rw [show (0.042 : ℝ) * (10 - P) = -(0.042 * (P - 10)) by ring, Real.sin_neg, mul_neg, abs_neg,
    abs_of_nonneg (by positivity)]

/-- (b) `f_ρ` agrees with the abs-free expression on `[10,75]`. -/
theorem fChp_eq_smooth (ρ P : ℝ) (hP : P ∈ Icc (10 : ℝ) 75) : fChp ρ P = fChpSmooth ρ P := by
  simp only [fChp, fChpSmooth, costChp, chp_abs_sin P hP]

/-! ### Derivative helpers -/

private theorem hasDerivAt_sq' (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
  simpa using hasDerivAt_pow 2 x

private theorem hasDerivAt_sin_lin (c d x : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sin (c * (x - d))) (c * Real.cos (c * (x - d))) x := by
  have h := (((hasDerivAt_id' x).sub_const d).const_mul c).sin
  convert h using 1
  ring

private theorem hasDerivAt_cos_lin (c d x : ℝ) :
    HasDerivAt (fun x : ℝ => Real.cos (c * (x - d))) (-(c * Real.sin (c * (x - d)))) x := by
  have h := (((hasDerivAt_id' x).sub_const d).const_mul c).cos
  convert h using 1
  ring

private theorem hasDerivAt_exp_lin (c x : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (c * x)) (c * Real.exp (c * x)) x := by
  have h := ((hasDerivAt_id' x).const_mul c).exp
  convert h using 1
  ring

/-! ### (b) Curvature formula, eq. (15) -/

/-- First derivative of the abs-free target. -/
def dfChpSmooth (ρ P : ℝ) : ℝ :=
  2 + 0.016 * P + 4.2 * Real.cos (0.042 * (P - 10))
    + ρ * (1e-4 * (-5.554 + 12.98 * P) + 0.0002 * 0.02857 * Real.exp (0.02857 * P))

theorem hasDerivAt_fChpSmooth (ρ P : ℝ) :
    HasDerivAt (fChpSmooth ρ) (dfChpSmooth ρ P) P := by
  have hid := hasDerivAt_id' P
  have hsq := hasDerivAt_sq' P
  have hs := hasDerivAt_sin_lin 0.042 10 P
  have he := hasDerivAt_exp_lin 0.02857 P
  have hR : HasDerivAt emisChp
      (1e-4 * (-5.554 + 12.98 * P) + 0.0002 * 0.02857 * Real.exp (0.02857 * P)) P := by
    have h := ((((hid.const_mul (5.554 : ℝ)).const_sub 4.091).add
      (hsq.const_mul (6.490 : ℝ))).const_mul (1e-4 : ℝ)).add (he.const_mul (0.0002 : ℝ))
    convert h using 1
    ring
  have h := ((((hid.const_mul (2 : ℝ)).const_add 25).add (hsq.const_mul (0.008 : ℝ))).add
    (hs.const_mul (100 : ℝ))).add (hR.const_mul ρ)
  convert h using 1
  simp only [dfChpSmooth]
  ring

theorem hasDerivAt_dfChpSmooth (ρ P : ℝ) :
    HasDerivAt (dfChpSmooth ρ) (qChp P ρ) P := by
  have hid := hasDerivAt_id' P
  have hc := hasDerivAt_cos_lin 0.042 10 P
  have he := hasDerivAt_exp_lin 0.02857 P
  have h := (((hid.const_mul (0.016 : ℝ)).const_add 2).add (hc.const_mul (4.2 : ℝ))).add
    ((((hid.const_mul (12.98 : ℝ)).const_add (-5.554)).const_mul (1e-4 : ℝ)).add
      (he.const_mul (0.0002 * 0.02857 : ℝ)) |>.const_mul ρ)
  convert h using 1
  simp only [qChp]
  ring

/-- (b) Eq. (15) for the abs-free expression, at every real `P`:
its second derivative in `P` is `q(P, ρ)`. -/
theorem chp_curvature_smooth (ρ P : ℝ) :
    deriv (deriv (fChpSmooth ρ)) P = qChp P ρ := by
  have h : deriv (fChpSmooth ρ) = dfChpSmooth ρ :=
    funext fun x => (hasDerivAt_fChpSmooth ρ x).deriv
  rw [h]
  exact (hasDerivAt_dfChpSmooth ρ P).deriv

/-- (b) Eq. (15) for the published target `f_ρ` itself (with the absolute value), at every
interior power `P ∈ (10,75)`. -/
theorem chp_curvature (ρ P : ℝ) (hP : P ∈ Ioo (10 : ℝ) 75) :
    deriv (deriv (fChp ρ)) P = qChp P ρ := by
  have h1 : ∀ x ∈ Ioo (10 : ℝ) 75, deriv (fChp ρ) x = deriv (fChpSmooth ρ) x := by
    intro x hx
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact fChp_eq_smooth ρ y (Ioo_subset_Icc_self hy)
  have h2 : deriv (fChp ρ) =ᶠ[nhds P] deriv (fChpSmooth ρ) := by
    filter_upwards [Ioo_mem_nhds hP.1 hP.2] with y hy
    exact h1 y hy
  rw [h2.deriv_eq]
  exact chp_curvature_smooth ρ P

/-! ### (c) Second `P`-derivative of `q`, positivity, strict convexity -/

theorem hasDerivAt_qChp (ρ P : ℝ) :
    HasDerivAt (fun P => qChp P ρ)
      (-(0.1764 * 0.042) * Real.cos (0.042 * (P - 10))
        + ρ * (0.0002 * 0.02857 ^ 3 * Real.exp (0.02857 * P))) P := by
  have hs := hasDerivAt_sin_lin 0.042 10 P
  have he := hasDerivAt_exp_lin 0.02857 P
  have h := ((hs.const_mul (0.1764 : ℝ)).const_sub 0.016).add
    (((he.const_mul (0.0002 * 0.02857 ^ 2 : ℝ)).const_add 0.001298).const_mul ρ)
  convert h using 1
  ring

/-- (c) `∂²q/∂P² = 100 (0.042)^4 sin(0.042 (P-10)) + ρ · 0.0002 (0.02857)^4 e^{0.02857 P}`. -/
theorem chp_d2q (P ρ : ℝ) :
    deriv (deriv fun P => qChp P ρ) P
      = 100 * 0.042 ^ 4 * Real.sin (0.042 * (P - 10))
        + ρ * (0.0002 * 0.02857 ^ 4 * Real.exp (0.02857 * P)) := by
  have h : deriv (fun P => qChp P ρ) = fun P => -(0.1764 * 0.042) * Real.cos (0.042 * (P - 10))
        + ρ * (0.0002 * 0.02857 ^ 3 * Real.exp (0.02857 * P)) :=
    funext fun x => (hasDerivAt_qChp ρ x).deriv
  rw [h]
  have hc := hasDerivAt_cos_lin 0.042 10 P
  have he := hasDerivAt_exp_lin 0.02857 P
  have h' := (hc.const_mul (-(0.1764 * 0.042) : ℝ)).add
    ((he.const_mul (0.0002 * 0.02857 ^ 3 : ℝ)).const_mul ρ)
  have h'' : HasDerivAt (fun P => -(0.1764 * 0.042) * Real.cos (0.042 * (P - 10))
        + ρ * (0.0002 * 0.02857 ^ 3 * Real.exp (0.02857 * P)))
      (100 * 0.042 ^ 4 * Real.sin (0.042 * (P - 10))
        + ρ * (0.0002 * 0.02857 ^ 4 * Real.exp (0.02857 * P))) P := by
    convert h' using 1
    ring
  exact h''.deriv

/-- (c) `∂²q/∂P² > 0` for `ρ > 0` and `P ∈ [10,75]`. -/
theorem chp_d2q_pos (P ρ : ℝ) (hP : P ∈ Icc (10 : ℝ) 75) (hρ : 0 < ρ) :
    0 < deriv (deriv fun P => qChp P ρ) P := by
  rw [chp_d2q]
  have h1 := chp_sin_nonneg P hP
  have h2 := Real.exp_pos (0.02857 * P)
  have h3 : 0 < ρ * (0.0002 * 0.02857 ^ 4 * Real.exp (0.02857 * P)) := by positivity
  have h4 : 0 ≤ 100 * 0.042 ^ 4 * Real.sin (0.042 * (P - 10)) := by positivity
  linarith

/-- (c) For `ρ > 0`, `q(·, ρ)` is strictly convex on `[10,75]`. -/
theorem chp_q_strictConvexOn (ρ : ℝ) (hρ : 0 < ρ) :
    StrictConvexOn ℝ (Icc (10 : ℝ) 75) (fun P => qChp P ρ) := by
  apply strictConvexOn_of_deriv2_pos' (convex_Icc 10 75)
  · have hc : Continuous fun P => qChp P ρ := by
      unfold qChp
      fun_prop
    exact hc.continuousOn
  · intro x hx
    exact chp_d2q_pos x ρ hx hρ

/-! ### (d) Monotonicity in `ρ`; symbolic `κ` and `λ` -/

theorem kappaChp_pos (P : ℝ) : 0 < kappaChp P := by
  have := Real.exp_pos (0.02857 * P)
  unfold kappaChp
  positivity

/-- (d) `q` is strictly increasing in `ρ`, for every real `P`. -/
theorem chp_q_strictMono (P : ℝ) : StrictMono (fun ρ => qChp P ρ) := by
  intro ρ₁ ρ₂ h
  have hk := kappaChp_pos P
  have := mul_lt_mul_of_pos_right h hk
  simp only [qChp, kappaChp] at this ⊢
  linarith

/-- Symbolic `κ = ∂q/∂ρ = 0.001298 + 0.0002 (0.02857)² e^{0.02857 P}` (at every `P`, `ρ`). -/
theorem chp_kappa (P ρ : ℝ) :
    deriv (fun ρ => qChp P ρ) ρ
      = 0.001298 + 0.0002 * 0.02857 ^ 2 * Real.exp (0.02857 * P) := by
  have h := ((hasDerivAt_id' ρ).mul_const
    (0.001298 + 0.0002 * 0.02857 ^ 2 * Real.exp (0.02857 * P))).const_add
    (0.016 - 0.1764 * Real.sin (0.042 * (P - 10)))
  have h' : HasDerivAt (fun ρ => qChp P ρ)
      (0.001298 + 0.0002 * 0.02857 ^ 2 * Real.exp (0.02857 * P)) ρ := by
    convert h using 1
    ring
  exact h'.deriv

theorem chp_kappa' (P ρ : ℝ) : deriv (fun ρ => qChp P ρ) ρ = kappaChp P := chp_kappa P ρ

/-- Symbolic `λ = (1/2) ∂²q/∂P²`. -/
theorem chp_lambda (P ρ : ℝ) :
    1 / 2 * deriv (deriv fun P => qChp P ρ) P
      = 1 / 2 * (100 * 0.042 ^ 4 * Real.sin (0.042 * (P - 10))
        + ρ * (0.0002 * 0.02857 ^ 4 * Real.exp (0.02857 * P))) := by
  rw [chp_d2q]

theorem chp_lambda' (P ρ : ℝ) :
    lambdaChp P ρ = 1 / 2 * deriv (deriv fun P => qChp P ρ) P := by
  rw [chp_d2q]
  rfl

/-- `λ(P, ρ) > 0` for `ρ > 0`, `P ∈ [10,75]`. -/
theorem lambdaChp_pos (P ρ : ℝ) (hP : P ∈ Icc (10 : ℝ) 75) (hρ : 0 < ρ) : 0 < lambdaChp P ρ := by
  rw [chp_lambda']
  have := chp_d2q_pos P ρ hP hρ
  positivity

end

#print axioms chp_arg_range
#print axioms chp_range_lt_pi
#print axioms chp_abs_sin
#print axioms fChp_eq_smooth
#print axioms chp_curvature_smooth
#print axioms chp_curvature
#print axioms chp_d2q
#print axioms chp_d2q_pos
#print axioms chp_q_strictConvexOn
#print axioms chp_q_strictMono
#print axioms chp_kappa
#print axioms chp_lambda
#print axioms lambdaChp_pos

end PredictConvexFitLoss
