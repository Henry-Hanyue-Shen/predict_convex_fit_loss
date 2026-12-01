/-
Section 4 (Numerical Validation): the symbolic deductions made in the text.

* Section 4.1 (cost--emission example, eqs. (14)-(18)): uniqueness of the contact `(P_*, ρ_*)`,
  the sign of the curvature on both sides of the threshold, the hypotheses of Theorem 1 at the
  contact, the law `E(ρ_* - t) / (K t^(9/2)) → 1`, and the RMSE budget conversion.
* Section 4.3: the loss interval implied by a relative prediction error, and screening.
* Section 4.5: the disk loss `E_D = E_2 / 4`, eq. (22), the even form of the sine replacement,
  and the change of exponent in the exact representation counterexample.

Decimal values (`P_*`, `ρ_*`, `κ`, `λ`, `K`, table entries) are numerical and are not formalized;
in particular the existence of the contact (16) is a hypothesis (`IsChpContact`).
-/
import PredictConvexFitLoss.Theorem1
import PredictConvexFitLoss.Theorem2Lemmas
import PredictConvexFitLoss.CostEmissionExample
import PredictConvexFitLoss.RepresentationCounterexample

open MeasureTheory Set Filter Topology
open scoped Real

namespace PredictConvexFitLoss

noncomputable section

/-! ## Section 4.3: the loss interval and screening -/

/-- Section 4.3: "Under `|Ê/E - 1| ≤ δ < 1`, the loss lies in `[Ê/(1+δ), Ê/(1-δ)]`." -/
theorem loss_interval_of_relErr {E Ehat δ : ℝ} (hE : 0 < E) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (h : |Ehat / E - 1| ≤ δ) : Ehat / (1 + δ) ≤ E ∧ E ≤ Ehat / (1 - δ) := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have h3 : Ehat ≤ (1 + δ) * E := by
    have : Ehat / E ≤ 1 + δ := by linarith
    exact (div_le_iff₀ hE).mp this
  have h4 : (1 - δ) * E ≤ Ehat := by
    have : 1 - δ ≤ Ehat / E := by linarith
    exact (le_div_iff₀ hE).mp this
  constructor
  · rw [div_le_iff₀ (by linarith)]
    linarith
  · rw [le_div_iff₀ (by linarith)]
    linarith

/-- Section 4.3, screening: if the whole interval lies below the budget `ε`, the loss is below the
budget. -/
theorem screen_below {E Ehat δ ε : ℝ} (hE : 0 < E) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (h : |Ehat / E - 1| ≤ δ) (hε : Ehat / (1 - δ) < ε) : E < ε :=
  lt_of_le_of_lt (loss_interval_of_relErr hE hδ0 hδ1 h).2 hε

/-- Section 4.3, screening: if the whole interval lies above the budget `ε`, the loss is above the
budget. -/
theorem screen_above {E Ehat δ ε : ℝ} (hE : 0 < E) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (h : |Ehat / E - 1| ≤ δ) (hε : ε < Ehat / (1 + δ)) : ε < E :=
  lt_of_lt_of_le hε (loss_interval_of_relErr hE hδ0 hδ1 h).1

/-! ## Section 4.1: RMSE budget -/

/-- Section 4.1: "the squared integral budget is `65 (0.01)² = 0.0065`". -/
theorem rmse_budget_value : (65 : ℝ) * 0.01 ^ 2 = 0.0065 := by norm_num

/-- Section 4.1: "RMSE is `√(E/65)`"; an RMSE budget of `0.01` is the squared integral budget
`0.0065`. (Valid for every real `E`, in particular for `E ≥ 0`.) -/
theorem rmse_budget_iff (E : ℝ) : Real.sqrt (E / 65) ≤ 0.01 ↔ E ≤ 0.0065 := by
  rw [Real.sqrt_le_iff]
  constructor
  · rintro ⟨-, h⟩
    rw [div_le_iff₀ (by norm_num)] at h
    norm_num at h ⊢
    linarith
  · intro h
    refine ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ (by norm_num)]
    norm_num at h ⊢
    linarith

/-! ## Section 4.5, eq. (22) -/

/-- Eq. (22): `t_pred(ε) = (ε / C_D)^(2/9)` is the unique positive solution of
`C_D t^(9/2) = ε`. -/
theorem t_pred_iff {C ε t : ℝ} (hC : 0 < C) (hε : 0 < ε) (ht : 0 < t) :
    C * t ^ (9 / 2 : ℝ) = ε ↔ t = (ε / C) ^ (2 / 9 : ℝ) := by
  constructor
  · intro h
    have h1 : ε / C = t ^ (9 / 2 : ℝ) := by
      rw [← h]
      field_simp
    rw [h1, ← Real.rpow_mul ht.le]
    norm_num
  · intro h
    have h0 : 0 < ε / C := div_pos hε hC
    rw [h, ← Real.rpow_mul h0.le]
    norm_num
    field_simp

/-- Eq. (22): the disk coefficient `C_D = (n/4) (80√5/567) κ^(9/2)/λ^(5/2)` is one quarter of
`n` times the interval coefficient of eq. (10). -/
theorem disk_coeff_eq (n κ lam : ℝ) :
    1 / 4 * (n * (80 * Real.sqrt 5 / 567 * (κ ^ (9 / 2 : ℝ) / lam ^ (5 / 2 : ℝ))))
      = n / 4 * (80 * Real.sqrt 5 / 567) * (κ ^ (9 / 2 : ℝ) / lam ^ (5 / 2 : ℝ)) := by
  ring

/-! ## Section 4.5: the sine replacement for even profiles -/

/-- Section 4.5: "For these locally even profiles, the reference replaces each contact
neighborhood `[-β, β]` by `A cos θ`, with `A = f_t(β) / cos β`": for even `g` the coefficient of
`sin θ` in `sineRepl` vanishes and the coefficient of `cos θ` is `g β / cos β`. -/
theorem sineRepl_even (g : ℝ → ℝ) (hg : ∀ θ, g (-θ) = g θ) (β θ : ℝ) :
    sineRepl g β θ
      = if Real.cos β ≤ Real.cos θ then g β / Real.cos β * Real.cos θ else g θ := by
  unfold sineRepl
  rw [hg β, sub_self, zero_div, zero_mul, add_zero, ← two_mul,
    mul_div_mul_left _ _ (two_ne_zero)]

/-- Section 4.5: on the contact neighborhood `[-β, β]`, `0 < β < π/2`, the replacement of an even
profile is `A cos θ` with `A = g β / cos β`. -/
theorem sineRepl_even_of_abs_le (g : ℝ → ℝ) (hg : ∀ θ, g (-θ) = g θ) {β θ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < π / 2) (hθ : |θ| ≤ β) : sineRepl g β θ = g β / Real.cos β * Real.cos θ := by
  have hmem : θ ∈ Icc (-π) π := by
    obtain ⟨h1, h2⟩ := abs_le.mp hθ
    constructor <;> linarith [Real.pi_pos]
  rw [sineRepl_even g hg,
    if_pos ((cos_le_cos_iff_abs_le hβ0.le (by linarith [Real.pi_pos]) hmem).mpr hθ)]

/-! ## Section 4.5: the exact representation counterexample -/

/-- Exact restricted loss of the counterexample: the infimum of the integrated squared loss over
feasible fits in the span of `1, cos 2θ` (equal to `2π t²/19` for `t ≥ 0`, `cex_sInf`). -/
def EWcex (t : ℝ) : ℝ :=
  sInf {L : ℝ | ∃ a b : ℝ, Feasible (hCex a b) ∧
    L = ∫ θ in (-π)..π, (hCex a b θ - fCex t θ) ^ 2}

theorem EWcex_eq (t : ℝ) (ht : 0 ≤ t) : EWcex t = 2 * π * t ^ 2 / 19 := cex_sInf t ht

/-- Section 4.5: "For the same target, the exponent changes from `9/2` to `2`": the ratio of
`2π t²/19` to any `C t^(9/2)` is unbounded as `t → 0+`. -/
theorem cex_ratio_atTop {C : ℝ} (hC : 0 < C) :
    Tendsto (fun t : ℝ => (2 * π * t ^ 2 / 19) / (C * t ^ (9 / 2 : ℝ))) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun t : ℝ => 2 * π / (19 * C) * t ^ (-(5 / 2) : ℝ)) (𝓝[>] 0) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-(5 / 2) : ℝ) < 0)).const_mul_atTop
      (by positivity)
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (0 : ℝ) < t := ht
  have e1 : t ^ (-(5 / 2) : ℝ) = t ^ 2 / t ^ (9 / 2 : ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_sub ht0]
    norm_num
  have h2 : (0 : ℝ) < t ^ (9 / 2 : ℝ) := Real.rpow_pos_of_pos ht0 _
  rw [e1]
  field_simp

/-- Section 4.5: the restricted loss of the counterexample, divided by any `C t^(9/2)`, tends to
infinity as `t → 0+`. -/
theorem cex_restricted_ratio_atTop {C : ℝ} (hC : 0 < C) :
    Tendsto (fun t : ℝ => EWcex t / (C * t ^ (9 / 2 : ℝ))) (𝓝[>] 0) atTop := by
  refine (cex_ratio_atTop hC).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [EWcex_eq t (le_of_lt ht)]

/-- Section 4.5: "Condition (13) cannot be dropped": the restricted loss is not asymptotic to
`C t^(9/2)` for any `C > 0`; in particular not for the full-class constant `20√10/567`. -/
theorem cex_not_ninehalf {C : ℝ} (hC : 0 < C) :
    ¬ Tendsto (fun t : ℝ => EWcex t / (C * t ^ (9 / 2 : ℝ))) (𝓝[>] 0) (𝓝 1) :=
  not_tendsto_nhds_of_tendsto_atTop (cex_restricted_ratio_atTop hC) 1

/-! ## Section 4.1: the contact of the cost--emission example -/

/-- `∂_P q(P, ρ)` for the curvature `q` of eq. (15). -/
def dPqChp (P ρ : ℝ) : ℝ :=
  -(0.1764 * 0.042) * Real.cos (0.042 * (P - 10))
    + ρ * (0.0002 * 0.02857 ^ 3 * Real.exp (0.02857 * P))

theorem hasDerivAt_qChp_P (ρ P : ℝ) : HasDerivAt (fun P => qChp P ρ) (dPqChp P ρ) P :=
  hasDerivAt_qChp ρ P

/-- A contact of eq. (16): an interior power `P_*` and a coefficient `ρ_* > 0` solving
`q = ∂_P q = 0`. -/
def IsChpContact (Pstar ρstar : ℝ) : Prop :=
  Pstar ∈ Ioo (10 : ℝ) 75 ∧ 0 < ρstar ∧ qChp Pstar ρstar = 0 ∧ dPqChp Pstar ρstar = 0

/-- `q(P, ρ) = q(P, ρ') + (ρ - ρ') ∂_ρ q(P)`: `q` is affine in `ρ`. -/
theorem qChp_affine (P ρ ρ' : ℝ) : qChp P ρ = qChp P ρ' + (ρ - ρ') * kappaChp P := by
  simp only [qChp, kappaChp]
  ring

/-- Section 4.1: "a unique interior minimum at the threshold": at a contact, `q(P, ρ_*) > 0` for
every other `P ∈ [10,75]`, so `P_*` is the unique minimizer of `q(·, ρ_*)`, with minimum `0`. -/
theorem chp_q_pos_of_contact {Pstar ρstar : ℝ} (hc : IsChpContact Pstar ρstar) {P : ℝ}
    (hP : P ∈ Icc (10 : ℝ) 75) (hne : P ≠ Pstar) : 0 < qChp P ρstar := by
  obtain ⟨hPs, hρ, hq, hdq⟩ := hc
  have hconv := chp_q_strictConvexOn ρstar hρ
  have hPs' : Pstar ∈ Icc (10 : ℝ) 75 := Ioo_subset_Icc_self hPs
  have hd : HasDerivAt (fun P => qChp P ρstar) 0 Pstar := hdq ▸ hasDerivAt_qChp_P ρstar Pstar
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := hconv.slope_lt_of_hasDerivAt hP hPs' hlt hd
    rw [slope_def_field, hq, div_neg_iff] at h
    rcases h with h | h
    · linarith
    · linarith
  · have h := hconv.lt_slope_of_hasDerivAt hPs' hP hgt hd
    rw [slope_def_field, hq, lt_div_iff₀ (by linarith)] at h
    linarith

/-- Section 4.1: at a contact, `q(·, ρ_*) ≥ 0` on `[10,75]` with equality only at `P_*`. -/
theorem chp_q_eq_zero_iff_of_contact {Pstar ρstar : ℝ} (hc : IsChpContact Pstar ρstar) {P : ℝ}
    (hP : P ∈ Icc (10 : ℝ) 75) : qChp P ρstar = 0 ↔ P = Pstar := by
  constructor
  · intro h
    by_contra hne
    exact (chp_q_pos_of_contact hc hP hne).ne' h
  · rintro rfl
    exact hc.2.2.1

/-- Section 4.1: "Since `q` increases with `ρ`, the nonconvex displacement is `t = ρ_* - ρ > 0`":
below the threshold the curvature is negative at `P_*`. -/
theorem chp_q_neg_below {Pstar ρstar : ℝ} (hc : IsChpContact Pstar ρstar) {ρ : ℝ}
    (hρ : ρ < ρstar) : qChp Pstar ρ < 0 := by
  have h := chp_q_strictMono Pstar hρ
  simp only at h
  rw [hc.2.2.1] at h
  exact h

/-- Section 4.1: at and above the threshold the curvature is nonnegative on `[10,75]`. -/
theorem chp_q_nonneg_above {Pstar ρstar : ℝ} (hc : IsChpContact Pstar ρstar) {ρ : ℝ}
    (hρ : ρstar ≤ ρ) {P : ℝ} (hP : P ∈ Icc (10 : ℝ) 75) : 0 ≤ qChp P ρ := by
  have h1 : 0 ≤ qChp P ρstar := by
    by_cases hne : P = Pstar
    · rw [hne, hc.2.2.1]
    · exact (chp_q_pos_of_contact hc hP hne).le
  have h2 := (chp_q_strictMono P).monotone hρ
  simp only at h2
  linarith

/-- Section 4.1: "Solving `q = ∂_P q = 0` gives a unique interior minimum at the threshold":
the contact is unique. -/
theorem chp_contact_unique {P1 ρ1 P2 ρ2 : ℝ} (h1 : IsChpContact P1 ρ1)
    (h2 : IsChpContact P2 ρ2) : P1 = P2 ∧ ρ1 = ρ2 := by
  -- if `ρ ≤ ρ'` for contacts `(P, ρ)`, `(P', ρ')` then they coincide
  have key : ∀ {P ρ P' ρ' : ℝ}, IsChpContact P ρ → IsChpContact P' ρ' → ρ ≤ ρ' →
      P = P' ∧ ρ = ρ' := by
    intro P ρ P' ρ' hc hc' hle
    have hP' : P' ∈ Icc (10 : ℝ) 75 := Ioo_subset_Icc_self hc'.1
    have ha := qChp_affine P' ρ' ρ
    rw [hc'.2.2.1] at ha
    have hk := kappaChp_pos P'
    have hnn : 0 ≤ qChp P' ρ := chp_q_nonneg_above hc le_rfl hP'
    have hprod : 0 ≤ (ρ' - ρ) * kappaChp P' := mul_nonneg (by linarith) hk.le
    have hq0 : qChp P' ρ = 0 := by linarith
    have hp0 : (ρ' - ρ) * kappaChp P' = 0 := by linarith
    have hρeq : ρ' - ρ = 0 := by
      rcases mul_eq_zero.mp hp0 with h | h
      · exact h
      · exact absurd h hk.ne'
    exact ⟨((chp_q_eq_zero_iff_of_contact hc hP').mp hq0).symm, by linarith⟩
  rcases le_total ρ1 ρ2 with h | h
  · exact key h1 h2 h
  · obtain ⟨e1, e2⟩ := key h2 h1 h
    exact ⟨e1.symm, e2.symm⟩

/-! ## Section 4.5: the disk loss `E_D = E_2 / 4` -/

/-- Section 4.5: "the radial integral is `∫_0^1 r³ dr = 1/4`". -/
theorem radial_integral : ∫ r in (0 : ℝ)..1, r ^ 3 = 1 / 4 := by
  rw [integral_pow]
  norm_num

/-- Section 4.5, polar coordinates: the disk loss of the homogeneous extensions `r h(θ)`,
`r f(θ)` (area element `r dr dθ`) is one quarter of the angular loss. -/
theorem disk_loss_polar (h f : ℝ → ℝ) :
    ∫ r in (0 : ℝ)..1, ∫ θ in (-π)..π, (r * h θ - r * f θ) ^ 2 * r
      = 1 / 4 * ∫ θ in (-π)..π, (h θ - f θ) ^ 2 := by
  have e : ∀ r : ℝ, ∫ θ in (-π)..π, (r * h θ - r * f θ) ^ 2 * r
      = r ^ 3 * ∫ θ in (-π)..π, (h θ - f θ) ^ 2 := by
    intro r
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext θ
    ring
  simp only [e]
  rw [intervalIntegral.integral_mul_const, radial_integral]

open scoped Pointwise in
/-- Section 4.5: a loss that is one quarter of another on a class has one quarter of its
infimum. -/
theorem sInf_quarter {α : Type*} (L : α → ℝ) (S : Set α) :
    sInf ((fun h => 1 / 4 * L h) '' S) = 1 / 4 * sInf (L '' S) := by
  have e : (fun h => 1 / 4 * L h) '' S = (1 / 4 : ℝ) • (L '' S) := by
    rw [← image_smul, image_image]
    rfl
  rw [e, Real.sInf_smul_of_nonneg (by norm_num)]
  rfl

/-- The closed unit disk `D = {x : ‖x‖ ≤ 1}` (Euclidean norm). -/
def unitDisk : Set (ℝ × ℝ) := {x | x.1 ^ 2 + x.2 ^ 2 ≤ 1}

/-- The two-input function `F(x) = ‖x‖ g(θ)`, `θ ∈ (-π, π]` the direction of `x`
(and `F(0) = 0`). -/
def Fext (g : ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  Real.sqrt (x.1 ^ 2 + x.2 ^ 2) * g (Complex.arg (Complex.equivRealProd.symm x))

theorem Fext_zero (g : ℝ → ℝ) : Fext g (0, 0) = 0 := by simp [Fext]

/-- `F(r cos θ, r sin θ) = r g(θ)` for `r > 0`, `θ ∈ (-π, π)`. -/
theorem Fext_polar (g : ℝ → ℝ) {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo (-π) π) :
    Fext g (r * Real.cos θ, r * Real.sin θ) = r * g θ := by
  have hp : ((r, θ) : ℝ × ℝ) ∈ polarCoord.target := ⟨hr, hθ⟩
  have h := polarCoord.right_inv hp
  have h1 : Fext g (r * Real.cos θ, r * Real.sin θ)
      = (polarCoord (polarCoord.symm (r, θ))).1 * g (polarCoord (polarCoord.symm (r, θ))).2 := rfl
  rw [h1, h]

/-- Section 4.5, Cartesian form: the squared loss on the unit disk between the homogeneous
extensions of `h` and `f` is one quarter of the angular squared loss. -/
theorem disk_loss_cartesian (h f : ℝ → ℝ) :
    ∫ x in unitDisk, (Fext h x - Fext f x) ^ 2
      = 1 / 4 * ∫ θ in (-π)..π, (h θ - f θ) ^ 2 := by
  have hmeas : MeasurableSet unitDisk :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  set G : ℝ × ℝ → ℝ := fun x => (Fext h x - Fext f x) ^ 2 with hG
  set K : ℝ × ℝ → ℝ := fun p => p.1 ^ 3 * (h p.2 - f p.2) ^ 2 with hK
  have hC : ∀ p ∈ polarCoord.target,
      p.1 • unitDisk.indicator G (polarCoord.symm p)
        = (Iic (1 : ℝ) ×ˢ (univ : Set ℝ)).indicator K p := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    have hr0 : (0 : ℝ) < r := hr
    have hsymm : polarCoord.symm (r, θ) = (r * Real.cos θ, r * Real.sin θ) := rfl
    have hmem : polarCoord.symm (r, θ) ∈ unitDisk ↔ r ≤ 1 := by
      rw [hsymm]
      have e : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        have := Real.sin_sq_add_cos_sq θ
        linear_combination r ^ 2 * this
      simp only [unitDisk, mem_setOf_eq, e]
      constructor
      · intro h1
        nlinarith
      · intro h1
        nlinarith
    by_cases hr1 : r ≤ 1
    · rw [indicator_of_mem (hmem.mpr hr1), indicator_of_mem (by exact ⟨hr1, mem_univ _⟩)]
      simp only [hG, hK, hsymm, Fext_polar _ hr0 hθ, smul_eq_mul]
      ring
    · rw [indicator_of_notMem (fun hh => hr1 (hmem.mp hh)),
        indicator_of_notMem (fun hh => hr1 hh.1), smul_zero]
  have hset : polarCoord.target ∩ (Iic (1 : ℝ) ×ˢ (univ : Set ℝ))
      = Ioc (0 : ℝ) 1 ×ˢ Ioo (-π) π := by
    rw [polarCoord_target, prod_inter_prod, Ioi_inter_Iic, inter_univ]
  calc ∫ x in unitDisk, G x = ∫ x, unitDisk.indicator G x := (integral_indicator hmeas).symm
    _ = ∫ p in polarCoord.target, p.1 • unitDisk.indicator G (polarCoord.symm p) :=
        (integral_comp_polarCoord_symm _).symm
    _ = ∫ p in polarCoord.target, (Iic (1 : ℝ) ×ˢ (univ : Set ℝ)).indicator K p :=
        setIntegral_congr_fun polarCoord.open_target.measurableSet hC
    _ = ∫ p in Ioc (0 : ℝ) 1 ×ˢ Ioo (-π) π, K p := by
        rw [setIntegral_indicator (measurableSet_Iic.prod MeasurableSet.univ), hset]
    _ = (∫ r in Ioc (0 : ℝ) 1, r ^ 3) * ∫ θ in Ioo (-π) π, (h θ - f θ) ^ 2 := by
        rw [Measure.volume_eq_prod]
        exact setIntegral_prod_mul (fun r : ℝ => r ^ 3) (fun θ : ℝ => (h θ - f θ) ^ 2) _ _
    _ = 1 / 4 * ∫ θ in (-π)..π, (h θ - f θ) ^ 2 := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
          ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), radial_integral]

/-- Section 4.5: "Fitting in the homogeneous support class gives disk loss
`E_D(t) = E_2(t)/4`": for any class `S` of angular profiles, the infimum over `S` of the disk loss
of the homogeneous extensions is one quarter of the infimum of the angular loss. -/
theorem disk_loss_sInf (S : Set (ℝ → ℝ)) (f : ℝ → ℝ) :
    sInf ((fun h : ℝ → ℝ => ∫ x in unitDisk, (Fext h x - Fext f x) ^ 2) '' S)
      = 1 / 4 * sInf ((fun h : ℝ → ℝ => ∫ θ in (-π)..π, (h θ - f θ) ^ 2) '' S) := by
  simp only [disk_loss_cartesian]
  exact sInf_quarter _ S

/-- Section 4.5, `E_D = E_2 / 4` for the support class `H`. -/
theorem disk_loss_supportClass (f : ℝ → ℝ) :
    sInf ((fun h : ℝ → ℝ => ∫ x in unitDisk, (Fext h x - Fext f x) ^ 2) '' supportClass)
      = 1 / 4 * sInf ((fun h : ℝ → ℝ => ∫ θ in (-π)..π, (h θ - f θ) ^ 2) '' supportClass) :=
  disk_loss_sInf supportClass f

/-! ## Section 4.1: the hypotheses of Theorem 1 at the contact, and the prediction (18) -/

/-- `∂_P² q`, as a derivative of `∂_P q`. -/
theorem hasDerivAt_dPqChp (ρ P : ℝ) : HasDerivAt (fun P => dPqChp P ρ) (d2qChp P ρ) P := by
  have hc : HasDerivAt (fun x : ℝ => Real.cos (0.042 * (x - 10)))
      (-(0.042 * Real.sin (0.042 * (P - 10)))) P := by
    have h := (((hasDerivAt_id' P).sub_const 10).const_mul (0.042 : ℝ)).cos
    convert h using 1
    ring
  have he : HasDerivAt (fun x : ℝ => Real.exp (0.02857 * x))
      (0.02857 * Real.exp (0.02857 * P)) P := by
    have h := ((hasDerivAt_id' P).const_mul (0.02857 : ℝ)).exp
    convert h using 1
    ring
  have h := (hc.const_mul (-(0.1764 * 0.042) : ℝ)).add
    ((he.const_mul (0.0002 * 0.02857 ^ 3 : ℝ)).const_mul ρ)
  convert h using 1
  simp only [d2qChp]
  ring

/-- A function with `g(0) = g'(0) = 0` and `g''(0) = c` satisfies `g(x) = (c/2) x² + o(x²)`. -/
lemma second_order_at_zero {g g' : ℝ → ℝ} {c : ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg' : HasDerivAt g' c 0) (h0 : g 0 = 0) (h0' : g' 0 = 0) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ x : ℝ, |x| < δ → |g x - c / 2 * x ^ 2| ≤ η * x ^ 2 := by
  have hev := (hasDerivAt_iff_isLittleO.mp hg').def hη
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have hb : ∀ y ∈ Icc (-|x|) |x|, ‖g' y - c * y‖ ≤ η * |x| := by
    intro y hy
    have hy' : |y| ≤ |x| := abs_le.mpr hy
    have h1 := hball (y := y) (by rw [Real.dist_eq, sub_zero]; exact lt_of_le_of_lt hy' hx)
    simp only [h0', sub_zero, smul_eq_mul, Real.norm_eq_abs] at h1
    rw [Real.norm_eq_abs, mul_comm c y]
    exact h1.trans (mul_le_mul_of_nonneg_left hy' hη.le)
  have hd : ∀ y ∈ Icc (-|x|) |x|,
      HasDerivWithinAt (fun y => g y - c / 2 * y ^ 2) (g' y - c * y) (Icc (-|x|) |x|) y := by
    intro y _
    have h := (hg y).sub ((hasDerivAt_pow 2 y).const_mul (c / 2))
    have h' : HasDerivAt (fun y => g y - c / 2 * y ^ 2) (g' y - c * y) y := by
      convert h using 1
      simp
      ring
    exact h'.hasDerivWithinAt
  have hmv : ‖(g x - c / 2 * x ^ 2) - (g 0 - c / 2 * 0 ^ 2)‖ ≤ η * |x| * ‖x - 0‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc _ _)
      (⟨by linarith [abs_nonneg x], abs_nonneg x⟩ : (0 : ℝ) ∈ Icc (-|x|) |x|)
      ⟨neg_abs_le x, le_abs_self x⟩
  have e : (g x - c / 2 * x ^ 2) - (g 0 - c / 2 * 0 ^ 2) = g x - c / 2 * x ^ 2 := by
    rw [h0]
    ring
  rw [e, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  calc |g x - c / 2 * x ^ 2| ≤ η * |x| * |x| := hmv
    _ = η * x ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- Section 4.1: "the contact expansion is `q(P_*+x, ρ_*-t) = -κ t + λ x² + o(t + x²)`", in the
uniform form required by hypothesis (4). -/
theorem chp_contact_expansion {Pstar ρstar : ℝ} (hc : IsChpContact Pstar ρstar) :
    ∀ η > 0, ∃ δ ∈ Ioo 0 ρstar, ∀ t x : ℝ, 0 ≤ t → t < δ → |x| < δ →
      |qChp (Pstar + x) (ρstar - t)
          - (-kappaChp Pstar * t + lambdaChp Pstar ρstar * x ^ (2 * 1))|
        ≤ η * (t + |x| ^ (2 * 1)) := by
  intro η hη
  obtain ⟨-, hρ, hq, hdq⟩ := hc
  -- `x ↦ q(P_* + x, ρ_*)` vanishes to second order at `0`
  obtain ⟨δ1, hδ1, h1⟩ := second_order_at_zero (g := fun x => qChp (Pstar + x) ρstar)
    (g' := fun x => dPqChp (Pstar + x) ρstar) (c := d2qChp Pstar ρstar)
    (fun x => (hasDerivAt_qChp_P ρstar (Pstar + x)).comp_const_add Pstar x)
    (by
      have h := (hasDerivAt_dPqChp ρstar (Pstar + 0)).comp_const_add Pstar 0
      simpa using h)
    (by simpa using hq) (by simpa using hdq) hη
  -- continuity of `∂_ρ q` in `P`
  have hk : Continuous fun x : ℝ => kappaChp (Pstar + x) := by
    unfold kappaChp
    fun_prop
  obtain ⟨δ2, hδ2, h2⟩ := Metric.continuous_iff.mp hk 0 η hη
  refine ⟨min (min δ1 δ2) (ρstar / 2), ⟨lt_min (lt_min hδ1 hδ2) (by linarith),
    lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩, fun t x ht _ hxδ => ?_⟩
  have hx1 : |x| < δ1 := hxδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hx2 : |x| < δ2 := hxδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have ha : |qChp (Pstar + x) ρstar - d2qChp Pstar ρstar / 2 * x ^ 2| ≤ η * x ^ 2 := h1 x hx1
  have hb : |kappaChp (Pstar + x) - kappaChp (Pstar + 0)| < η := by
    have := h2 x (by rw [Real.dist_eq, sub_zero]; exact hx2)
    rwa [Real.dist_eq] at this
  rw [add_zero] at hb
  have e : qChp (Pstar + x) (ρstar - t)
        - (-kappaChp Pstar * t + lambdaChp Pstar ρstar * x ^ (2 * 1))
      = (qChp (Pstar + x) ρstar - d2qChp Pstar ρstar / 2 * x ^ 2)
        - t * (kappaChp (Pstar + x) - kappaChp Pstar) := by
    rw [qChp_affine (Pstar + x) (ρstar - t) ρstar]
    simp only [lambdaChp]
    ring
  have hsq : |x| ^ (2 * 1) = x ^ 2 := by rw [mul_one, sq_abs]
  have h3 : |t * (kappaChp (Pstar + x) - kappaChp Pstar)| ≤ t * η := by
    rw [abs_mul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left hb.le ht
  rw [e, hsq]
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  obtain ⟨hb1, hb2⟩ := abs_le.mp h3
  rw [abs_le]
  constructor <;> linarith

/-- Hypothesis (4) and the regularity assumptions of Theorem 1 for the recentred family
`(t, x) ↦ f_{ρ_* - t}(P_* + x)`, written without the absolute value. -/
theorem chp_contactHyp_smooth {Pstar ρstar : ℝ} (hc : IsChpContact Pstar ρstar) :
    ContactHyp (fun t x => fChpSmooth (ρstar - t) (Pstar + x))
      (fun t x => dfChpSmooth (ρstar - t) (Pstar + x))
      (fun t x => qChp (Pstar + x) (ρstar - t))
      (10 - Pstar) (75 - Pstar) ρstar (kappaChp Pstar) (lambdaChp Pstar ρstar) 1 where
  hℓ := by linarith [hc.1.1]
  hrI := by linarith [hc.1.2]
  ht0 := hc.2.1
  hκ := kappaChp_pos Pstar
  hlam := lambdaChp_pos Pstar ρstar (Ioo_subset_Icc_self hc.1) hc.2.1
  hm := le_rfl
  hf := by
    have h : Continuous fun p : ℝ × ℝ => fChpSmooth (ρstar - p.1) (Pstar + p.2) := by
      unfold fChpSmooth emisChp
      fun_prop
    exact h.continuousOn
  hf' := by
    have h : Continuous fun p : ℝ × ℝ => dfChpSmooth (ρstar - p.1) (Pstar + p.2) := by
      unfold dfChpSmooth
      fun_prop
    exact h.continuousOn
  hq := by
    have h : Continuous fun p : ℝ × ℝ => qChp (Pstar + p.2) (ρstar - p.1) := by
      unfold qChp
      fun_prop
    exact h.continuousOn
  hderiv := fun t _ x _ =>
    ((hasDerivAt_fChpSmooth (ρstar - t) (Pstar + x)).comp_const_add Pstar x).hasDerivWithinAt
  hderiv2 := fun t _ x _ =>
    ((hasDerivAt_dfChpSmooth (ρstar - t) (Pstar + x)).comp_const_add Pstar x).hasDerivWithinAt
  hq00 := by
    simp only [add_zero, sub_zero]
    exact hc.2.2.1
  hqpos := fun x hx hx0 => by
    simp only [sub_zero]
    exact chp_q_pos_of_contact hc ⟨by linarith [hx.1], by linarith [hx.2]⟩
      (fun h => hx0 (by linarith))
  hrem := fun η hη => by
    obtain ⟨δ, hδ, h⟩ := chp_contact_expansion hc η hη
    exact ⟨δ, hδ, fun t x ht htδ hxδ _ => h t x ht htδ hxδ⟩

/-- `ContactHyp` only uses the family on `[0, t0) × I`. -/
lemma ContactHyp.congr_f {f f₁ f' q : ℝ → ℝ → ℝ} {ℓ rI t0 κ lam : ℝ} {m : ℕ}
    (H : ContactHyp f f' q ℓ rI t0 κ lam m)
    (he : ∀ t ∈ Ico 0 t0, ∀ x ∈ Icc ℓ rI, f₁ t x = f t x) :
    ContactHyp f₁ f' q ℓ rI t0 κ lam m :=
  ⟨H.hℓ, H.hrI, H.ht0, H.hκ, H.hlam, H.hm,
    H.hf.congr (fun p hp => he p.1 hp.1 p.2 hp.2), H.hf', H.hq,
    fun t ht x hx => (H.hderiv t ht x hx).congr (fun y hy => he t ht y hy) (he t ht x hx),
    H.hderiv2, H.hq00, H.hqpos, H.hrem⟩

/-- Section 4.1: "Strict convexity of `q` verifies positivity away from its unique zero,
completing the hypotheses of Theorem 1": at a contact `(P_*, ρ_*)` of eq. (16), the published
family `(t, x) ↦ f_{ρ_* - t}(P_* + x)` on `[10 - P_*, 75 - P_*]` satisfies hypothesis (4) with
`m = 1`, `κ = ∂_ρ q(P_*, ρ_*)` and `λ = ½ ∂_P² q(P_*, ρ_*)` of eq. (17). -/
theorem chp_contactHyp {Pstar ρstar : ℝ} (hc : IsChpContact Pstar ρstar) :
    ContactHyp (fun t x => fChp (ρstar - t) (Pstar + x))
      (fun t x => dfChpSmooth (ρstar - t) (Pstar + x))
      (fun t x => qChp (Pstar + x) (ρstar - t))
      (10 - Pstar) (75 - Pstar) ρstar
      (0.001298 + 0.0002 * 0.02857 ^ 2 * Real.exp (0.02857 * Pstar))
      (1 / 2 * (100 * 0.042 ^ 4 * Real.sin (0.042 * (Pstar - 10))
        + ρstar * (0.0002 * 0.02857 ^ 4 * Real.exp (0.02857 * Pstar)))) 1 :=
  (chp_contactHyp_smooth hc).congr_f fun t _ x hx =>
    fChp_eq_smooth (ρstar - t) (Pstar + x) ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- The class `C(I)` is invariant under translation. -/
lemma convexClass_translate {h : ℝ → ℝ} {a b : ℝ} (c : ℝ) (hh : h ∈ convexClass a b) :
    (fun x => h (c + x)) ∈ convexClass (a - c) (b - c) := by
  have hs : (fun z : ℝ => c + z) ⁻¹' Icc a b = Icc (a - c) (b - c) := by
    ext x
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  refine ⟨?_, ?_⟩
  · exact hh.1.comp (by fun_prop) (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  · have h2 := hh.2.translate_right c
    rw [hs] at h2
    exact h2

/-- The infimum (1) in the original coordinate equals the infimum for the recentred target
`x ↦ g(c + x)` on the translated interval. -/
theorem sInf_sqLoss_translate (g : ℝ → ℝ) (c a b : ℝ) :
    sInf ((fun h : ℝ → ℝ => ∫ P in a..b, (h P - g P) ^ 2) '' convexClass a b)
      = sInf (sqLoss (fun x => g (c + x)) (a - c) (b - c) '' convexClass (a - c) (b - c)) := by
  have key : ∀ h : ℝ → ℝ, sqLoss (fun x => g (c + x)) (a - c) (b - c) (fun x => h (c + x))
      = ∫ P in a..b, (h P - g P) ^ 2 := by
    intro h
    unfold sqLoss
    rw [intervalIntegral.integral_comp_add_left (fun P => (h P - g P) ^ 2) c]
    congr 1 <;> ring
  congr 1
  ext L
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨fun x => h (c + x), convexClass_translate c hh, key h⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨fun P => k (-c + P), ?_, ?_⟩
    · have h1 := convexClass_translate (-c) hk
      simpa using h1
    · have h1 := key (fun P => k (-c + P))
      simp only [neg_add_cancel_left] at h1
      exact h1.symm

/-- Eq. (18): `E(ρ) = inf_{h ∈ C([10,75])} ∫_{10}^{75} (h(P) - f_ρ(P))² dP`, in the original power
coordinate, with the published target `f_ρ`. -/
def EChp (ρ : ℝ) : ℝ :=
  sInf ((fun h : ℝ → ℝ => ∫ P in (10 : ℝ)..75, (h P - fChp ρ P) ^ 2) '' convexClass 10 75)

/-- `E(ρ_* - t)` is `E_2(t)` of the recentred family. -/
theorem EChp_eq_E2 (Pstar ρstar t : ℝ) :
    EChp (ρstar - t)
      = E2 (fun t x => fChp (ρstar - t) (Pstar + x)) (10 - Pstar) (75 - Pstar) t :=
  sInf_sqLoss_translate (fChp (ρstar - t)) Pstar 10 75

/-- Section 4.1, eq. (18): "Theorem 1 states `E(ρ_* - t) / (K t^(9/2)) → 1`", with
`K = (80√5/567) κ^(9/2) / λ^(5/2)` and `κ`, `λ` of eq. (17), at a contact `(P_*, ρ_*)` of
eq. (16). -/
theorem chp_prediction_law {Pstar ρstar : ℝ} (hc : IsChpContact Pstar ρstar) :
    Tendsto (fun t => EChp (ρstar - t)
      / (80 * Real.sqrt 5 / 567
          * ((0.001298 + 0.0002 * 0.02857 ^ 2 * Real.exp (0.02857 * Pstar)) ^ (9 / 2 : ℝ)
            / (1 / 2 * (100 * 0.042 ^ 4 * Real.sin (0.042 * (Pstar - 10))
                + ρstar * (0.0002 * 0.02857 ^ 4 * Real.exp (0.02857 * Pstar)))) ^ (5 / 2 : ℝ))
          * t ^ (9 / 2 : ℝ)))
      (𝓝[>] 0) (𝓝 1) := by
  have h := theorem1_ninehalf (chp_contactHyp hc)
  simp only [← EChp_eq_E2] at h
  exact h

/-- Section 4.1: at and above the threshold, `f_ρ` is convex on `[10,75]`. -/
theorem chp_convexOn_above {Pstar ρstar : ℝ} (hc : IsChpContact Pstar ρstar) {ρ : ℝ}
    (hρ : ρstar ≤ ρ) : ConvexOn ℝ (Icc (10 : ℝ) 75) (fChp ρ) := by
  have hd : deriv (fChpSmooth ρ) = dfChpSmooth ρ :=
    funext fun x => (hasDerivAt_fChpSmooth ρ x).deriv
  have h : ConvexOn ℝ (Icc (10 : ℝ) 75) (fChpSmooth ρ) := by
    apply convexOn_of_deriv2_nonneg' (convex_Icc 10 75)
    · exact fun x _ => (hasDerivAt_fChpSmooth ρ x).differentiableAt.differentiableWithinAt
    · rw [hd]
      exact fun x _ => (hasDerivAt_dfChpSmooth ρ x).differentiableAt.differentiableWithinAt
    · intro x hx
      show 0 ≤ deriv (deriv (fChpSmooth ρ)) x
      rw [chp_curvature_smooth]
      exact chp_q_nonneg_above hc hρ hx
  exact h.congr fun x hx => (fChp_eq_smooth ρ x hx).symm

end

#print axioms loss_interval_of_relErr
#print axioms screen_below
#print axioms screen_above
#print axioms rmse_budget_iff
#print axioms t_pred_iff
#print axioms disk_coeff_eq
#print axioms sineRepl_even
#print axioms sineRepl_even_of_abs_le
#print axioms cex_ratio_atTop
#print axioms cex_restricted_ratio_atTop
#print axioms cex_not_ninehalf
#print axioms chp_q_pos_of_contact
#print axioms chp_q_neg_below
#print axioms chp_q_nonneg_above
#print axioms chp_convexOn_above
#print axioms chp_contact_unique
#print axioms radial_integral
#print axioms disk_loss_polar
#print axioms sInf_quarter
#print axioms disk_loss_cartesian
#print axioms disk_loss_sInf
#print axioms disk_loss_supportClass
#print axioms chp_contact_expansion
#print axioms chp_contactHyp
#print axioms EChp_eq_E2
#print axioms chp_prediction_law

end PredictConvexFitLoss
