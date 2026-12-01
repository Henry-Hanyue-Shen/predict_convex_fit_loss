/-
Components of Theorem 2 (Section 3.1, support functions; the
angular law (12)), via the chart `x = tan θ`.

The asymptotic law (12) itself is proved in
`PredictConvexFitLoss/Theorem2.lean`.

(a) `supportFn`, `supportClass` (eq. (11), the class H); the sup is a max
    (`supportFn_exists_max`); members of H are nonnegative and 2π-periodic.
(b) `chart h x = sqrt (1 + x^2) * h (arctan x)`; for compact nonempty `Z`,
    `chart (supportFn Z) x = sup_{z ∈ Z} (z.1 + z.2 x)` (`chart_supportFn`), hence convex
    (`chart_supportFn_convexOn`) and continuous (`chart_supportFn_continuous`).
(c) the chart of `A cos θ + B sin θ` is the affine function `A + B x` (`chart_cos_sin`); with the
    paper's `A`, `B` the replacement interpolates `f` at `±β` (`replacement_interp`), i.e. it is the
    chord of `chart f` between `x = ± tan β` (`chart_replacement_endpoints`).
(d) curvature identity `G'' (x) = (f'' + f)(arctan x) / (1 + x^2)^(3/2)` for `G = chart f`
    (`hasDerivAt_chart`, `hasDerivAt_chart_deriv`, `chart_second_deriv`).
(e) `r_t d_t^p = α^p σ t^ν`, `ν = p + (2p+1)/(2m)` (`scale_product_rpow`).
(f) change of variables `θ = arctan x` for the `L^p` loss (`angular_change_of_variables`).
-/
import PredictConvexFitLoss.Theorem1

open MeasureTheory Set Filter Topology
open scoped Real

namespace PredictConvexFitLoss

noncomputable section

/-! ## (a) Support functions, eq. (11) -/

/-- Support function of `Z ⊆ ℝ²`, eq. (11): `h_Z(θ) = sup_{z ∈ Z} (z¹ cos θ + z² sin θ)`
(a maximum when `Z` is compact and nonempty, see `supportFn_exists_max`). -/
def supportFn (Z : Set (ℝ × ℝ)) (θ : ℝ) : ℝ :=
  sSup ((fun z : ℝ × ℝ => z.1 * Real.cos θ + z.2 * Real.sin θ) '' Z)

/-- The class `H` of support functions of compact convex sets containing the origin. -/
def supportClass : Set (ℝ → ℝ) :=
  {h | ∃ Z : Set (ℝ × ℝ), IsCompact Z ∧ Convex ℝ Z ∧ ((0 : ℝ), (0 : ℝ)) ∈ Z ∧ h = supportFn Z}

lemma continuous_proj (c s : ℝ) : Continuous fun z : ℝ × ℝ => z.1 * c + z.2 * s := by fun_prop

lemma bddAbove_proj {Z : Set (ℝ × ℝ)} (hZ : IsCompact Z) (c s : ℝ) :
    BddAbove ((fun z : ℝ × ℝ => z.1 * c + z.2 * s) '' Z) :=
  hZ.bddAbove_image (continuous_proj c s).continuousOn

/-- For compact nonempty `Z` the supremum in (11) is attained: it is a maximum. -/
theorem supportFn_exists_max {Z : Set (ℝ × ℝ)} (hZ : IsCompact Z) (hne : Z.Nonempty) (θ : ℝ) :
    ∃ z ∈ Z, supportFn Z θ = z.1 * Real.cos θ + z.2 * Real.sin θ ∧
      ∀ w ∈ Z, w.1 * Real.cos θ + w.2 * Real.sin θ ≤ z.1 * Real.cos θ + z.2 * Real.sin θ := by
  obtain ⟨z, hz, hmax⟩ :=
    hZ.exists_isMaxOn hne (continuous_proj (Real.cos θ) (Real.sin θ)).continuousOn
  refine ⟨z, hz, ?_, fun w hw => hmax hw⟩
  apply IsGreatest.csSup_eq
  refine ⟨⟨z, hz, rfl⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact hmax hw

/-- Support functions of sets containing the origin are nonnegative. -/
theorem supportClass_nonneg {h : ℝ → ℝ} (hh : h ∈ supportClass) (θ : ℝ) : 0 ≤ h θ := by
  obtain ⟨Z, hZ, -, h0, rfl⟩ := hh
  have h1 : (0 : ℝ) * Real.cos θ + (0 : ℝ) * Real.sin θ ≤ supportFn Z θ :=
    le_csSup (bddAbove_proj hZ (Real.cos θ) (Real.sin θ)) ⟨((0 : ℝ), (0 : ℝ)), h0, rfl⟩
  simpa using h1

theorem supportFn_periodic (Z : Set (ℝ × ℝ)) : Function.Periodic (supportFn Z) (2 * π) := by
  intro θ
  simp [supportFn]

/-- Members of `H` are functions on the circle `T`: they are 2π-periodic. -/
theorem supportClass_periodic {h : ℝ → ℝ} (hh : h ∈ supportClass) :
    Function.Periodic h (2 * π) := by
  obtain ⟨Z, -, -, -, rfl⟩ := hh
  exact supportFn_periodic Z

/-! ## (b) The chart `x = tan θ` -/

/-- The chart map of the proof of Theorem 2: `G(x) = sqrt (1 + x^2) h (arctan x)`. -/
def chart (h : ℝ → ℝ) (x : ℝ) : ℝ := Real.sqrt (1 + x ^ 2) * h (Real.arctan x)

lemma sqrt_one_add_sq_pos (x : ℝ) : 0 < Real.sqrt (1 + x ^ 2) :=
  Real.sqrt_pos.mpr (by positivity)

lemma chart_proj (a b x : ℝ) :
    Real.sqrt (1 + x ^ 2) * (a * Real.cos (Real.arctan x) + b * Real.sin (Real.arctan x))
      = a + b * x := by
  have hs := sqrt_one_add_sq_pos x
  rw [Real.cos_arctan, Real.sin_arctan]
  field_simp

/-- In the chart, a support function is a supremum of affine functions. -/
theorem chart_supportFn {Z : Set (ℝ × ℝ)} (hZ : IsCompact Z) (hne : Z.Nonempty) (x : ℝ) :
    chart (supportFn Z) x = sSup ((fun z : ℝ × ℝ => z.1 + z.2 * x) '' Z) := by
  obtain ⟨z, hz, heq, hmax⟩ := supportFn_exists_max hZ hne (Real.arctan x)
  have hs := sqrt_one_add_sq_pos x
  unfold chart
  rw [heq, chart_proj]
  symm
  apply IsGreatest.csSup_eq
  refine ⟨⟨z, hz, rfl⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  have h1 := mul_le_mul_of_nonneg_left (hmax w hw) hs.le
  rw [chart_proj, chart_proj] at h1
  exact h1

/-- "Every support function becomes convex in the chart." -/
theorem chart_supportFn_convexOn {Z : Set (ℝ × ℝ)} (hZ : IsCompact Z) (hne : Z.Nonempty) :
    ConvexOn ℝ univ (chart (supportFn Z)) := by
  have hbd : ∀ x : ℝ, BddAbove ((fun z : ℝ × ℝ => z.1 + z.2 * x) '' Z) := fun x =>
    hZ.bddAbove_image (by fun_prop : Continuous fun z : ℝ × ℝ => z.1 + z.2 * x).continuousOn
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  rw [chart_supportFn hZ hne, chart_supportFn hZ hne, chart_supportFn hZ hne]
  simp only [smul_eq_mul]
  apply csSup_le (hne.image _)
  rintro _ ⟨z, hz, rfl⟩
  have h1 : z.1 + z.2 * x ≤ sSup ((fun z : ℝ × ℝ => z.1 + z.2 * x) '' Z) :=
    le_csSup (hbd x) ⟨z, hz, rfl⟩
  have h2 : z.1 + z.2 * y ≤ sSup ((fun z : ℝ × ℝ => z.1 + z.2 * y) '' Z) :=
    le_csSup (hbd y) ⟨z, hz, rfl⟩
  have e : z.1 + z.2 * (a * x + b * y) = a * (z.1 + z.2 * x) + b * (z.1 + z.2 * y) := by
    linear_combination (-z.1) * hab
  simp only
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

theorem chart_supportFn_continuous {Z : Set (ℝ × ℝ)} (hZ : IsCompact Z) (hne : Z.Nonempty) :
    Continuous (chart (supportFn Z)) :=
  continuousOn_univ.mp ((chart_supportFn_convexOn hZ hne).continuousOn isOpen_univ)

/-- Every member of the class `H` is convex in the chart. -/
theorem chart_convexOn_of_mem_supportClass {h : ℝ → ℝ} (hh : h ∈ supportClass) :
    ConvexOn ℝ univ (chart h) := by
  obtain ⟨Z, hZ, -, h0, rfl⟩ := hh
  exact chart_supportFn_convexOn hZ ⟨_, h0⟩

/-! ## (c) The replacement `A cos θ + B sin θ` is a chord in the chart -/

/-- The chart of `A cos θ + B sin θ` is the affine function `A + B x`. -/
theorem chart_cos_sin (A B x : ℝ) :
    chart (fun θ => A * Real.cos θ + B * Real.sin θ) x = A + B * x :=
  chart_proj A B x

/-- With the paper's `A = (f β + f (-β)) / (2 cos β)`, `B = (f β - f (-β)) / (2 sin β)`, the
replacement `A cos θ + B sin θ` interpolates `f` at `θ = ± β`. -/
theorem replacement_interp (f : ℝ → ℝ) {β : ℝ} (h0 : 0 < β) (h1 : β < π / 2) :
    (f β + f (-β)) / (2 * Real.cos β) * Real.cos β
        + (f β - f (-β)) / (2 * Real.sin β) * Real.sin β = f β ∧
    (f β + f (-β)) / (2 * Real.cos β) * Real.cos (-β)
        + (f β - f (-β)) / (2 * Real.sin β) * Real.sin (-β) = f (-β) := by
  have hc : Real.cos β ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩).ne'
  have hs : Real.sin β ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])).ne'
  rw [Real.cos_neg, Real.sin_neg]
  constructor
  · field_simp; ring
  · field_simp; ring

/-- "This is the chord replacement of `G_t` in chart coordinates": the chart of the replacement is
the affine function `A + B x`, and it agrees with `G = chart f` at `x = ± tan β`. -/
theorem chart_replacement_endpoints (f : ℝ → ℝ) {β : ℝ} (h0 : 0 < β) (h1 : β < π / 2) :
    (f β + f (-β)) / (2 * Real.cos β) + (f β - f (-β)) / (2 * Real.sin β) * Real.tan β
        = chart f (Real.tan β) ∧
    (f β + f (-β)) / (2 * Real.cos β) + (f β - f (-β)) / (2 * Real.sin β) * (-Real.tan β)
        = chart f (-Real.tan β) := by
  obtain ⟨e1, e2⟩ := replacement_interp f h0 h1
  have ha : Real.arctan (Real.tan β) = β := Real.arctan_tan (by linarith) h1
  constructor
  · rw [← chart_cos_sin]
    unfold chart
    beta_reduce
    rw [ha, e1]
  · rw [← chart_cos_sin]
    unfold chart
    beta_reduce
    rw [Real.arctan_neg, ha, e2]

/-! ## (d) The curvature identity `G'' = (f'' + f)(arctan x) / (1 + x^2)^(3/2)` -/

/-- First derivative of `G = chart f`:
`G'(x) = (x f(arctan x) + f'(arctan x)) / sqrt (1 + x^2)`. -/
theorem hasDerivAt_chart {f : ℝ → ℝ} {d x : ℝ} (hf : HasDerivAt f d (Real.arctan x)) :
    HasDerivAt (chart f) ((x * f (Real.arctan x) + d) / Real.sqrt (1 + x ^ 2)) x := by
  have hs := sqrt_one_add_sq_pos x
  have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have h1 : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).const_add 1)
  have h2 := h1.sqrt hpos.ne'
  have h3 : HasDerivAt (fun y => f (Real.arctan y)) (d * (1 / (1 + x ^ 2))) x :=
    hf.comp x (Real.hasDerivAt_arctan x)
  have h4 := h2.mul h3
  have hsq : 1 + x ^ 2 = Real.sqrt (1 + x ^ 2) ^ 2 := (Real.sq_sqrt hpos.le).symm
  convert h4 using 1
  set s := Real.sqrt (1 + x ^ 2) with hsdef
  rw [hsq]
  field_simp

/-- Second derivative of `G = chart f`: the derivative of
`G'(x) = (x f(arctan x) + f'(arctan x)) / sqrt (1 + x^2)` is
`(f''(arctan x) + f(arctan x)) / (1 + x^2)^(3/2)`. -/
theorem hasDerivAt_chart_deriv {f f' : ℝ → ℝ} {d2 x : ℝ}
    (hf : HasDerivAt f (f' (Real.arctan x)) (Real.arctan x))
    (hf' : HasDerivAt f' d2 (Real.arctan x)) :
    HasDerivAt (fun y => (y * f (Real.arctan y) + f' (Real.arctan y)) / Real.sqrt (1 + y ^ 2))
      ((d2 + f (Real.arctan x)) / (1 + x ^ 2) ^ (3 / 2 : ℝ)) x := by
  have hs := sqrt_one_add_sq_pos x
  have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have h1 : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).const_add 1)
  have h2 := h1.sqrt hpos.ne'
  have h3 : HasDerivAt (fun y => f (Real.arctan y))
      (f' (Real.arctan x) * (1 / (1 + x ^ 2))) x := hf.comp x (Real.hasDerivAt_arctan x)
  have h3' : HasDerivAt (fun y => f' (Real.arctan y)) (d2 * (1 / (1 + x ^ 2))) x :=
    hf'.comp x (Real.hasDerivAt_arctan x)
  have hN : HasDerivAt (fun y => y * f (Real.arctan y) + f' (Real.arctan y))
      (1 * f (Real.arctan x) + x * (f' (Real.arctan x) * (1 / (1 + x ^ 2)))
        + d2 * (1 / (1 + x ^ 2))) x := ((hasDerivAt_id' x).mul h3).add h3'
  have h5 : HasDerivAt
      (fun y => (y * f (Real.arctan y) + f' (Real.arctan y)) / Real.sqrt (1 + y ^ 2))
      (((1 * f (Real.arctan x) + x * (f' (Real.arctan x) * (1 / (1 + x ^ 2)))
        + d2 * (1 / (1 + x ^ 2))) * Real.sqrt (1 + x ^ 2)
        - (x * f (Real.arctan x) + f' (Real.arctan x)) * (2 * x / (2 * Real.sqrt (1 + x ^ 2))))
        / Real.sqrt (1 + x ^ 2) ^ 2) x := hN.div h2 hs.ne'
  have h32 : (1 + x ^ 2) ^ (3 / 2 : ℝ) = Real.sqrt (1 + x ^ 2) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hpos.le]; norm_num
  have hsq : 1 + x ^ 2 = Real.sqrt (1 + x ^ 2) ^ 2 := (Real.sq_sqrt hpos.le).symm
  rw [h32]
  convert h5 using 1
  set s := Real.sqrt (1 + x ^ 2) with hsdef
  have hx : x ^ 2 = s ^ 2 - 1 := by linarith
  rw [hsq]
  field_simp
  linear_combination (f (Real.arctan x)) * hx

/-- **Curvature identity in the chart** (proof of Theorem 2): for twice differentiable `f` and
`G = chart f`, `G''(x) = (f''(arctan x) + f(arctan x)) / (1 + x^2)^(3/2)`, i.e.
`G'' = q(arctan x) / (1 + x^2)^(3/2)` with `q = Lf = f'' + f`. -/
theorem chart_second_deriv {f f' f'' : ℝ → ℝ} (hf : ∀ θ, HasDerivAt f (f' θ) θ)
    (hf' : ∀ θ, HasDerivAt f' (f'' θ) θ) (x : ℝ) :
    deriv (deriv (chart f)) x
      = (f'' (Real.arctan x) + f (Real.arctan x)) / (1 + x ^ 2) ^ (3 / 2 : ℝ) := by
  have h : deriv (chart f)
      = fun y => (y * f (Real.arctan y) + f' (Real.arctan y)) / Real.sqrt (1 + y ^ 2) :=
    funext fun y => (hasDerivAt_chart (hf _)).deriv
  rw [h]
  exact (hasDerivAt_chart_deriv (hf _) (hf' _)).deriv

/-! ## (e) The power of `t` in eq. (12) -/

/-- `r_t d_t^p = α^p σ t^ν` with `ν = p + (2p+1)/(2m)`: the power of `t` in eq. (12). -/
theorem scale_product_rpow (m : ℕ) (hm : 1 ≤ m) (κ lam t p : ℝ) (hκ : 0 < κ) (hlam : 0 < lam)
    (ht : 0 < t) :
    rScale m κ lam t * dScale m κ lam t ^ p
      = alpha m κ lam ^ p * sigma m κ lam * t ^ lawExponent m p := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hα := alpha_pos (m := m) hκ hlam
  unfold rScale dScale lawExponent
  rw [Real.mul_rpow hα.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le]
  have h2 : t ^ (1 / (2 * (m : ℝ))) * t ^ ((1 + 1 / (m : ℝ)) * p)
      = t ^ (p + (2 * p + 1) / (2 * (m : ℝ))) := by
    rw [← Real.rpow_add ht]; congr 1; field_simp; ring
  rw [← h2]; ring

/-! ## (f) Change of variables `θ = arctan x` in the loss -/

/-- The substitution `θ = arctan x` behind "the loss of this replacement is exactly ...":
`∫_{-β}^{β} |u|^p dθ = ∫_{-tan β}^{tan β} |chart u (x)|^p / (1 + x^2)^((p+2)/2) dx`. -/
theorem angular_change_of_variables {u : ℝ → ℝ} (hu : Continuous u) {p β : ℝ} (hp : 0 < p)
    (h0 : 0 < β) (h1 : β < π / 2) :
    ∫ θ in (-β)..β, |u θ| ^ p
      = ∫ x in (-Real.tan β)..(Real.tan β), |chart u x| ^ p / (1 + x ^ 2) ^ ((p + 2) / 2) := by
  have hg : Continuous fun θ => |u θ| ^ p := (Real.continuous_rpow_const hp.le).comp hu.abs
  have hc : Continuous fun x : ℝ => 1 / (1 + x ^ 2) :=
    continuous_const.div (by fun_prop) (fun x => by positivity)
  have key := intervalIntegral.integral_comp_mul_deriv (a := -Real.tan β) (b := Real.tan β)
    (f := Real.arctan) (f' := fun x => 1 / (1 + x ^ 2)) (g := fun θ => |u θ| ^ p)
    (fun x _ => Real.hasDerivAt_arctan x) hc.continuousOn hg
  rw [Real.arctan_neg, Real.arctan_tan (by linarith) h1] at key
  rw [← key]
  apply intervalIntegral.integral_congr
  intro x _
  have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hr := Real.rpow_pos_of_pos hpos (1 / 2 * p)
  have e : (1 + x ^ 2) ^ ((p + 2) / 2) = (1 + x ^ 2) ^ (1 / 2 * p) * (1 + x ^ 2) := by
    rw [show (p + 2) / 2 = 1 / 2 * p + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
  simp only [Function.comp, chart]
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg _), Real.sqrt_eq_rpow,
    ← Real.rpow_mul hpos.le, e]
  field_simp

end

end PredictConvexFitLoss

#print axioms PredictConvexFitLoss.supportFn_exists_max
#print axioms PredictConvexFitLoss.supportClass_nonneg
#print axioms PredictConvexFitLoss.supportClass_periodic
#print axioms PredictConvexFitLoss.chart_supportFn
#print axioms PredictConvexFitLoss.chart_supportFn_convexOn
#print axioms PredictConvexFitLoss.chart_supportFn_continuous
#print axioms PredictConvexFitLoss.chart_convexOn_of_mem_supportClass
#print axioms PredictConvexFitLoss.chart_cos_sin
#print axioms PredictConvexFitLoss.replacement_interp
#print axioms PredictConvexFitLoss.chart_replacement_endpoints
#print axioms PredictConvexFitLoss.hasDerivAt_chart
#print axioms PredictConvexFitLoss.hasDerivAt_chart_deriv
#print axioms PredictConvexFitLoss.chart_second_deriv
#print axioms PredictConvexFitLoss.scale_product_rpow
#print axioms PredictConvexFitLoss.angular_change_of_variables
