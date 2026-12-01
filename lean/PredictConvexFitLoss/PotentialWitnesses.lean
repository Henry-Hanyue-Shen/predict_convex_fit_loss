/-
Potential witnesses (Sections 3.1, 4.2 and 4.5).

Notation: `T` is the circle, represented by `[-π, π]`; `H = supportClass` is the class of support
functions, eq. (11) in Section 3.1; `L h = h'' + h`.

Part 1 (Sections 3.1 and 4.5).
* `supportClass_second_difference` : `2 cos ε · h(θ) ≤ h(θ + ε) + h(θ - ε)` for `h ∈ H`.
* `supportClass_nodal_constraints` : the nodal constraints `y_i ≥ 0` and
  `y_{i-1} + y_{i+1} - 2 cos Δ · y_i ≥ 0` of the angular QPs hold for `y_i = h(θ_0 + i Δ)`.
* `supportClass_L_nonneg_of_smooth` : for twice differentiable `h ∈ H`, `h'' + h ≥ 0` pointwise.

Part 2 (Section 4.5), the potential witness on the circle.
* `pairing_nonneg` : `∫_T μ d(Lh) ≥ 0` for `h ∈ H` and a nonnegative periodic `C²` potential `μ`.
* `potential_witness` : if `Lμ = h* - f` and `∫_T μ d(Lh*) = 0`, then
  `∫_T (h* - f)(h - h*) ≥ 0` and `∫_T (h* - f)² ≤ ∫_T (h - f)²` for every `h ∈ H`.

Part 3 (Section 4.5), the potential of a locally even profile.
* `even_profile_potential` : `μ(θ) = ∫_{-β}^θ sin(θ - y) ρ(y) dy` with `ρ = A cos - f`,
  `A = f(β)/cos β`, satisfies `μ'' + μ = ρ`, `μ(±β) = μ'(±β) = 0` and `μ ≥ 0` on `[-β, β]`.

Part 4 (Section 4.2), the interval witness.
* `convex_pairing_nonneg` : `∫_I μ'' v ≥ 0` for convex `v` and a nonnegative `C²` potential `μ`
  supported inside `I`.
* `interval_potential_witness` : optimality of `h*` for the squared loss over `C(I)`.
* `moment_potential` : the moment equations (19) give the endpoint conditions of the residual's
  double integral.
-/
import PredictConvexFitLoss.Theorem2Lemmas

open MeasureTheory Set Filter Topology
open scoped Real

namespace PredictConvexFitLoss

noncomputable section

/-! ## Part 1: the second-difference inequality for support functions -/

/-- For `h ∈ H`: `2 cos ε · h(θ) ≤ h(θ + ε) + h(θ - ε)`.  With a maximizer `z` at `θ`,
`h(θ ± ε) ≥ z · u(θ ± ε)` and `z · u(θ + ε) + z · u(θ - ε) = 2 cos ε · z · u(θ)`. -/
theorem supportClass_second_difference {h : ℝ → ℝ} (hh : h ∈ supportClass) (θ ε : ℝ) :
    2 * Real.cos ε * h θ ≤ h (θ + ε) + h (θ - ε) := by
  obtain ⟨Z, hZ, -, h0, rfl⟩ := hh
  obtain ⟨z, hz, heq, -⟩ := supportFn_exists_max hZ ⟨_, h0⟩ θ
  have h1 : z.1 * Real.cos (θ + ε) + z.2 * Real.sin (θ + ε) ≤ supportFn Z (θ + ε) :=
    le_csSup (bddAbove_proj hZ _ _) ⟨z, hz, rfl⟩
  have h2 : z.1 * Real.cos (θ - ε) + z.2 * Real.sin (θ - ε) ≤ supportFn Z (θ - ε) :=
    le_csSup (bddAbove_proj hZ _ _) ⟨z, hz, rfl⟩
  rw [heq]
  rw [Real.cos_add, Real.sin_add] at h1
  rw [Real.cos_sub, Real.sin_sub] at h2
  linarith

/-- Section 4.5: the nodal values `y_i = h(θ_0 + i Δ)` of a support function satisfy the
constraints of the angular QPs, `y_i ≥ 0` and `y_{i-1} + y_{i+1} - 2 cos Δ · y_i ≥ 0`. -/
theorem supportClass_nodal_constraints {h : ℝ → ℝ} (hh : h ∈ supportClass) (θ0 Δ : ℝ)
    (y : ℤ → ℝ) (hy : ∀ i : ℤ, y i = h (θ0 + i * Δ)) (i : ℤ) :
    0 ≤ y i ∧ 0 ≤ y (i - 1) + y (i + 1) - 2 * Real.cos Δ * y i := by
  refine ⟨by rw [hy]; exact supportClass_nonneg hh _, ?_⟩
  have key := supportClass_second_difference hh (θ0 + i * Δ) Δ
  have e1 : θ0 + ((i - 1 : ℤ) : ℝ) * Δ = θ0 + i * Δ - Δ := by push_cast; ring
  have e2 : θ0 + ((i + 1 : ℤ) : ℝ) * Δ = θ0 + i * Δ + Δ := by push_cast; ring
  rw [hy (i - 1), hy (i + 1), hy i, e1, e2]
  linarith

/-- Mean value bound: `g(0) = 0` and `|g'| ≤ C` on `[0, ε]` give `|g(ε)| ≤ C ε`. -/
lemma abs_le_of_deriv_bound {g g' : ℝ → ℝ} {ε C : ℝ} (hε : 0 ≤ ε)
    (hg : ∀ s ∈ Icc 0 ε, HasDerivAt g (g' s) s) (hb : ∀ s ∈ Icc 0 ε, |g' s| ≤ C)
    (h0 : g 0 = 0) : |g ε| ≤ C * ε := by
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g')
    (s := Icc 0 ε) (fun s hs => (hg s hs).hasDerivWithinAt)
    (fun s hs => by rw [Real.norm_eq_abs]; exact hb s hs) (convex_Icc 0 ε)
    (left_mem_Icc.mpr hε) (right_mem_Icc.mpr hε)
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hε] at key
  exact key

/-- Second-difference limit at a point: if `h` is differentiable and `h'` is differentiable at
`θ` with derivative `d`, then `h(θ + ε) + h(θ - ε) - 2 h(θ) = d ε² + o(ε²)`. -/
lemma second_difference_pointwise {h h' : ℝ → ℝ} {d θ : ℝ} (hd : ∀ x, HasDerivAt h (h' x) x)
    (hd2 : HasDerivAt h' d θ) {c : ℝ} (hc : 0 < c) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε < δ →
      |h (θ + ε) + h (θ - ε) - 2 * h θ - d * ε ^ 2| ≤ c * ε ^ 2 := by
  have hev := (hasDerivAt_iff_isLittleO.mp hd2).def (half_pos hc)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ, fun ε hε hεδ => ?_⟩
  have hgd : ∀ s ∈ Icc 0 ε, HasDerivAt (fun s => h (θ + s) + h (θ - s) - 2 * h θ - d * s ^ 2)
      (h' (θ + s) - h' (θ - s) - 2 * d * s) s := by
    intro s _
    have h1 : HasDerivAt (fun s => h (θ + s)) (h' (θ + s)) s := (hd (θ + s)).comp_const_add θ s
    have h2 : HasDerivAt (fun s => h (θ - s)) (-h' (θ - s)) s := (hd (θ - s)).comp_const_sub θ s
    have h3 : HasDerivAt (fun s : ℝ => d * s ^ 2) (d * (2 * s)) s := by
      simpa using (hasDerivAt_pow 2 s).const_mul d
    convert ((h1.add h2).sub_const (2 * h θ)).sub h3 using 1
    ring
  have hb : ∀ s ∈ Icc 0 ε, |h' (θ + s) - h' (θ - s) - 2 * d * s| ≤ c * ε := by
    intro s hs
    have hsδ : s < δ := lt_of_le_of_lt hs.2 hεδ
    have e1 := hball (y := θ + s)
      (by rw [Real.dist_eq, show θ + s - θ = s by ring, abs_of_nonneg hs.1]; exact hsδ)
    have e2 := hball (y := θ - s)
      (by rw [Real.dist_eq, show θ - s - θ = -s by ring, abs_neg, abs_of_nonneg hs.1]; exact hsδ)
    simp only [Real.norm_eq_abs, smul_eq_mul] at e1 e2
    rw [show θ + s - θ = s by ring, abs_of_nonneg hs.1] at e1
    rw [show θ - s - θ = -s by ring, abs_neg, abs_of_nonneg hs.1] at e2
    have e1' := abs_le.mp e1
    have e2' := abs_le.mp e2
    have e3 : c * s ≤ c * ε := mul_le_mul_of_nonneg_left hs.2 hc.le
    rw [abs_le]
    constructor <;> linarith
  have key := abs_le_of_deriv_bound hε.le hgd hb (by simp; ring)
  rw [show c * ε ^ 2 = c * ε * ε by ring]
  exact key

/-- Section 3.1: for a twice differentiable `h ∈ H`, `L h = h'' + h ≥ 0` pointwise. -/
theorem supportClass_L_nonneg_of_smooth {h h' h'' : ℝ → ℝ} (hh : h ∈ supportClass)
    (hd : ∀ θ, HasDerivAt h (h' θ) θ) (hd2 : ∀ θ, HasDerivAt h' (h'' θ) θ) (θ : ℝ) :
    0 ≤ h'' θ + h θ := by
  by_contra hneg
  rw [not_le] at hneg
  have hcpos : 0 < -(h'' θ + h θ) / 2 := by linarith
  obtain ⟨δ, hδ, hb⟩ := second_difference_pointwise hd (hd2 θ) hcpos
  have hε : 0 < δ / 2 := by positivity
  have h1 := (abs_le.mp (hb (δ / 2) hε (by linarith))).2
  have h2 := supportClass_second_difference hh θ (δ / 2)
  have h3 := Real.one_sub_sq_div_two_le_cos (x := δ / 2)
  have h4 := supportClass_nonneg hh θ
  have h5 : (2 - (δ / 2) ^ 2) * h θ ≤ 2 * Real.cos (δ / 2) * h θ :=
    mul_le_mul_of_nonneg_right (by linarith) h4
  have h6 : 0 < (δ / 2) ^ 2 := by positivity
  have h7 : (δ / 2) ^ 2 * ((h'' θ + h θ) / 2) < 0 := mul_neg_of_pos_of_neg h6 (by linarith)
  linarith

/-! ## Uniform second differences and the limiting argument -/

/-- Uniform second-difference limit: for a `C²` function `μ` and a compact interval `[a, b]`,
`μ(x + ε) + μ(x - ε) - 2 μ(x) = ε² μ''(x) + o(ε²)` uniformly in `x ∈ [a, b]`. -/
lemma second_difference_uniform {μ μ' μ'' : ℝ → ℝ} (hd : ∀ x, HasDerivAt μ (μ' x) x)
    (hd2 : ∀ x, HasDerivAt μ' (μ'' x) x) (hc2 : Continuous μ'') (a b : ℝ) {c : ℝ}
    (hc : 0 < c) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε < δ → ∀ x ∈ Icc a b,
      |μ (x + ε) + μ (x - ε) - 2 * μ x - ε ^ 2 * μ'' x| ≤ c * ε ^ 2 := by
  have huc := (isCompact_Icc (a := a - 1) (b := b + 1)).uniformContinuousOn_of_continuous
    hc2.continuousOn
  obtain ⟨δ0, hδ0, hδq⟩ := Metric.uniformContinuousOn_iff.mp huc (c / 2) (half_pos hc)
  refine ⟨min δ0 1, lt_min hδ0 one_pos, fun ε hε hεδ x hx => ?_⟩
  have hε0 : ε < δ0 := lt_of_lt_of_le hεδ (min_le_left _ _)
  have hε1 : ε < 1 := lt_of_lt_of_le hεδ (min_le_right _ _)
  have hmod : ∀ s ∈ Icc 0 ε, |μ'' (x + s) + μ'' (x - s) - 2 * μ'' x| ≤ c := by
    intro s hs
    have hxm : x ∈ Icc (a - 1) (b + 1) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h1 := hδq (x + s) ⟨by linarith [hx.1, hs.1], by linarith [hx.2, hs.2]⟩ x hxm
      (by rw [Real.dist_eq, show x + s - x = s by ring, abs_of_nonneg hs.1]; linarith [hs.2])
    have h2 := hδq (x - s) ⟨by linarith [hx.1, hs.2], by linarith [hx.2, hs.1]⟩ x hxm
      (by rw [Real.dist_eq, show x - s - x = -s by ring, abs_neg, abs_of_nonneg hs.1]
          linarith [hs.2])
    rw [Real.dist_eq] at h1 h2
    have h1' := abs_lt.mp h1
    have h2' := abs_lt.mp h2
    rw [abs_le]
    constructor <;> linarith
  have hkd : ∀ s ∈ Icc 0 ε, HasDerivAt (fun s => μ' (x + s) - μ' (x - s) - 2 * μ'' x * s)
      (μ'' (x + s) + μ'' (x - s) - 2 * μ'' x) s := by
    intro s _
    have h1 : HasDerivAt (fun s => μ' (x + s)) (μ'' (x + s)) s :=
      (hd2 (x + s)).comp_const_add x s
    have h2 : HasDerivAt (fun s => μ' (x - s)) (-μ'' (x - s)) s :=
      (hd2 (x - s)).comp_const_sub x s
    have h3 : HasDerivAt (fun s : ℝ => 2 * μ'' x * s) (2 * μ'' x) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * μ'' x)
    convert (h1.sub h2).sub h3 using 1
    ring
  have hkb : ∀ s ∈ Icc 0 ε, |μ' (x + s) - μ' (x - s) - 2 * μ'' x * s| ≤ c * ε := by
    intro s hs
    have key := abs_le_of_deriv_bound
      (g := fun s => μ' (x + s) - μ' (x - s) - 2 * μ'' x * s)
      (g' := fun s => μ'' (x + s) + μ'' (x - s) - 2 * μ'' x) hs.1
      (fun u hu => hkd u ⟨hu.1, hu.2.trans hs.2⟩)
      (fun u hu => hmod u ⟨hu.1, hu.2.trans hs.2⟩) (by simp)
    exact key.trans (mul_le_mul_of_nonneg_left hs.2 hc.le)
  have hgd : ∀ s ∈ Icc 0 ε, HasDerivAt (fun s => μ (x + s) + μ (x - s) - 2 * μ x - μ'' x * s ^ 2)
      (μ' (x + s) - μ' (x - s) - 2 * μ'' x * s) s := by
    intro s _
    have h1 : HasDerivAt (fun s => μ (x + s)) (μ' (x + s)) s := (hd (x + s)).comp_const_add x s
    have h2 : HasDerivAt (fun s => μ (x - s)) (-μ' (x - s)) s := (hd (x - s)).comp_const_sub x s
    have h3 : HasDerivAt (fun s : ℝ => μ'' x * s ^ 2) (μ'' x * (2 * s)) s := by
      simpa using (hasDerivAt_pow 2 s).const_mul (μ'' x)
    convert ((h1.add h2).sub_const (2 * μ x)).sub h3 using 1
    ring
  have key := abs_le_of_deriv_bound
    (g := fun s => μ (x + s) + μ (x - s) - 2 * μ x - μ'' x * s ^ 2)
    (g' := fun s => μ' (x + s) - μ' (x - s) - 2 * μ'' x * s) hε.le hgd hkb (by simp; ring)
  rw [show ε ^ 2 * μ'' x = μ'' x * ε ^ 2 by ring, show c * ε ^ 2 = c * ε * ε by ring]
  exact key

/-- Passage to the limit: if, for every `c > 0`, some `D` with `∫ D w ≥ 0` is within `c ε²` of
`ε² q` on `[a, b]`, then `∫ q w ≥ 0`. -/
lemma integral_nonneg_of_second_difference {q w : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hq : Continuous q) (hw : Continuous w)
    (H : ∀ c > 0, ∃ ε > 0, ∃ D : ℝ → ℝ, Continuous D ∧ 0 ≤ ∫ x in a..b, D x * w x ∧
      ∀ x ∈ Icc a b, |D x - ε ^ 2 * q x| ≤ c * ε ^ 2) :
    0 ≤ ∫ x in a..b, q x * w x := by
  by_contra hneg
  rw [not_le] at hneg
  have hW0 : 0 ≤ ∫ x in a..b, |w x| :=
    intervalIntegral.integral_nonneg hab (fun x _ => abs_nonneg _)
  have hW1 : (∫ x in a..b, |w x|) + 1 ≠ 0 := by linarith
  have hcpos : 0 < -(∫ x in a..b, q x * w x) / (2 * ((∫ x in a..b, |w x|) + 1)) :=
    div_pos (by linarith) (by linarith)
  obtain ⟨ε, hε, D, hD, hDint, hDb⟩ := H _ hcpos
  have i1 : IntervalIntegrable (fun x => ε ^ 2 * (q x * w x)) volume a b :=
    (by fun_prop : Continuous fun x => ε ^ 2 * (q x * w x)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x =>
      -(∫ x in a..b, q x * w x) / (2 * ((∫ x in a..b, |w x|) + 1)) * ε ^ 2 * |w x|)
      volume a b :=
    (by fun_prop : Continuous fun x =>
      -(∫ x in a..b, q x * w x) / (2 * ((∫ x in a..b, |w x|) + 1)) * ε ^ 2 * |w x|
      ).intervalIntegrable _ _
  have hle : ∫ x in a..b, D x * w x ≤ ∫ x in a..b, (ε ^ 2 * (q x * w x)
      + -(∫ x in a..b, q x * w x) / (2 * ((∫ x in a..b, |w x|) + 1)) * ε ^ 2 * |w x|) := by
    apply intervalIntegral.integral_mono_on hab
      ((by fun_prop : Continuous fun x => D x * w x).intervalIntegrable _ _) (i1.add i2)
    intro x hx
    have h2 : (D x - ε ^ 2 * q x) * w x ≤ |D x - ε ^ 2 * q x| * |w x| := by
      rw [← abs_mul]; exact le_abs_self _
    have h3 := mul_le_mul_of_nonneg_right (hDb x hx) (abs_nonneg (w x))
    linarith
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hle
  have hcW : -(∫ x in a..b, q x * w x) / (2 * ((∫ x in a..b, |w x|) + 1))
      * ((∫ x in a..b, |w x|) + 1) = -(∫ x in a..b, q x * w x) / 2 := by
    field_simp
  have hε2 : 0 < ε ^ 2 := by positivity
  have h8 : ε ^ 2 * ((∫ x in a..b, q x * w x) / 2) < 0 :=
    mul_neg_of_pos_of_neg hε2 (by linarith)
  nlinarith [mul_nonneg hε2.le hcpos.le]

/-- Linearity used for the discrete integration by parts. -/
lemma integral_three {p1 p2 p3 : ℝ → ℝ} {a b : ℝ} (h1 : Continuous p1) (h2 : Continuous p2)
    (h3 : Continuous p3) (k : ℝ) :
    ∫ x in a..b, (p1 x + p2 x - k * p3 x)
      = (∫ x in a..b, p1 x) + (∫ x in a..b, p2 x) - k * ∫ x in a..b, p3 x := by
  have i1 : IntervalIntegrable p1 volume a b := h1.intervalIntegrable _ _
  have i2 : IntervalIntegrable p2 volume a b := h2.intervalIntegrable _ _
  have i12 : IntervalIntegrable (fun x => p1 x + p2 x) volume a b := i1.add i2
  have i3 : IntervalIntegrable (fun x => k * p3 x) volume a b :=
    (h3.intervalIntegrable _ _).const_mul k
  rw [intervalIntegral.integral_sub i12 i3, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul]

/-- Discrete integration by parts for the second difference, given the two shift identities. -/
lemma second_difference_transfer {μ w : ℝ → ℝ} {a b k ε : ℝ} (hμ : Continuous μ)
    (hw : Continuous w)
    (e1 : ∫ x in a..b, μ (x + ε) * w x = ∫ x in a..b, μ x * w (x - ε))
    (e2 : ∫ x in a..b, μ (x - ε) * w x = ∫ x in a..b, μ x * w (x + ε)) :
    ∫ x in a..b, (μ (x + ε) + μ (x - ε) - k * μ x) * w x
      = ∫ x in a..b, μ x * (w (x - ε) + w (x + ε) - k * w x) := by
  have L1 : ∫ x in a..b, (μ (x + ε) + μ (x - ε) - k * μ x) * w x
      = ∫ x in a..b, (μ (x + ε) * w x + μ (x - ε) * w x - k * (μ x * w x)) :=
    intervalIntegral.integral_congr fun x _ => by ring
  have L2 : ∫ x in a..b, μ x * (w (x - ε) + w (x + ε) - k * w x)
      = ∫ x in a..b, (μ x * w (x - ε) + μ x * w (x + ε) - k * (μ x * w x)) :=
    intervalIntegral.integral_congr fun x _ => by ring
  rw [L1, L2,
    integral_three (p1 := fun x => μ (x + ε) * w x) (p2 := fun x => μ (x - ε) * w x)
      (p3 := fun x => μ x * w x) (by fun_prop) (by fun_prop) (by fun_prop) k,
    integral_three (p1 := fun x => μ x * w (x - ε)) (p2 := fun x => μ x * w (x + ε))
      (p3 := fun x => μ x * w x) (by fun_prop) (by fun_prop) (by fun_prop) k, e1, e2]

/-! ## Part 2: the potential witness on the circle (Section 4.5) -/

/-- Translation invariance of the integral of a `2π`-periodic function over `T`. -/
lemma integral_shift_periodic_aux {G : ℝ → ℝ} (hG : Function.Periodic G (2 * π)) (e : ℝ) :
    ∫ θ in (-π)..π, G (θ + e) = ∫ θ in (-π)..π, G θ := by
  rw [intervalIntegral.integral_comp_add_right]
  have h2 := hG.intervalIntegral_add_eq (-π + e) (-π)
  rw [show -π + e + 2 * π = π + e by ring, show -π + 2 * π = π by ring] at h2
  exact h2

/-- Change of variables on the circle: `∫_T u(θ + e) v(θ) dθ = ∫_T u(θ) v(θ - e) dθ`. -/
lemma integral_shift_periodic {u v : ℝ → ℝ} (hup : Function.Periodic u (2 * π))
    (hvp : Function.Periodic v (2 * π)) (e : ℝ) :
    ∫ θ in (-π)..π, u (θ + e) * v θ = ∫ θ in (-π)..π, u θ * v (θ - e) := by
  have hG : Function.Periodic (fun y => u y * v (y - e)) (2 * π) := by
    intro y
    show u (y + 2 * π) * v (y + 2 * π - e) = u y * v (y - e)
    rw [hup y, show y + 2 * π - e = y - e + 2 * π by ring, hvp (y - e)]
  have key := integral_shift_periodic_aux hG e
  simpa using key

/-- **Nonnegativity of the pairing `∫_T μ d(Lh)`** (Section 4.5).  Convention: for a `C²` periodic
test function `μ` and a continuous periodic `h`, the pairing of `μ` with the distribution
`Lh = h'' + h` is, by two integrations by parts on the circle, `∫_T (μ'' + μ) h dθ`.  For `h ∈ H`
and `μ ≥ 0` this pairing is nonnegative. -/
theorem pairing_nonneg {h μ μ' μ'' : ℝ → ℝ} (hh : h ∈ supportClass)
    (hd : ∀ θ, HasDerivAt μ (μ' θ) θ) (hd2 : ∀ θ, HasDerivAt μ' (μ'' θ) θ)
    (hc2 : Continuous μ'') (hper : Function.Periodic μ (2 * π)) (hμ : ∀ θ, 0 ≤ μ θ) :
    0 ≤ ∫ θ in (-π)..π, (μ'' θ + μ θ) * h θ := by
  have hhc := supportClass_continuous hh
  have hhp := supportClass_periodic hh
  have hμc : Continuous μ := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hπ : -π ≤ π := by linarith [Real.pi_pos]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -π) (b := π)).exists_bound_of_continuousOn
    hμc.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩)
  have hM1 : (M + 1) ≠ 0 := by linarith
  refine integral_nonneg_of_second_difference (q := fun θ => μ'' θ + μ θ) (w := h) hπ
    (hc2.add hμc) hhc ?_
  intro c hc
  obtain ⟨δ, hδ, hδb⟩ := second_difference_uniform hd hd2 hc2 (-π) π (half_pos hc)
  have hc' : 0 < c / (2 * (M + 1)) := div_pos hc (by linarith)
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = min (δ / 2) (min 1 (c / (2 * (M + 1)))) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; exact lt_min (by positivity) (lt_min one_pos hc')
  have hεδ : ε < δ := by rw [hεdef]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε1 : ε ≤ 1 := by rw [hεdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hεc : ε ≤ c / (2 * (M + 1)) := by
    rw [hεdef]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hε, fun θ => μ (θ + ε) + μ (θ - ε) - 2 * Real.cos ε * μ θ, by fun_prop, ?_, ?_⟩
  · have e1 := integral_shift_periodic hper hhp ε
    have e2 := integral_shift_periodic hper hhp (-ε)
    simp only [← sub_eq_add_neg, sub_neg_eq_add] at e2
    rw [second_difference_transfer hμc hhc e1 e2]
    apply intervalIntegral.integral_nonneg hπ
    intro θ _
    have key := supportClass_second_difference hh θ ε
    exact mul_nonneg (hμ θ) (by linarith)
  · intro θ hθ
    have h1 := hδb ε hε hεδ θ hθ
    have h2 := Real.cos_bound (x := ε) (by rw [abs_of_pos hε]; exact hε1)
    rw [abs_of_pos hε] at h2
    have hε4 : 0 < ε ^ 4 := by positivity
    have ha : |2 - 2 * Real.cos ε - ε ^ 2| ≤ ε ^ 4 := by
      have h2' := abs_le.mp h2
      rw [abs_le]
      constructor <;> linarith
    have hx : ε * (M + 1) ≤ c / 2 := by
      have h3 := mul_le_mul_of_nonneg_right hεc (by linarith : 0 ≤ M + 1)
      rwa [show c / (2 * (M + 1)) * (M + 1) = c / 2 by field_simp] at h3
    have hsq : ε ^ 2 ≤ ε := by nlinarith
    have hb : ε ^ 2 * M ≤ c / 2 :=
      calc ε ^ 2 * M ≤ ε * M := mul_le_mul_of_nonneg_right hsq hM0
        _ ≤ ε * (M + 1) := by nlinarith
        _ ≤ c / 2 := hx
    have hMθ : |μ θ| ≤ M := hM θ hθ
    have h3 : |(2 - 2 * Real.cos ε - ε ^ 2) * μ θ| ≤ c / 2 * ε ^ 2 := by
      rw [abs_mul]
      calc |2 - 2 * Real.cos ε - ε ^ 2| * |μ θ| ≤ ε ^ 4 * M :=
            mul_le_mul ha hMθ (abs_nonneg _) hε4.le
        _ = ε ^ 2 * (ε ^ 2 * M) := by ring
        _ ≤ ε ^ 2 * (c / 2) := mul_le_mul_of_nonneg_left hb (by positivity)
        _ = c / 2 * ε ^ 2 := by ring
    have e : μ (θ + ε) + μ (θ - ε) - 2 * Real.cos ε * μ θ - ε ^ 2 * (μ'' θ + μ θ)
        = (μ (θ + ε) + μ (θ - ε) - 2 * μ θ - ε ^ 2 * μ'' θ)
          + (2 - 2 * Real.cos ε - ε ^ 2) * μ θ := by ring
    show |μ (θ + ε) + μ (θ - ε) - 2 * Real.cos ε * μ θ - ε ^ 2 * (μ'' θ + μ θ)| ≤ c * ε ^ 2
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)

/-- **Potential witness** (Section 4.5).  Let `h* ∈ H` and let `μ` be a nonnegative periodic
`C²` potential with `Lμ = μ'' + μ = h* - f` and `∫_T μ d(Lh*) = ∫_T (μ'' + μ) h* dθ = 0`.  Then
for every `h ∈ H`, `∫_T (h* - f)(h - h*) dθ = ∫_T μ d(Lh) ≥ 0`, and `h*` minimizes the continuous
squared loss over `H`.  (Continuity of `f` follows from `Lμ = h* - f`.) -/
theorem potential_witness {hstar f μ μ' μ'' : ℝ → ℝ} (hhs : hstar ∈ supportClass)
    (hd : ∀ θ, HasDerivAt μ (μ' θ) θ) (hd2 : ∀ θ, HasDerivAt μ' (μ'' θ) θ)
    (hc2 : Continuous μ'') (hper : Function.Periodic μ (2 * π)) (hμ : ∀ θ, 0 ≤ μ θ)
    (hL : ∀ θ, μ'' θ + μ θ = hstar θ - f θ)
    (hcomp : ∫ θ in (-π)..π, (μ'' θ + μ θ) * hstar θ = 0)
    {h : ℝ → ℝ} (hh : h ∈ supportClass) :
    0 ≤ ∫ θ in (-π)..π, (hstar θ - f θ) * (h θ - hstar θ) ∧
    ∫ θ in (-π)..π, (hstar θ - f θ) ^ 2 ≤ ∫ θ in (-π)..π, (h θ - f θ) ^ 2 := by
  have hsc := supportClass_continuous hhs
  have hhc := supportClass_continuous hh
  have hμc : Continuous μ := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hf : Continuous f := by
    have e : f = fun θ => hstar θ - (μ'' θ + μ θ) := funext fun θ => by rw [hL]; ring
    rw [e]; fun_prop
  have hπ : -π ≤ π := by linarith [Real.pi_pos]
  have hp := pairing_nonneg hh hd hd2 hc2 hper hμ
  simp only [hL] at hp hcomp
  have iA : IntervalIntegrable (fun θ => (hstar θ - f θ) * h θ) volume (-π) π :=
    (by fun_prop : Continuous fun θ => (hstar θ - f θ) * h θ).intervalIntegrable _ _
  have iB : IntervalIntegrable (fun θ => (hstar θ - f θ) * hstar θ) volume (-π) π :=
    (by fun_prop : Continuous fun θ => (hstar θ - f θ) * hstar θ).intervalIntegrable _ _
  have iC : IntervalIntegrable (fun θ => (hstar θ - f θ) ^ 2) volume (-π) π :=
    (by fun_prop : Continuous fun θ => (hstar θ - f θ) ^ 2).intervalIntegrable _ _
  have iD : IntervalIntegrable (fun θ => (hstar θ - f θ) * (h θ - hstar θ)) volume (-π) π :=
    (by fun_prop : Continuous fun θ => (hstar θ - f θ) * (h θ - hstar θ)).intervalIntegrable _ _
  have iD2 : IntervalIntegrable (fun θ => 2 * ((hstar θ - f θ) * (h θ - hstar θ))) volume
      (-π) π := iD.const_mul 2
  have iE : IntervalIntegrable (fun θ => (h θ - f θ) ^ 2) volume (-π) π :=
    (by fun_prop : Continuous fun θ => (h θ - f θ) ^ 2).intervalIntegrable _ _
  have key : ∫ θ in (-π)..π, (hstar θ - f θ) * (h θ - hstar θ)
      = (∫ θ in (-π)..π, (hstar θ - f θ) * h θ) - ∫ θ in (-π)..π, (hstar θ - f θ) * hstar θ := by
    rw [← intervalIntegral.integral_sub iA iB]
    exact intervalIntegral.integral_congr fun θ _ => by ring
  have h1 : 0 ≤ ∫ θ in (-π)..π, (hstar θ - f θ) * (h θ - hstar θ) := by
    rw [key, hcomp]; linarith
  refine ⟨h1, ?_⟩
  have h2 : ∫ θ in (-π)..π, ((hstar θ - f θ) ^ 2 + 2 * ((hstar θ - f θ) * (h θ - hstar θ)))
      ≤ ∫ θ in (-π)..π, (h θ - f θ) ^ 2 := by
    apply intervalIntegral.integral_mono_on hπ (iC.add iD2) iE
    intro θ _
    nlinarith [sq_nonneg (h θ - hstar θ)]
  rw [intervalIntegral.integral_add iC iD2, intervalIntegral.integral_const_mul] at h2
  linarith

/-! ## Part 3: the potential of a locally even profile (Section 4.5) -/

/-- The potential of the contact arc `[-β, β]`: `μ(θ) = ∫_{-β}^θ sin(θ - y) ρ(y) dy`. -/
def arcPotential (ρ : ℝ → ℝ) (β θ : ℝ) : ℝ := ∫ y in (-β)..θ, Real.sin (θ - y) * ρ y

/-- Its derivative: `μ'(θ) = ∫_{-β}^θ cos(θ - y) ρ(y) dy`. -/
def arcPotentialDeriv (ρ : ℝ → ℝ) (β θ : ℝ) : ℝ := ∫ y in (-β)..θ, Real.cos (θ - y) * ρ y

/-- Cosine moment `∫_{-β}^θ cos(y) ρ(y) dy`. -/
def cosMoment (ρ : ℝ → ℝ) (β θ : ℝ) : ℝ := ∫ y in (-β)..θ, Real.cos y * ρ y

/-- Sine moment `∫_{-β}^θ sin(y) ρ(y) dy`. -/
def sinMoment (ρ : ℝ → ℝ) (β θ : ℝ) : ℝ := ∫ y in (-β)..θ, Real.sin y * ρ y

/-- The residual of the reference on a contact neighbourhood: `ρ = A cos θ - f`,
`A = f(β) / cos β`. -/
def evenResidual (f : ℝ → ℝ) (β θ : ℝ) : ℝ := f β / Real.cos β * Real.cos θ - f θ

lemma arcPotential_eq {ρ : ℝ → ℝ} (hρ : Continuous ρ) (β θ : ℝ) :
    arcPotential ρ β θ = Real.sin θ * cosMoment ρ β θ - Real.cos θ * sinMoment ρ β θ := by
  unfold arcPotential cosMoment sinMoment
  have i1 : IntervalIntegrable (fun y => Real.sin θ * (Real.cos y * ρ y)) volume (-β) θ :=
    (by fun_prop : Continuous fun y => Real.sin θ * (Real.cos y * ρ y)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun y => Real.cos θ * (Real.sin y * ρ y)) volume (-β) θ :=
    (by fun_prop : Continuous fun y => Real.cos θ * (Real.sin y * ρ y)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub i1 i2]
  exact intervalIntegral.integral_congr fun y _ => by simp only [Real.sin_sub]; ring

lemma arcPotentialDeriv_eq {ρ : ℝ → ℝ} (hρ : Continuous ρ) (β θ : ℝ) :
    arcPotentialDeriv ρ β θ
      = Real.cos θ * cosMoment ρ β θ + Real.sin θ * sinMoment ρ β θ := by
  unfold arcPotentialDeriv cosMoment sinMoment
  have i1 : IntervalIntegrable (fun y => Real.cos θ * (Real.cos y * ρ y)) volume (-β) θ :=
    (by fun_prop : Continuous fun y => Real.cos θ * (Real.cos y * ρ y)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun y => Real.sin θ * (Real.sin y * ρ y)) volume (-β) θ :=
    (by fun_prop : Continuous fun y => Real.sin θ * (Real.sin y * ρ y)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add i1 i2]
  exact intervalIntegral.integral_congr fun y _ => by simp only [Real.cos_sub]; ring

lemma hasDerivAt_cosMoment {ρ : ℝ → ℝ} (hρ : Continuous ρ) (β θ : ℝ) :
    HasDerivAt (cosMoment ρ β) (Real.cos θ * ρ θ) θ :=
  ((by fun_prop : Continuous fun y => Real.cos y * ρ y).integral_hasStrictDerivAt
    (-β) θ).hasDerivAt

lemma hasDerivAt_sinMoment {ρ : ℝ → ℝ} (hρ : Continuous ρ) (β θ : ℝ) :
    HasDerivAt (sinMoment ρ β) (Real.sin θ * ρ θ) θ :=
  ((by fun_prop : Continuous fun y => Real.sin y * ρ y).integral_hasStrictDerivAt
    (-β) θ).hasDerivAt

/-- `μ' (θ) = ∫_{-β}^θ cos(θ - y) ρ(y) dy`. -/
lemma hasDerivAt_arcPotential {ρ : ℝ → ℝ} (hρ : Continuous ρ) (β θ : ℝ) :
    HasDerivAt (arcPotential ρ β) (arcPotentialDeriv ρ β θ) θ := by
  have hfun : arcPotential ρ β
      = fun θ => Real.sin θ * cosMoment ρ β θ - Real.cos θ * sinMoment ρ β θ :=
    funext (arcPotential_eq hρ β)
  rw [hfun, arcPotentialDeriv_eq hρ]
  convert ((Real.hasDerivAt_sin θ).mul (hasDerivAt_cosMoment hρ β θ)).sub
    ((Real.hasDerivAt_cos θ).mul (hasDerivAt_sinMoment hρ β θ)) using 1
  ring

/-- `μ'' = ρ - μ`, i.e. `L μ = μ'' + μ = ρ`. -/
lemma hasDerivAt_arcPotentialDeriv {ρ : ℝ → ℝ} (hρ : Continuous ρ) (β θ : ℝ) :
    HasDerivAt (arcPotentialDeriv ρ β) (ρ θ - arcPotential ρ β θ) θ := by
  have hfun : arcPotentialDeriv ρ β
      = fun θ => Real.cos θ * cosMoment ρ β θ + Real.sin θ * sinMoment ρ β θ :=
    funext (arcPotentialDeriv_eq hρ β)
  rw [hfun, arcPotential_eq hρ]
  convert ((Real.hasDerivAt_cos θ).mul (hasDerivAt_cosMoment hρ β θ)).add
    ((Real.hasDerivAt_sin θ).mul (hasDerivAt_sinMoment hρ β θ)) using 1
  linear_combination (-ρ θ) * Real.cos_sq_add_sin_sq θ

lemma integral_neg_of_even {g : ℝ → ℝ} (hg : ∀ y, g (-y) = g y) (a b : ℝ) :
    ∫ y in (-b)..(-a), g y = ∫ y in a..b, g y := by
  rw [← intervalIntegral.integral_comp_neg]
  simp only [hg]

lemma integral_neg_of_odd {g : ℝ → ℝ} (hg : ∀ y, g (-y) = -g y) (a b : ℝ) :
    ∫ y in (-b)..(-a), g y = -∫ y in a..b, g y := by
  rw [← intervalIntegral.integral_comp_neg]
  simp only [hg, intervalIntegral.integral_neg]

/-- The potential of an even residual with residual balance and a single sign change
(Section 4.5).  For a continuous even `ρ` with `∫_0^β ρ cos = 0`, `ρ ≤ 0` on `[0, θ₁]` and
`ρ ≥ 0` on `[θ₁, β]`, the potential `μ(θ) = ∫_{-β}^θ sin(θ - y) ρ(y) dy` satisfies
`μ'' + μ = ρ`, `μ(±β) = μ'(±β) = 0` and `μ ≥ 0` on `[-β, β]`. -/
theorem arcPotential_properties {ρ : ℝ → ℝ} {β θ₁ : ℝ} (hβ0 : 0 < β) (hβ : β < π / 2)
    (hρ : Continuous ρ) (heven : ∀ θ, ρ (-θ) = ρ θ)
    (hbal : ∫ θ in (0 : ℝ)..β, ρ θ * Real.cos θ = 0)
    (hneg : ∀ θ ∈ Icc 0 θ₁, ρ θ ≤ 0) (hpos : ∀ θ ∈ Icc θ₁ β, 0 ≤ ρ θ) :
    (∀ θ, HasDerivAt (arcPotential ρ β) (arcPotentialDeriv ρ β θ) θ) ∧
    (∀ θ, HasDerivAt (arcPotentialDeriv ρ β) (ρ θ - arcPotential ρ β θ) θ) ∧
    arcPotential ρ β (-β) = 0 ∧ arcPotentialDeriv ρ β (-β) = 0 ∧
    arcPotential ρ β β = 0 ∧ arcPotentialDeriv ρ β β = 0 ∧
    ∀ θ ∈ Icc (-β) β, 0 ≤ arcPotential ρ β θ := by
  have hgcc : Continuous fun y => Real.cos y * ρ y := by fun_prop
  have hgsc : Continuous fun y => Real.sin y * ρ y := by fun_prop
  have ic : ∀ u v, IntervalIntegrable (fun y => Real.cos y * ρ y) volume u v :=
    fun u v => hgcc.intervalIntegrable u v
  have is : ∀ u v, IntervalIntegrable (fun y => Real.sin y * ρ y) volume u v :=
    fun u v => hgsc.intervalIntegrable u v
  have hgce : ∀ y, (fun y => Real.cos y * ρ y) (-y) = (fun y => Real.cos y * ρ y) y :=
    fun y => by
      show Real.cos (-y) * ρ (-y) = Real.cos y * ρ y
      rw [Real.cos_neg, heven]
  have hgso : ∀ y, (fun y => Real.sin y * ρ y) (-y) = -(fun y => Real.sin y * ρ y) y :=
    fun y => by
      show Real.sin (-y) * ρ (-y) = -(Real.sin y * ρ y)
      rw [Real.sin_neg, heven]; ring
  have hbal' : ∫ y in (0 : ℝ)..β, Real.cos y * ρ y = 0 := by
    refine Eq.trans (intervalIntegral.integral_congr fun y _ => ?_) hbal
    show Real.cos y * ρ y = ρ y * Real.cos y
    ring
  -- the cosine moment vanishes at `0` and `β`, the sine moment at `β` (evenness and balance)
  have hC0 : cosMoment ρ β 0 = 0 := by
    have h := integral_neg_of_even (g := fun y => Real.cos y * ρ y) hgce 0 β
    rw [neg_zero] at h
    exact h.trans hbal'
  have hCβ : cosMoment ρ β β = 0 := by
    have h' : cosMoment ρ β β = cosMoment ρ β 0 + ∫ y in (0 : ℝ)..β, Real.cos y * ρ y :=
      (intervalIntegral.integral_add_adjacent_intervals (ic (-β) 0) (ic 0 β)).symm
    rw [h', hC0, hbal']; ring
  have hSβ : sinMoment ρ β β = 0 := by
    have h := integral_neg_of_odd (g := fun y => Real.sin y * ρ y) hgso (-β) β
    rw [neg_neg] at h
    have h' : sinMoment ρ β β = -sinMoment ρ β β := h
    linarith
  have hCneg : ∀ θ, cosMoment ρ β (-θ) = -cosMoment ρ β θ := by
    intro θ
    have h := integral_neg_of_even (g := fun y => Real.cos y * ρ y) hgce θ β
    have h2 := intervalIntegral.integral_interval_sub_left (ic (-β) β) (ic (-β) θ)
    have h' : cosMoment ρ β (-θ) = cosMoment ρ β β - cosMoment ρ β θ := h.trans h2.symm
    rw [h', hCβ]; ring
  have hSneg : ∀ θ, sinMoment ρ β (-θ) = sinMoment ρ β θ := by
    intro θ
    have h := integral_neg_of_odd (g := fun y => Real.sin y * ρ y) hgso θ β
    have h2 := intervalIntegral.integral_interval_sub_left (is (-β) β) (is (-β) θ)
    have h' : sinMoment ρ β (-θ) = -(sinMoment ρ β β - sinMoment ρ β θ) :=
      h.trans (congrArg Neg.neg h2.symm)
    rw [h', hSβ]; ring
  -- `μ` is even
  have hμeven : ∀ θ, arcPotential ρ β (-θ) = arcPotential ρ β θ := by
    intro θ
    rw [arcPotential_eq hρ, arcPotential_eq hρ, hCneg, hSneg, Real.sin_neg, Real.cos_neg]
    ring
  -- `W = μ' cos + μ sin` is the cosine moment; it is `≤ 0` on `[0, β]`
  have hCle : ∀ θ ∈ Icc 0 β, cosMoment ρ β θ ≤ 0 := by
    intro θ hθ
    have hcos : ∀ y ∈ Icc 0 β, 0 ≤ Real.cos y := fun y hy =>
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hy.1, Real.pi_pos], by linarith [hy.2]⟩
    rcases le_total θ θ₁ with h | h
    · have h1 : cosMoment ρ β θ = cosMoment ρ β 0 + ∫ y in (0 : ℝ)..θ, Real.cos y * ρ y :=
        (intervalIntegral.integral_add_adjacent_intervals (ic (-β) 0) (ic 0 θ)).symm
      have h2 : 0 ≤ ∫ y in (0 : ℝ)..θ, -(Real.cos y * ρ y) :=
        intervalIntegral.integral_nonneg hθ.1 fun y hy =>
          neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hcos y ⟨hy.1, hy.2.trans hθ.2⟩)
            (hneg y ⟨hy.1, hy.2.trans h⟩))
      rw [intervalIntegral.integral_neg] at h2
      rw [h1, hC0]; linarith
    · have h1 : cosMoment ρ β β = cosMoment ρ β θ + ∫ y in θ..β, Real.cos y * ρ y :=
        (intervalIntegral.integral_add_adjacent_intervals (ic (-β) θ) (ic θ β)).symm
      have h2 : 0 ≤ ∫ y in θ..β, Real.cos y * ρ y :=
        intervalIntegral.integral_nonneg hθ.2 fun y hy =>
          mul_nonneg (hcos y ⟨hθ.1.trans hy.1, hy.2⟩) (hpos y ⟨h.trans hy.1, hy.2⟩)
      rw [hCβ] at h1; linarith
  have hμβ : arcPotential ρ β β = 0 := by rw [arcPotential_eq hρ, hCβ, hSβ]; ring
  have hμ'β : arcPotentialDeriv ρ β β = 0 := by rw [arcPotentialDeriv_eq hρ, hCβ, hSβ]; ring
  -- `(μ / cos)' = W / cos² ≤ 0` on `[0, β]` and `μ(β) = 0`, hence `μ ≥ 0` on `[0, β]`
  have hpos0 : ∀ θ ∈ Icc 0 β, 0 ≤ arcPotential ρ β θ := by
    have hcospos : ∀ θ ∈ Icc 0 β, 0 < Real.cos θ := fun θ hθ =>
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
    have hφd : ∀ θ ∈ Icc 0 β, HasDerivAt (fun θ => arcPotential ρ β θ / Real.cos θ)
        (cosMoment ρ β θ / Real.cos θ ^ 2) θ := by
      intro θ hθ
      have h := (hasDerivAt_arcPotential hρ β θ).div (Real.hasDerivAt_cos θ) (hcospos θ hθ).ne'
      convert h using 1
      rw [arcPotentialDeriv_eq hρ, arcPotential_eq hρ]
      congr 1
      linear_combination (-cosMoment ρ β θ) * Real.cos_sq_add_sin_sq θ
    have hanti : AntitoneOn (fun θ => arcPotential ρ β θ / Real.cos θ) (Icc 0 β) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 β)
      · exact fun θ hθ => (hφd θ hθ).continuousAt.continuousWithinAt
      · exact fun θ hθ =>
          (hφd θ (interior_subset hθ)).differentiableAt.differentiableWithinAt
      · intro θ hθ
        have hθ' := interior_subset hθ
        rw [(hφd θ hθ').deriv]
        exact div_nonpos_of_nonpos_of_nonneg (hCle θ hθ') (sq_nonneg _)
    intro θ hθ
    have h' : arcPotential ρ β β / Real.cos β ≤ arcPotential ρ β θ / Real.cos θ :=
      hanti hθ (right_mem_Icc.mpr hβ0.le) hθ.2
    rw [hμβ, zero_div] at h'
    have h3 := mul_nonneg h' (hcospos θ hθ).le
    rwa [div_mul_cancel₀ _ (hcospos θ hθ).ne'] at h3
  refine ⟨hasDerivAt_arcPotential hρ β, hasDerivAt_arcPotentialDeriv hρ β, ?_, ?_, hμβ, hμ'β,
    ?_⟩
  · unfold arcPotential; simp
  · unfold arcPotentialDeriv; simp
  · intro θ hθ
    rcases le_total 0 θ with h | h
    · exact hpos0 θ ⟨h, hθ.2⟩
    · rw [← hμeven θ]; exact hpos0 (-θ) ⟨by linarith, by linarith [hθ.1]⟩

/-- **The even-profile potential** (Section 4.5).  Let `0 < β < π/2`, `f` continuous and even,
`A = f(β)/cos β` and `ρ = A cos θ - f` the residual of the reference on the contact neighbourhood
`[-β, β]`.  Assume the residual balance `∫_0^β ρ cos θ dθ = 0` and a single sign change: `ρ ≤ 0`
on `[0, θ₁]` and `ρ ≥ 0` on `[θ₁, β]` (the position of `θ₁` is not needed).  Then
`μ(θ) = ∫_{-β}^θ sin(θ - y) ρ(y) dy` satisfies `μ' (θ) = ∫_{-β}^θ cos(θ - y) ρ(y) dy`,
`μ'' + μ = ρ`, `μ(±β) = 0`, `μ'(±β) = 0`, and `μ ≥ 0` on `[-β, β]`. -/
theorem even_profile_potential {f : ℝ → ℝ} {β θ₁ : ℝ} (hβ0 : 0 < β) (hβ : β < π / 2)
    (hf : Continuous f) (heven : ∀ θ, f (-θ) = f θ)
    (hbal : ∫ θ in (0 : ℝ)..β, evenResidual f β θ * Real.cos θ = 0)
    (hneg : ∀ θ ∈ Icc 0 θ₁, evenResidual f β θ ≤ 0)
    (hpos : ∀ θ ∈ Icc θ₁ β, 0 ≤ evenResidual f β θ) :
    (∀ θ, HasDerivAt (arcPotential (evenResidual f β) β)
      (arcPotentialDeriv (evenResidual f β) β θ) θ) ∧
    (∀ θ, HasDerivAt (arcPotentialDeriv (evenResidual f β) β)
      (evenResidual f β θ - arcPotential (evenResidual f β) β θ) θ) ∧
    arcPotential (evenResidual f β) β (-β) = 0 ∧
    arcPotentialDeriv (evenResidual f β) β (-β) = 0 ∧
    arcPotential (evenResidual f β) β β = 0 ∧
    arcPotentialDeriv (evenResidual f β) β β = 0 ∧
    ∀ θ ∈ Icc (-β) β, 0 ≤ arcPotential (evenResidual f β) β θ := by
  have hρ : Continuous (evenResidual f β) := by
    show Continuous fun θ => f β / Real.cos β * Real.cos θ - f θ
    fun_prop
  have hρe : ∀ θ, evenResidual f β (-θ) = evenResidual f β θ := fun θ => by
    unfold evenResidual
    rw [Real.cos_neg, heven]
  exact arcPotential_properties hβ0 hβ hρ hρe hbal hneg hpos

/-! ## Part 4: the interval witness (Section 4.2) -/

/-- A continuous function vanishing outside `(a, b)` has the same integral over any larger
interval. -/
lemma integral_eq_of_zero_outside {G : ℝ → ℝ} (hG : Continuous G) {a b ℓ r : ℝ}
    (hz : ∀ x, x ≤ a ∨ b ≤ x → G x = 0) (hℓ : ℓ ≤ a) (hr : b ≤ r) :
    ∫ x in ℓ..r, G x = ∫ x in a..b, G x := by
  have i : ∀ u v, IntervalIntegrable G volume u v := fun u v => hG.intervalIntegrable u v
  rw [← intervalIntegral.integral_add_adjacent_intervals (i ℓ a) (i a r),
    ← intervalIntegral.integral_add_adjacent_intervals (i a b) (i b r)]
  have h1 : ∫ x in ℓ..a, G x = 0 := by
    have e : ∫ x in ℓ..a, G x = ∫ _x in ℓ..a, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hℓ] at hx
      exact hz x (Or.inl hx.2)
    rw [e]; simp
  have h3 : ∫ x in b..r, G x = 0 := by
    have e : ∫ x in b..r, G x = ∫ _x in b..r, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hr] at hx
      exact hz x (Or.inr hx.1)
    rw [e]; simp
  rw [h1, h3]; ring

lemma integral_shift_compact_aux {G : ℝ → ℝ} (hG : Continuous G) {a b ℓ r e : ℝ}
    (hz : ∀ x, x ≤ a ∨ b ≤ x → G x = 0) (h1 : ℓ + |e| ≤ a) (h2 : b ≤ r - |e|) :
    ∫ x in ℓ..r, G (x + e) = ∫ x in ℓ..r, G x := by
  rw [intervalIntegral.integral_comp_add_right,
    integral_eq_of_zero_outside hG hz (by linarith [le_abs_self e])
      (by linarith [neg_abs_le e]),
    ← integral_eq_of_zero_outside hG hz (ℓ := ℓ) (r := r) (by linarith [abs_nonneg e])
      (by linarith [abs_nonneg e])]

/-- Change of variables for a factor supported well inside the interval:
`∫ u(x + e) w(x) dx = ∫ u(x) w(x - e) dx`. -/
lemma integral_shift_compact {u w : ℝ → ℝ} (hu : Continuous u) (hw : Continuous w)
    {a b ℓ r e : ℝ} (hz : ∀ x, x ≤ a ∨ b ≤ x → u x = 0) (h1 : ℓ + |e| ≤ a)
    (h2 : b ≤ r - |e|) :
    ∫ x in ℓ..r, u (x + e) * w x = ∫ x in ℓ..r, u x * w (x - e) := by
  have hG : Continuous fun y => u y * w (y - e) := by fun_prop
  have hGz : ∀ x, x ≤ a ∨ b ≤ x → (fun y => u y * w (y - e)) x = 0 := fun x hx => by
    show u x * w (x - e) = 0
    rw [hz x hx, zero_mul]
  have key := integral_shift_compact_aux hG hGz h1 h2
  simpa using key

/-- **Nonnegativity of the pairing with a convex function** (Section 4.2).  For `v` convex and
continuous on `I = [ℓ, r_I]` and a nonnegative `C²` potential `μ` vanishing outside `[a, b]`,
`ℓ < a`, `b < r_I`: `∫_I μ'' v ≥ 0`, i.e. the pairing of `μ` with the measure `v''` is
nonnegative. -/
theorem convex_pairing_nonneg {v μ μ' μ'' : ℝ → ℝ} {ℓ rI a b : ℝ}
    (hvc : ContinuousOn v (Icc ℓ rI)) (hvx : ConvexOn ℝ (Icc ℓ rI) v)
    (hd : ∀ x, HasDerivAt μ (μ' x) x) (hd2 : ∀ x, HasDerivAt μ' (μ'' x) x)
    (hc2 : Continuous μ'') (hμ : ∀ x, 0 ≤ μ x) (hsupp : ∀ x, x ∉ Icc a b → μ x = 0)
    (hℓa : ℓ < a) (hbr : b < rI) :
    0 ≤ ∫ x in ℓ..rI, μ'' x * v x := by
  rcases lt_or_ge b a with hba | hab
  · -- empty support: `μ = 0`
    have h0 : μ = fun _ => 0 := funext fun x => hsupp x (fun hx => by linarith [hx.1, hx.2])
    have h1 : μ' = fun _ => 0 := funext fun x => by
      have h := hd x
      rw [h0] at h
      exact h.unique (hasDerivAt_const x 0)
    have h2 : ∀ x, μ'' x = 0 := fun x => by
      have h := hd2 x
      rw [h1] at h
      exact h.unique (hasDerivAt_const x 0)
    simp [h2]
  · have hℓr : ℓ ≤ rI := by linarith
    have hμc : Continuous μ := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
    -- continuous extension of `v`
    obtain ⟨vt, hvtdef⟩ : ∃ vt : ℝ → ℝ, vt = fun x => v (max ℓ (min rI x)) := ⟨_, rfl⟩
    have hvtc : Continuous vt := by
      rw [hvtdef]
      exact hvc.comp_continuous (by fun_prop)
        (fun x => ⟨le_max_left _ _, max_le hℓr (min_le_left _ _)⟩)
    have hvt_eq : ∀ x ∈ Icc ℓ rI, vt x = v x := fun x hx => by
      rw [hvtdef]
      show v (max ℓ (min rI x)) = v x
      rw [min_eq_right hx.2, max_eq_right hx.1]
    have hI : ∫ x in ℓ..rI, μ'' x * v x = ∫ x in ℓ..rI, μ'' x * vt x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hℓr] at hx
      show μ'' x * v x = μ'' x * vt x
      rw [hvt_eq x hx]
    rw [hI]
    refine integral_nonneg_of_second_difference (q := μ'') (w := vt) hℓr hc2 hvtc ?_
    intro c hc
    obtain ⟨δ, hδ, hδb⟩ := second_difference_uniform hd hd2 hc2 ℓ rI hc
    obtain ⟨ε, hεdef⟩ : ∃ ε, ε = min (δ / 2) (min ((a - ℓ) / 2) ((rI - b) / 2)) := ⟨_, rfl⟩
    have hε : 0 < ε := by
      rw [hεdef]; exact lt_min (by positivity) (lt_min (by linarith) (by linarith))
    have hεδ : ε < δ := by rw [hεdef]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hεa : ε ≤ (a - ℓ) / 2 := by
      rw [hεdef]; exact (min_le_right _ _).trans (min_le_left _ _)
    have hεb : ε ≤ (rI - b) / 2 := by
      rw [hεdef]; exact (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨ε, hε, fun x => μ (x + ε) + μ (x - ε) - 2 * μ x, by fun_prop, ?_,
      fun x hx => hδb ε hε hεδ x hx⟩
    have hz : ∀ x, x ≤ (ℓ + a) / 2 ∨ (b + rI) / 2 ≤ x → μ x = 0 := by
      intro x hx
      apply hsupp
      intro hx'
      rcases hx with h | h
      · linarith [hx'.1]
      · linarith [hx'.2]
    have e1 := integral_shift_compact (e := ε) hμc hvtc (ℓ := ℓ) (r := rI) hz
      (by rw [abs_of_pos hε]; linarith) (by rw [abs_of_pos hε]; linarith)
    have e2 := integral_shift_compact (e := -ε) hμc hvtc (ℓ := ℓ) (r := rI) hz
      (by rw [abs_neg, abs_of_pos hε]; linarith) (by rw [abs_neg, abs_of_pos hε]; linarith)
    simp only [← sub_eq_add_neg, sub_neg_eq_add] at e2
    have e3 := second_difference_transfer (k := 2) hμc hvtc e1 e2
    rw [e3]
    apply intervalIntegral.integral_nonneg hℓr
    intro x hx
    by_cases hxab : x ∈ Icc a b
    · have hx1 : x - ε ∈ Icc ℓ rI := ⟨by linarith [hxab.1], by linarith [hxab.2]⟩
      have hx2 : x + ε ∈ Icc ℓ rI := ⟨by linarith [hxab.1], by linarith [hxab.2]⟩
      have hcv := hvx.2 hx1 hx2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)
      simp only [smul_eq_mul] at hcv
      rw [show (1 / 2 : ℝ) * (x - ε) + 1 / 2 * (x + ε) = x by ring] at hcv
      rw [hvt_eq _ hx1, hvt_eq _ hx2, hvt_eq _ hx]
      exact mul_nonneg (hμ x) (by linarith)
    · rw [hsupp x hxab, zero_mul]

/-- **Interval potential witness** (Section 4.2, the argument of Lemma 1).  Let `h* ∈ C(I)`,
`g` continuous on `I`, and `μ` a nonnegative `C²` potential supported in `[a, b] ⊂ int I` with
`μ'' = h* - g` on `I` and `∫_I μ'' h* = 0`.  Then `h*` minimizes the squared loss over `C(I)`. -/
theorem interval_potential_witness {hstar g μ μ' μ'' : ℝ → ℝ} {ℓ rI a b : ℝ}
    (hhs : hstar ∈ convexClass ℓ rI) (hg : ContinuousOn g (Icc ℓ rI))
    (hd : ∀ x, HasDerivAt μ (μ' x) x) (hd2 : ∀ x, HasDerivAt μ' (μ'' x) x)
    (hc2 : Continuous μ'') (hμ : ∀ x, 0 ≤ μ x) (hsupp : ∀ x, x ∉ Icc a b → μ x = 0)
    (hℓa : ℓ < a) (hab : a ≤ b) (hbr : b < rI)
    (hL : ∀ x ∈ Icc ℓ rI, μ'' x = hstar x - g x)
    (hcomp : ∫ x in ℓ..rI, μ'' x * hstar x = 0)
    {h : ℝ → ℝ} (hh : h ∈ convexClass ℓ rI) :
    sqLoss g ℓ rI hstar ≤ sqLoss g ℓ rI h := by
  have hℓr : ℓ ≤ rI := by linarith
  have hp := convex_pairing_nonneg hh.1 hh.2 hd hd2 hc2 hμ hsupp hℓa hbr
  have iA : IntervalIntegrable (fun x => (hstar x - g x) ^ 2) volume ℓ rI :=
    ((hhs.1.sub hg).pow 2).intervalIntegrable_of_Icc hℓr
  have iB : IntervalIntegrable (fun x => μ'' x * h x) volume ℓ rI :=
    (hc2.continuousOn.mul hh.1).intervalIntegrable_of_Icc hℓr
  have iC : IntervalIntegrable (fun x => μ'' x * hstar x) volume ℓ rI :=
    (hc2.continuousOn.mul hhs.1).intervalIntegrable_of_Icc hℓr
  have iB2 : IntervalIntegrable (fun x => 2 * (μ'' x * h x)) volume ℓ rI := iB.const_mul 2
  have iC2 : IntervalIntegrable (fun x => 2 * (μ'' x * hstar x)) volume ℓ rI := iC.const_mul 2
  have iBC : IntervalIntegrable (fun x => 2 * (μ'' x * h x) - 2 * (μ'' x * hstar x)) volume
      ℓ rI := iB2.sub iC2
  have iD : IntervalIntegrable (fun x => (h x - g x) ^ 2) volume ℓ rI :=
    ((hh.1.sub hg).pow 2).intervalIntegrable_of_Icc hℓr
  have hmono : ∫ x in ℓ..rI, ((hstar x - g x) ^ 2
      + (2 * (μ'' x * h x) - 2 * (μ'' x * hstar x))) ≤ ∫ x in ℓ..rI, (h x - g x) ^ 2 := by
    apply intervalIntegral.integral_mono_on hℓr (iA.add iBC) iD
    intro x hx
    rw [hL x hx]
    nlinarith [sq_nonneg (h x - hstar x)]
  rw [intervalIntegral.integral_add iA iBC, intervalIntegral.integral_sub iB2 iC2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcomp] at hmono
  unfold sqLoss
  linarith

/-- **The moment equations (19) give the endpoint conditions** (Section 4.2).  For a continuous
residual `ρ` with `∫_a^b ρ = 0` and `∫_a^b x ρ(x) dx = 0`, the double integral
`μ(x) = ∫_a^x (x - y) ρ(y) dy` has `μ' (x) = ∫_a^x ρ`, `μ'' = ρ`, and `μ`, `μ'` vanish at both
`a` and `b`. -/
theorem moment_potential {ρ : ℝ → ℝ} (hρ : Continuous ρ) {a b : ℝ}
    (h0 : ∫ x in a..b, ρ x = 0) (h1 : ∫ x in a..b, x * ρ x = 0) :
    (∀ x, HasDerivAt (fun x => ∫ y in a..x, (x - y) * ρ y) (∫ y in a..x, ρ y) x) ∧
    (∀ x, HasDerivAt (fun x => ∫ y in a..x, ρ y) (ρ x) x) ∧
    (∫ y in a..a, (a - y) * ρ y) = 0 ∧ (∫ y in a..a, ρ y) = 0 ∧
    (∫ y in a..b, (b - y) * ρ y) = 0 ∧ (∫ y in a..b, ρ y) = 0 := by
  have hρ1 : Continuous fun y => y * ρ y := by fun_prop
  have key : ∀ x, ∫ y in a..x, (x - y) * ρ y
      = x * (∫ y in a..x, ρ y) - ∫ y in a..x, y * ρ y := by
    intro x
    have i1 : IntervalIntegrable (fun y => x * ρ y) volume a x :=
      (by fun_prop : Continuous fun y => x * ρ y).intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub i1
      (hρ1.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun y _ => by ring
  have hR : ∀ x, HasDerivAt (fun u => ∫ y in a..u, ρ y) (ρ x) x := fun x =>
    (hρ.integral_hasStrictDerivAt a x).hasDerivAt
  have hM : ∀ x, HasDerivAt (fun u => ∫ y in a..u, y * ρ y) (x * ρ x) x := fun x =>
    (hρ1.integral_hasStrictDerivAt a x).hasDerivAt
  refine ⟨fun x => ?_, hR, by simp, by simp, by rw [key, h0, h1]; ring, h0⟩
  have hfun : (fun x => ∫ y in a..x, (x - y) * ρ y)
      = fun u => u * (∫ y in a..u, ρ y) - ∫ y in a..u, y * ρ y := funext key
  rw [hfun]
  convert ((hasDerivAt_id' x).mul (hR x)).sub (hM x) using 1
  ring

end

end PredictConvexFitLoss

#print axioms PredictConvexFitLoss.supportClass_second_difference
#print axioms PredictConvexFitLoss.supportClass_nodal_constraints
#print axioms PredictConvexFitLoss.supportClass_L_nonneg_of_smooth
#print axioms PredictConvexFitLoss.pairing_nonneg
#print axioms PredictConvexFitLoss.potential_witness
#print axioms PredictConvexFitLoss.arcPotential_properties
#print axioms PredictConvexFitLoss.even_profile_potential
#print axioms PredictConvexFitLoss.convex_pairing_nonneg
#print axioms PredictConvexFitLoss.interval_potential_witness
#print axioms PredictConvexFitLoss.moment_potential
