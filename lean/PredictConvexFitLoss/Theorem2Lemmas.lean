/-
Auxiliary lemmas for Theorem 2 (the angular law, eq. (12)).

Contents (all for a fixed parameter value; the limit t -> 0+ is taken in `Theorem2.lean`):
* two-sided bounds for `arctan`, and the transfer of the uniform remainder condition from the
  angle `θ` to the chart variable `x = tan θ` (`chart_remainder`);
* uniform control of a rescaled family on a window `[-R r_t, R r_t]` with an arbitrary window
  constant `R ≥ 1` (`window_control`);
* `L^p` versions of the rescaled Lemma 1 (`scaled_lower_p`, `scaled_model_loss_p`), positivity of
  `E_{m,p}` (`modelLoss_pos`), the convexity inequality for `|.|^p` (`abs_add_rpow_le`);
* the fixed-t lower bound for every member of the class `H` (`angular_lower`);
* the sine replacement `sineRepl` and the fixed-t upper bound for its loss (`angular_upper`).
-/
import PredictConvexFitLoss.SupportFunctions

open MeasureTheory Set Filter Topology
open scoped Real

namespace PredictConvexFitLoss

noncomputable section

/-! ## Bounds for arctan -/

lemma arctan_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, Real.arctan_zero]
  · have h1 : 0 < Real.arctan x := Real.arctan_pos.mpr h
    have h2 := Real.lt_tan h1 (Real.arctan_lt_pi_div_two x)
    rw [Real.tan_arctan] at h2
    exact h2.le

lemma div_le_arctan_of_nonneg {x : ℝ} (hx : 0 ≤ x) : x / (1 + x ^ 2) ≤ Real.arctan x := by
  have h0 : 0 ≤ Real.arctan x := Real.arctan_nonneg.mpr hx
  have hs := sqrt_one_add_sq_pos x
  have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hs1 : 1 ≤ Real.sqrt (1 + x ^ 2) := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg x])
  have h1 : Real.sin (Real.arctan x) ≤ Real.arctan x := Real.sin_le h0
  have h2 : x / (1 + x ^ 2) ≤ Real.sin (Real.arctan x) := by
    rw [Real.sin_arctan]
    exact div_le_div_of_nonneg_left hx hs (by nlinarith)
  exact h2.trans h1

lemma abs_arctan (x : ℝ) : |Real.arctan x| = Real.arctan |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.arctan_nonneg.mpr h)]
  · have h1 : 0 ≤ Real.arctan (-x) := Real.arctan_nonneg.mpr (neg_nonneg.mpr h)
    rw [abs_of_nonpos h, Real.arctan_neg]
    rw [Real.arctan_neg] at h1
    rw [abs_of_nonpos (by linarith)]

lemma abs_arctan_le (x : ℝ) : |Real.arctan x| ≤ |x| := by
  rw [abs_arctan]; exact arctan_le_self_of_nonneg (abs_nonneg x)

lemma abs_div_le_abs_arctan (x : ℝ) : |x| / (1 + x ^ 2) ≤ |Real.arctan x| := by
  rw [abs_arctan]
  have := div_le_arctan_of_nonneg (abs_nonneg x)
  rwa [sq_abs] at this

/-! ## The remainder condition in the chart -/

set_option maxHeartbeats 1600000 in
/-- The uniform remainder condition for `q_t = f_t'' + f_t` in the angle `θ` implies the same
condition for the chart curvature `q_t(arctan x) / (1 + x^2)^(3/2)` in the chart variable `x`. -/
lemma chart_remainder {f f'' : ℝ → ℝ → ℝ} {t0 κ lam : ℝ} {m : ℕ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hrem : ∀ η > 0, ∃ δ ∈ Ioo 0 t0, ∀ t θ : ℝ, 0 ≤ t → t < δ → |θ| < δ →
      |f'' t θ + f t θ - (-κ * t + lam * θ ^ (2 * m))| ≤ η * (t + |θ| ^ (2 * m))) :
    ∀ η > 0, ∃ δ ∈ Ioo 0 t0, ∀ t x : ℝ, 0 ≤ t → t < δ → |x| < δ →
      |(f'' t (Real.arctan x) + f t (Real.arctan x)) / (1 + x ^ 2) ^ (3 / 2 : ℝ)
        - (-κ * t + lam * x ^ (2 * m))| ≤ η * (t + |x| ^ (2 * m)) := by
  intro η hη
  obtain ⟨δ1, hδ1, h1⟩ := hrem (η / 3) (by positivity)
  set μ : ℝ := min (η / (3 * κ)) (η / (3 * lam)) with hμ
  have hμpos : 0 < μ := lt_min (by positivity) (by positivity)
  have hucont : Continuous fun x : ℝ => 1 / (1 + x ^ 2) ^ (2 * m + 2) :=
    continuous_const.div (by fun_prop) (fun x => by positivity)
  obtain ⟨δ2, hδ2, h2⟩ := Metric.continuousAt_iff.mp (hucont.continuousAt (x := 0)) μ hμpos
  refine ⟨min δ1 δ2, ⟨lt_min hδ1.1 hδ2, (min_le_left _ _).trans_lt hδ1.2⟩,
    fun t x ht htδ hxδ => ?_⟩
  have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have h1le : (1 : ℝ) ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
  set P : ℝ := (1 + x ^ 2) ^ (3 / 2 : ℝ) with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow h1le (by norm_num)
  have hP0 : 0 < P := by linarith
  have hP2 : P ≤ (1 + x ^ 2) ^ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le h1le (by norm_num : (3 / 2 : ℝ) ≤ 2)
    rwa [Real.rpow_two] at this
  set c : ℝ := 1 / P with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by rw [hc, div_le_one hP0]; exact hP1
  set u : ℝ := 1 / (1 + x ^ 2) ^ (2 * m + 2) with hu
  have hu1 : 1 - u < μ := by
    have h3 := h2 (x := x) (by
      rw [Real.dist_eq, sub_zero]; exact lt_of_lt_of_le hxδ (min_le_right _ _))
    rw [Real.dist_eq] at h3
    have h4 := (abs_lt.mp h3).1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, one_pow,
      div_one] at h4
    simp only [hu]
    linarith
  set θ : ℝ := Real.arctan x with hθ
  have hθx : |θ| ≤ |x| := abs_arctan_le x
  have hθN : θ ^ (2 * m) = |θ| ^ (2 * m) := (Even.pow_abs (even_two_mul m) θ).symm
  have hxN : x ^ (2 * m) = |x| ^ (2 * m) := (Even.pow_abs (even_two_mul m) x).symm
  set y : ℝ := |x| ^ (2 * m) with hy
  set w : ℝ := |θ| ^ (2 * m) with hw
  have hy0 : 0 ≤ y := by positivity
  have hw0 : 0 ≤ w := by positivity
  have hwy : w ≤ y := pow_le_pow_left₀ (abs_nonneg θ) hθx _
  have huy : u * y ≤ c * w := by
    have e : u * y = 1 / (1 + x ^ 2) ^ 2 * (|x| / (1 + x ^ 2)) ^ (2 * m) := by
      simp only [hu, hy]
      rw [div_pow, pow_add]
      field_simp
    have hc2 : 1 / (1 + x ^ 2) ^ 2 ≤ c := one_div_le_one_div_of_le hP0 hP2
    have h5 : (|x| / (1 + x ^ 2)) ^ (2 * m) ≤ w :=
      pow_le_pow_left₀ (by positivity) (abs_div_le_abs_arctan x) _
    rw [e]
    exact mul_le_mul hc2 h5 (by positivity) hc0.le
  set e : ℝ := f'' t θ + f t θ - (-κ * t + lam * θ ^ (2 * m)) with he
  have hθδ : |θ| < δ1 := lt_of_le_of_lt hθx (lt_of_lt_of_le hxδ (min_le_left _ _))
  have heb : |e| ≤ η / 3 * (t + w) := by
    have := h1 t θ ht (lt_of_lt_of_le htδ (min_le_left _ _)) hθδ
    exact this
  have key : (f'' t θ + f t θ) / P - (-κ * t + lam * x ^ (2 * m))
      = c * e + κ * t * (1 - c) - lam * (y - c * w) := by
    simp only [he, hc]
    rw [hxN, hθN]
    ring
  rw [key]
  have hη3 : 0 ≤ η / 3 := by positivity
  have T1 : |c * e| ≤ η / 3 * (t + y) := by
    rw [abs_mul, abs_of_pos hc0]
    have h6 : c * |e| ≤ 1 * (η / 3 * (t + w)) :=
      mul_le_mul hc1 heb (abs_nonneg _) zero_le_one
    have h7 : η / 3 * (t + w) ≤ η / 3 * (t + y) :=
      mul_le_mul_of_nonneg_left (by linarith) hη3
    linarith
  have hμκ : κ * μ ≤ η / 3 := by
    have h8 : κ * μ ≤ κ * (η / (3 * κ)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hκ.le
    have h9 : κ * (η / (3 * κ)) = η / 3 := by field_simp
    linarith
  have hμl : lam * μ ≤ η / 3 := by
    have h8 : lam * μ ≤ lam * (η / (3 * lam)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hlam.le
    have h9 : lam * (η / (3 * lam)) = η / 3 := by field_simp
    linarith
  have hcu : 1 - c ≤ μ := by
    have h10 : u ≤ c := by
      have h11 : u ≤ 1 / (1 + x ^ 2) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1le (by omega))
      exact h11.trans (one_div_le_one_div_of_le hP0 hP2)
    linarith
  have T2a : 0 ≤ κ * t * (1 - c) := mul_nonneg (mul_nonneg hκ.le ht) (by linarith)
  have T2b : κ * t * (1 - c) ≤ η / 3 * t := by
    have h12 : κ * t * (1 - c) ≤ κ * t * μ :=
      mul_le_mul_of_nonneg_left hcu (mul_nonneg hκ.le ht)
    have h13 : κ * t * μ = κ * μ * t := by ring
    have h14 : κ * μ * t ≤ η / 3 * t := mul_le_mul_of_nonneg_right hμκ ht
    linarith
  have hcw : c * w ≤ w := by
    have := mul_le_mul_of_nonneg_right hc1 hw0
    linarith
  have T3a : 0 ≤ lam * (y - c * w) := mul_nonneg hlam.le (by linarith)
  have T3b : lam * (y - c * w) ≤ η / 3 * y := by
    have h15 : y - c * w ≤ y * μ := by
      have h16 : y * (1 - u) ≤ y * μ := mul_le_mul_of_nonneg_left hu1.le hy0
      linarith
    have h17 : lam * (y - c * w) ≤ lam * (y * μ) := mul_le_mul_of_nonneg_left h15 hlam.le
    have h18 : lam * (y * μ) = lam * μ * y := by ring
    have h19 : lam * μ * y ≤ η / 3 * y := mul_le_mul_of_nonneg_right hμl hy0
    linarith
  have T1' := abs_le.mp T1
  rw [abs_le]
  constructor
  · linarith only [T1'.1, T2a, T3b, mul_nonneg hη.le ht, mul_nonneg hη.le hy0]
  · linarith only [T1'.2, T2b, T3a, mul_nonneg hη.le ht, mul_nonneg hη.le hy0]

/-! ## Uniform control on a window with arbitrary window constant -/

set_option maxHeartbeats 1600000 in
/-- Analogue of the first part of `eventually_control` with an arbitrary window constant `R ≥ 1`
and a prescribed bound `ρ` on the window half-width: for all sufficiently small `t > 0`,
`R r_t ≤ ρ` and `g_t` minus its affine part is within `η d_t` of `d_t psi_m(x / r_t)` on
`[-R r_t, R r_t]`. -/
lemma window_control {g g' q : ℝ → ℝ → ℝ} {t0 κ lam : ℝ} {m : ℕ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hm : 1 ≤ m)
    (hd : ∀ t ∈ Ico 0 t0, ∀ x, HasDerivAt (g t) (g' t x) x)
    (hd2 : ∀ t ∈ Ico 0 t0, ∀ x, HasDerivAt (g' t) (q t x) x)
    (hrem : ∀ η > 0, ∃ δ ∈ Ioo 0 t0, ∀ t x : ℝ, 0 ≤ t → t < δ → |x| < δ →
      |q t x - (-κ * t + lam * x ^ (2 * m))| ≤ η * (t + |x| ^ (2 * m)))
    {R : ℝ} (hR1 : 1 ≤ R) {ρ : ℝ} (hρ0 : 0 < ρ) {η : ℝ} (hη : 0 < η) :
    ∃ t1 > 0, ∀ t, 0 < t → t < t1 →
      t < t0 ∧ R * rScale m κ lam t ≤ ρ ∧
      ∀ x ∈ Icc (-(R * rScale m κ lam t)) (R * rScale m κ lam t),
        |g t x - g t 0 - g' t 0 * x - dScale m κ lam t * psi m (x / rScale m κ lam t)|
            ≤ η * dScale m κ lam t := by
  have hR0 : 0 < R := by linarith
  have hσ := sigma_pos (m := m) hκ hlam
  set σ := sigma m κ lam with hσdef
  have hσpow : σ ^ (2 * m) = (2 * (m : ℝ) + 1) * κ / lam := sigma_pow hm hκ hlam
  set K1 : ℝ := 1 + R ^ (2 * m) * σ ^ (2 * m) with hK1
  have hK1pos : 0 < K1 := by positivity
  set cc : ℝ := 2 * ((m : ℝ) + 1) / κ with hcc
  have hccpos : 0 < cc := by positivity
  set η1 : ℝ := η / (K1 * R ^ 2 * cc) with hη1
  have hη1pos : 0 < η1 := by positivity
  obtain ⟨δ1, hδ1, hrem1⟩ := hrem η1 hη1pos
  set δm : ℝ := min δ1 ρ with hδm
  have hδmpos : 0 < δm := lt_min hδ1.1 hρ0
  set ρ' : ℝ := δm / R with hρ'
  have hρ'pos : 0 < ρ' := by positivity
  refine ⟨min δ1 (ρ' ^ (2 * m) / σ ^ (2 * m)), lt_min hδ1.1 (by positivity),
    fun t ht htt1 => ?_⟩
  have htδ1 : t < δ1 := lt_of_lt_of_le htt1 (min_le_left _ _)
  have htρ : t < ρ' ^ (2 * m) / σ ^ (2 * m) := lt_of_lt_of_le htt1 (min_le_right _ _)
  have htt0 : t < t0 := htδ1.trans hδ1.2
  have htmem : t ∈ Ico 0 t0 := ⟨ht.le, htt0⟩
  have S := scales_of_pos hm hκ hlam ht
  set r := rScale m κ lam t with hrdef
  set d := dScale m κ lam t with hddef
  have hr := S.hr
  have hdpos := S.hd
  have hrpow : r ^ (2 * m) = σ ^ (2 * m) * t := by
    have h1 := S.h1
    rw [hσpow]
    field_simp
    linarith
  have hrρ : r < ρ' := by
    have h1 : r ^ (2 * m) < ρ' ^ (2 * m) := by
      rw [hrpow]
      have := (lt_div_iff₀ (by positivity)).mp htρ
      linarith
    exact lt_of_pow_lt_pow_left₀ (2 * m) hρ'pos.le h1
  have hXδ : R * r < δm := by
    have := mul_lt_mul_of_pos_left hrρ hR0
    rwa [hρ', mul_div_cancel₀ _ hR0.ne'] at this
  have hXρ : R * r ≤ ρ := (hXδ.trans_le (min_le_right _ _)).le
  have hXδ1 : R * r < δ1 := hXδ.trans_le (min_le_left _ _)
  have hX0 : 0 ≤ R * r := by positivity
  have htr2 : t * r ^ 2 = cc * d := by
    have h2 := S.h2
    rw [hcc]; field_simp; linarith
  refine ⟨htt0, hXρ, ?_⟩
  set B : ℝ := η1 * K1 * t with hB
  have hBb : ∀ x ∈ Icc (-(R * r)) (R * r), |q t x - (-κ * t + lam * x ^ (2 * m))| ≤ B := by
    intro x hx
    have hxabs : |x| ≤ R * r := abs_le.mpr hx
    have h1 := hrem1 t x ht.le htδ1 (lt_of_le_of_lt hxabs hXδ1)
    have h2 : |x| ^ (2 * m) ≤ (R * r) ^ (2 * m) := pow_le_pow_left₀ (abs_nonneg x) hxabs _
    have h3 : (R * r) ^ (2 * m) = R ^ (2 * m) * σ ^ (2 * m) * t := by
      rw [mul_pow, hrpow]; ring
    have h4 : η1 * (t + |x| ^ (2 * m)) ≤ η1 * (t + R ^ (2 * m) * σ ^ (2 * m) * t) :=
      mul_le_mul_of_nonneg_left (by linarith) hη1pos.le
    calc |q t x - (-κ * t + lam * x ^ (2 * m))| ≤ η1 * (t + |x| ^ (2 * m)) := h1
      _ ≤ η1 * (t + R ^ (2 * m) * σ ^ (2 * m) * t) := h4
      _ = B := by simp only [hB, hK1]; ring
  have hDb := D_bounds (m := m) (κ := κ) (lam := lam) (t := t) hX0
    (fun x _ => (hd t htmem x).hasDerivWithinAt)
    (fun x _ => (hd2 t htmem x).hasDerivWithinAt) hBb
  have hBXX : B * (R * r) * (R * r) = η * d := by
    have : B * (R * r) * (R * r) = η1 * K1 * R ^ 2 * (t * r ^ 2) := by
      simp only [hB]; ring
    rw [this, htr2, hη1]
    field_simp
  intro x hx
  rw [← Mod_eq_scaled S hκ hlam x, ← hBXX]
  exact (hDb x hx).2

/-! ## L^p versions of the rescaled Lemma 1 -/

/-- `E_{m,p} > 0` for `b` in `(1, (m+1)^(1/(2m)))`. -/
lemma modelLoss_pos {m : ℕ} (hm : 1 ≤ m) {p b : ℝ} (hp : 0 ≤ p) (hb : b ∈ Ioo 1 (bMax m)) :
    0 < modelLoss m p b := by
  obtain ⟨c, hc, hcb⟩ := exists_sign_change hm hb
  have hψb : psi m b < 0 := psi_neg_of_lt_bMax hm hb.1.le hb.2
  have hc0 : 0 < c := by
    rcases hc.1.eq_or_lt with h | h
    · rw [← h, psi_zero] at hcb; linarith
    · exact h
  have hFc : Continuous fun z => |psi m b - psi m z| ^ p :=
    (Real.continuous_rpow_const hp).comp ((continuous_const.sub (continuous_psi m)).abs)
  have hpos : 0 < ∫ z in (-c)..c, |psi m b - psi m z| ^ p := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (hFc.intervalIntegrable _ _)
    · intro z hz
      have hz' : |z| < c := abs_lt.mpr hz
      have h1 : psi m c < psi m |z| := psi_strictAnti hm (abs_nonneg z) hz' hc.2
      rw [psi_abs, hcb] at h1
      exact Real.rpow_pos_of_pos (abs_pos.mpr (by linarith)) _
    · linarith
  have hle : ∫ z in (-c)..c, |psi m b - psi m z| ^ p
      ≤ ∫ z in (-b)..b, |psi m b - psi m z| ^ p :=
    intervalIntegral.integral_mono_interval (by linarith [hc.2, hb.1]) (by linarith)
      (by linarith [hc.2, hb.1])
      (Eventually.of_forall fun z => Real.rpow_nonneg (abs_nonneg _) _)
      (hFc.intervalIntegrable _ _)
  unfold modelLoss
  linarith

/-- Rescaled lower bound of Lemma 1 for real `p > 1`: every continuous convex `k` on
`[-R r, R r]` is at `L^p` distance (to the power `p`) at least `r d^p E_{m,p}` from
`d psi_m(x / r)`. -/
lemma scaled_lower_p {m : ℕ} (hm : 1 ≤ m) {p b : ℝ} (hp : 1 < p) (hb : b ∈ Ioo 1 (bMax m))
    (hbal : balance m p b = 0) {r d R : ℝ} (hr : 0 < r) (hd : 0 < d) (hR : b < R)
    {k : ℝ → ℝ} (hkc : ContinuousOn k (Icc (-(R * r)) (R * r)))
    (hkx : ConvexOn ℝ (Icc (-(R * r)) (R * r)) k) :
    r * d ^ p * modelLoss m p b
      ≤ ∫ x in (-(R * r))..(R * r), |k x - d * psi m (x / r)| ^ p := by
  have hmap : ∀ z ∈ Icc (-R) R, r * z ∈ Icc (-(R * r)) (R * r) := fun z hz =>
    ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩
  set v : ℝ → ℝ := fun z => k (r * z) / d with hv
  have hvc : ContinuousOn v (Icc (-R) R) :=
    (hkc.comp (continuous_const.mul continuous_id).continuousOn hmap).div_const d
  have hvx : ConvexOn ℝ (Icc (-R) R) v := by
    refine ⟨convex_Icc _ _, fun x hx y hy a c ha hc hac => ?_⟩
    have h := hkx.2 (hmap x hx) (hmap y hy) ha hc hac
    simp only [smul_eq_mul] at h ⊢
    have e : r * (a * x + c * y) = a * (r * x) + c * (r * y) := by ring
    simp only [hv]
    rw [e]
    have h2 := div_le_div_of_nonneg_right h hd.le
    calc k (a * (r * x) + c * (r * y)) / d ≤ (a * k (r * x) + c * k (r * y)) / d := h2
      _ = a * (k (r * x) / d) + c * (k (r * y) / d) := by ring
  have hL := modelLoss_le m hm p hp b hb hbal R hR v hvc hvx
  have hdp : 0 < d ^ p := Real.rpow_pos_of_pos hd p
  have hdp' : d ^ p ≠ 0 := hdp.ne'
  set F : ℝ → ℝ := fun x => |k x - d * psi m (x / r)| ^ p / d ^ p with hF
  have hcongr : ∫ z in (-R)..R, |v z - psi m z| ^ p = ∫ z in (-R)..R, F (r * z) := by
    apply intervalIntegral.integral_congr
    intro z _
    simp only [hF, hv]
    rw [mul_div_cancel_left₀ _ hr.ne']
    have e : k (r * z) / d - psi m z = (k (r * z) - d * psi m z) / d := by field_simp
    rw [e, abs_div, abs_of_pos hd, Real.div_rpow (abs_nonneg _) hd.le]
  rw [hcongr, intervalIntegral.integral_comp_mul_left F hr.ne'] at hL
  have hF2 : ∫ x in (r * -R)..(r * R), F x
      = (∫ x in (-(R * r))..(R * r), |k x - d * psi m (x / r)| ^ p) / d ^ p := by
    rw [show r * -R = -(R * r) by ring, show r * R = R * r by ring]
    simp only [hF]
    rw [intervalIntegral.integral_div]
  rw [hF2, smul_eq_mul] at hL
  have hrd : 0 < r * d ^ p := mul_pos hr hdp
  have h3 := mul_le_mul_of_nonneg_left hL hrd.le
  calc r * d ^ p * modelLoss m p b
      ≤ r * d ^ p * (r⁻¹ * ((∫ x in (-(R * r))..(R * r), |k x - d * psi m (x / r)| ^ p)
          / d ^ p)) := h3
    _ = ∫ x in (-(R * r))..(R * r), |k x - d * psi m (x / r)| ^ p := by
      field_simp

/-- Rescaled model loss for real `p`: the flat level `d psi_m(b)` on `[-b r, b r]` has loss
`r d^p E_{m,p}` against `d psi_m(x / r)`. -/
lemma scaled_model_loss_p (m : ℕ) {r d : ℝ} (hr : 0 < r) (hd : 0 < d) (p b : ℝ) :
    ∫ x in (-(b * r))..(b * r), |d * psi m b - d * psi m (x / r)| ^ p
      = r * d ^ p * modelLoss m p b := by
  set G : ℝ → ℝ := fun x => |d * psi m b - d * psi m (x / r)| ^ p with hG
  have h1 : modelLoss m p b * d ^ p = ∫ z in (-b)..b, G (r * z) := by
    unfold modelLoss
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro z _
    simp only [hG]
    rw [mul_div_cancel_left₀ _ hr.ne', ← mul_sub, abs_mul, abs_of_pos hd,
      Real.mul_rpow hd.le (abs_nonneg _)]
    ring
  rw [intervalIntegral.integral_comp_mul_left G hr.ne', smul_eq_mul,
    show r * -b = -(b * r) by ring, show r * b = b * r by ring] at h1
  have : ∫ x in (-(b * r))..(b * r), G x = r * (modelLoss m p b * d ^ p) := by
    rw [h1]; field_simp
  rw [this]; ring

/-- Convexity inequality for `|.|^p`, `p ≥ 1`:
`|u + v|^p ≤ (1-θ)^(1-p) |u|^p + θ^(1-p) |v|^p` for `0 < θ < 1`. -/
lemma abs_add_rpow_le {p θ : ℝ} (hp : 1 ≤ p) (hθ : 0 < θ) (hθ1 : θ < 1) (u v : ℝ) :
    |u + v| ^ p ≤ (1 - θ) ^ (1 - p) * |u| ^ p + θ ^ (1 - p) * |v| ^ p := by
  have h1θ : 0 < 1 - θ := by linarith
  have hconv := (convexOn_rpow hp).2 (x := |u| / (1 - θ)) (y := |v| / θ)
    (div_nonneg (abs_nonneg _) h1θ.le) (div_nonneg (abs_nonneg _) hθ.le) h1θ.le hθ.le (by ring)
  simp only [smul_eq_mul] at hconv
  have e1 : (1 - θ) * (|u| / (1 - θ)) + θ * (|v| / θ) = |u| + |v| := by field_simp
  have e2 : (1 - θ) * (|u| / (1 - θ)) ^ p = (1 - θ) ^ (1 - p) * |u| ^ p := by
    rw [Real.div_rpow (abs_nonneg _) h1θ.le, Real.rpow_sub h1θ, Real.rpow_one]
    ring
  have e3 : θ * (|v| / θ) ^ p = θ ^ (1 - p) * |v| ^ p := by
    rw [Real.div_rpow (abs_nonneg _) hθ.le, Real.rpow_sub hθ, Real.rpow_one]
    ring
  rw [e1, e2, e3] at hconv
  exact (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le u v) (by linarith)).trans hconv

lemma abs_rpow_split {p θ : ℝ} (hp : 1 ≤ p) (hθ : 0 < θ) (hθ1 : θ < 1) (u D : ℝ) :
    |u| ^ p ≤ (1 - θ) ^ (1 - p) * |u - D| ^ p + θ ^ (1 - p) * |D| ^ p := by
  have := abs_add_rpow_le hp hθ hθ1 (u - D) D
  rwa [sub_add_cancel] at this

/-! ## Fixed-t bounds in the chart variable -/

/-- `L^p` lower bound for the loss of any continuous convex `h` against a target `g` that is
within `Δ` of `c0 + c1 x + d psi_m(x / r)` on `[-R r, R r]`. -/
lemma loss_lower_p {m : ℕ} (hm : 1 ≤ m) {p b : ℝ} (hp : 1 < p) (hb : b ∈ Ioo 1 (bMax m))
    (hbal : balance m p b = 0) {r d R c0 c1 Δ θ : ℝ} (hr : 0 < r) (hd : 0 < d) (hR : b < R)
    {g : ℝ → ℝ} (hgc : ContinuousOn g (Icc (-(R * r)) (R * r)))
    (hΔ : ∀ x ∈ Icc (-(R * r)) (R * r), |g x - c0 - c1 * x - d * psi m (x / r)| ≤ Δ)
    (hθ : 0 < θ) (hθ1 : θ < 1)
    {h : ℝ → ℝ} (hhc : ContinuousOn h (Icc (-(R * r)) (R * r)))
    (hhx : ConvexOn ℝ (Icc (-(R * r)) (R * r)) h) :
    r * d ^ p * modelLoss m p b
      ≤ (1 - θ) ^ (1 - p) * (∫ x in (-(R * r))..(R * r), |h x - g x| ^ p)
        + θ ^ (1 - p) * Δ ^ p * (2 * (R * r)) := by
  have hR0 : 0 < R := by linarith [hb.1]
  have hRr : 0 < R * r := by positivity
  have hp0 : 0 ≤ p := by linarith
  set k : ℝ → ℝ := fun x => h x - c0 - c1 * x with hk
  have hkc : ContinuousOn k (Icc (-(R * r)) (R * r)) :=
    (hhc.sub continuousOn_const).sub (continuous_const.mul continuous_id).continuousOn
  have hkx : ConvexOn ℝ (Icc (-(R * r)) (R * r)) k := by
    refine ⟨convex_Icc _ _, fun x hx y hy a c _ _ hac => ?_⟩
    have h1 := hhx.2 hx hy ‹0 ≤ a› ‹0 ≤ c› hac
    obtain rfl : c = 1 - a := by linarith
    simp only [smul_eq_mul, hk] at h1 ⊢
    linarith
  have hlow := scaled_lower_p hm hp hb hbal hr hd hR hkc hkx
  have hFc : ContinuousOn (fun x => |h x - g x| ^ p) (Icc (-(R * r)) (R * r)) :=
    (Real.continuous_rpow_const hp0).comp_continuousOn (hhc.sub hgc).abs
  have hFi : IntervalIntegrable (fun x => |h x - g x| ^ p) volume (-(R * r)) (R * r) :=
    hFc.intervalIntegrable_of_Icc (by linarith)
  have hui : IntervalIntegrable (fun x => |k x - d * psi m (x / r)| ^ p) volume
      (-(R * r)) (R * r) :=
    ((Real.continuous_rpow_const hp0).comp_continuousOn
      (hkc.sub (continuousOn_scaled_psi m r d _)).abs).intervalIntegrable_of_Icc (by linarith)
  have hC : 0 ≤ θ ^ (1 - p) := Real.rpow_nonneg hθ.le _
  have hpt : ∀ x ∈ Icc (-(R * r)) (R * r), |k x - d * psi m (x / r)| ^ p
      ≤ (1 - θ) ^ (1 - p) * |h x - g x| ^ p + θ ^ (1 - p) * Δ ^ p := by
    intro x hx
    have h1 := abs_rpow_split hp.le hθ hθ1 (k x - d * psi m (x / r))
      (g x - c0 - c1 * x - d * psi m (x / r))
    have e : k x - d * psi m (x / r) - (g x - c0 - c1 * x - d * psi m (x / r))
        = h x - g x := by simp only [hk]; ring
    rw [e] at h1
    have h2 : |g x - c0 - c1 * x - d * psi m (x / r)| ^ p ≤ Δ ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) (hΔ x hx) hp0
    have h3 := mul_le_mul_of_nonneg_left h2 hC
    linarith
  have hint := intervalIntegral.integral_mono_on (by linarith) hui
    ((hFi.const_mul _).add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_add (hFi.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hint
  have e2 : (R * r - -(R * r)) * (θ ^ (1 - p) * Δ ^ p) = θ ^ (1 - p) * Δ ^ p * (2 * (R * r)) := by
    ring
  rw [e2] at hint
  linarith

/-- `L^p` upper bound for the chord of a target `g` that is within `Δ` of
`c0 + c1 x + d psi_m(x / r)` on `[-b r, b r]`. -/
lemma chord_loss_upper_p {m : ℕ} {p r d b c0 c1 Δ θ : ℝ} (hp : 1 < p) (hr : 0 < r) (hd : 0 < d)
    (hb : 0 < b) {g : ℝ → ℝ} (hgc : ContinuousOn g (Icc (-(b * r)) (b * r)))
    (hΔ : ∀ x ∈ Icc (-(b * r)) (b * r), |g x - c0 - c1 * x - d * psi m (x / r)| ≤ Δ)
    (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∫ x in (-(b * r))..(b * r), |chordLine g (b * r) x - g x| ^ p
      ≤ (1 - θ) ^ (1 - p) * (r * d ^ p * modelLoss m p b)
        + θ ^ (1 - p) * (2 * Δ) ^ p * (2 * (b * r)) := by
  have hp0 : 0 ≤ p := by linarith
  set β : ℝ := b * r with hβdef
  have hβ : 0 < β := by positivity
  have hβmem : β ∈ Icc (-β) β := ⟨by linarith, le_rfl⟩
  have hβmem' : -β ∈ Icc (-β) β := ⟨le_rfl, by linarith⟩
  have hΔ0 : 0 ≤ Δ := (abs_nonneg _).trans (hΔ β hβmem)
  have hC : 0 ≤ θ ^ (1 - p) := Real.rpow_nonneg hθ.le _
  have hi2 : IntervalIntegrable (fun x => |chordLine g β x - g x| ^ p) volume (-β) β :=
    ((Real.continuous_rpow_const hp0).comp_continuousOn
      ((continuous_chordLine g β).continuousOn.sub hgc).abs).intervalIntegrable_of_Icc
        (by linarith)
  set Dfun : ℝ → ℝ := fun x => g x - c0 - c1 * x - d * psi m (x / r) with hDfun
  have hβr : β / r = b := by rw [hβdef]; field_simp
  have hDp : g β = c0 + c1 * β + d * psi m b + Dfun β := by
    simp only [hDfun, hβr]; ring
  have hDm : g (-β) = c0 - c1 * β + d * psi m b + Dfun (-β) := by
    simp only [hDfun]
    rw [neg_div, hβr, psi_neg]; ring
  have hui : IntervalIntegrable (fun x => |d * psi m b - d * psi m (x / r)| ^ p) volume (-β) β :=
    Continuous.intervalIntegrable
      ((Real.continuous_rpow_const hp0).comp ((continuous_const.sub
        (continuous_const.mul ((continuous_psi m).comp (continuous_id.div_const r)))).abs)) _ _
  have hpt : ∀ x ∈ Icc (-β) β, |chordLine g β x - g x| ^ p
      ≤ (1 - θ) ^ (1 - p) * |d * psi m b - d * psi m (x / r)| ^ p
        + θ ^ (1 - p) * (2 * Δ) ^ p := by
    intro x hx
    set s : ℝ := (x + β) / (2 * β) with hs
    have hs0 : 0 ≤ s := div_nonneg (by linarith [hx.1]) (by linarith)
    have hs1 : s ≤ 1 := by rw [hs, div_le_one (by linarith)]; linarith [hx.2]
    set u := d * psi m b - d * psi m (x / r) with hu
    set v := (1 - s) * Dfun (-β) + s * Dfun β - Dfun x with hv
    have e : chordLine g β x - g x = u + v := by
      unfold chordLine
      rw [hDp, hDm]
      simp only [hu, hv, hs, hDfun]
      field_simp
      ring
    have hb1 := abs_le.mp (hΔ β hβmem)
    have hb2 := abs_le.mp (hΔ (-β) hβmem')
    have hb3 := abs_le.mp (hΔ x hx)
    have hvb : |v| ≤ 2 * Δ := by
      have a1 := mul_le_mul_of_nonneg_left hb2.2 (by linarith : (0:ℝ) ≤ 1 - s)
      have a2 := mul_le_mul_of_nonneg_left hb2.1 (by linarith : (0:ℝ) ≤ 1 - s)
      have a3 := mul_le_mul_of_nonneg_left hb1.2 hs0
      have a4 := mul_le_mul_of_nonneg_left hb1.1 hs0
      rw [abs_le]
      constructor
      · simp only [hv, hDfun] at *; linarith
      · simp only [hv, hDfun] at *; linarith
    have h1 := abs_add_rpow_le hp.le hθ hθ1 u v
    have h2 : |v| ^ p ≤ (2 * Δ) ^ p := Real.rpow_le_rpow (abs_nonneg _) hvb hp0
    have h3 := mul_le_mul_of_nonneg_left h2 hC
    rw [e]; linarith
  have hint := intervalIntegral.integral_mono_on (by linarith) hi2
    ((hui.const_mul _).add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_add (hui.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    scaled_model_loss_p m hr hd p b] at hint
  have e2 : (β - -β) * (θ ^ (1 - p) * (2 * Δ) ^ p) = θ ^ (1 - p) * (2 * Δ) ^ p * (2 * β) := by
    ring
  rw [e2] at hint
  exact hint

/-! ## Continuity facts for the class H and the chart -/

/-- Support functions of compact sets are continuous. -/
lemma supportFn_continuous {Z : Set (ℝ × ℝ)} (hZ : IsCompact Z) : Continuous (supportFn Z) := by
  have hc : Continuous (Function.uncurry
      (fun (θ : ℝ) (z : ℝ × ℝ) => z.1 * Real.cos θ + z.2 * Real.sin θ)) := by
    show Continuous (fun q : ℝ × (ℝ × ℝ) => q.2.1 * Real.cos q.1 + q.2.2 * Real.sin q.1)
    fun_prop
  exact hZ.continuous_sSup hc

lemma supportClass_continuous {h : ℝ → ℝ} (hh : h ∈ supportClass) : Continuous h := by
  obtain ⟨Z, hZ, -, -, rfl⟩ := hh
  exact supportFn_continuous hZ

lemma supportClass_nonempty : supportClass.Nonempty :=
  ⟨supportFn {((0 : ℝ), (0 : ℝ))}, {((0 : ℝ), (0 : ℝ))}, isCompact_singleton,
    convex_singleton _, mem_singleton _, rfl⟩

lemma chart_continuous {g : ℝ → ℝ} (hg : Continuous g) : Continuous (chart g) := by
  show Continuous (fun x => Real.sqrt (1 + x ^ 2) * g (Real.arctan x))
  exact (Real.continuous_sqrt.comp (by fun_prop : Continuous fun x : ℝ => 1 + x ^ 2)).mul
    (hg.comp Real.continuous_arctan)

lemma chart_sub (h g : ℝ → ℝ) (x : ℝ) :
    chart (fun φ => h φ - g φ) x = chart h x - chart g x := by
  unfold chart; ring

lemma continuous_weight (p : ℝ) : Continuous fun x : ℝ => (1 + x ^ 2) ^ ((p + 2) / 2) :=
  Continuous.rpow_const (by fun_prop) (fun x => Or.inl (by positivity))

lemma weight_pos (p x : ℝ) : 0 < (1 + x ^ 2) ^ ((p + 2) / 2) :=
  Real.rpow_pos_of_pos (by positivity) _

/-! ## Fixed-t lower bound for every member of H -/

/-- Lower bound for the angular `L^p` loss of any `h ∈ H` against a continuous target `g` whose
chart is within `Δ` of `c0 + c1 x + d psi_m(x / r)` on `[-R r, R r]`. -/
lemma angular_lower {m : ℕ} (hm : 1 ≤ m) {p b : ℝ} (hp : 1 < p) (hb : b ∈ Ioo 1 (bMax m))
    (hbal : balance m p b = 0) {r d R c0 c1 Δ θ : ℝ} (hr : 0 < r) (hd : 0 < d) (hR : b < R)
    {g : ℝ → ℝ} (hgc : Continuous g)
    (hΔ : ∀ x ∈ Icc (-(R * r)) (R * r), |chart g x - c0 - c1 * x - d * psi m (x / r)| ≤ Δ)
    (hθ : 0 < θ) (hθ1 : θ < 1) {h : ℝ → ℝ} (hh : h ∈ supportClass) :
    r * d ^ p * modelLoss m p b
      ≤ (1 - θ) ^ (1 - p)
          * ((1 + (R * r) ^ 2) ^ ((p + 2) / 2) * ∫ φ in (-π)..π, |h φ - g φ| ^ p)
        + θ ^ (1 - p) * Δ ^ p * (2 * (R * r)) := by
  have hp0 : 0 ≤ p := by linarith
  have hR0 : 0 < R := by linarith [hb.1]
  set X : ℝ := R * r with hXdef
  have hX : 0 < X := by positivity
  have hhc : Continuous h := supportClass_continuous hh
  have hGc : Continuous (chart g) := chart_continuous hgc
  have hck := chart_convexOn_of_mem_supportClass hh
  have hHc : Continuous (chart h) := continuousOn_univ.mp (hck.continuousOn isOpen_univ)
  have hlow := loss_lower_p hm hp hb hbal hr hd hR hGc.continuousOn hΔ hθ hθ1 hHc.continuousOn
    (hck.subset (subset_univ _) (convex_Icc _ _))
  set β : ℝ := Real.arctan X with hβdef
  have hβ0 : 0 < β := Real.arctan_pos.mpr hX
  have hβ1 : β < π / 2 := Real.arctan_lt_pi_div_two X
  have htan : Real.tan β = X := Real.tan_arctan X
  have hπ := Real.pi_pos
  have huc : Continuous fun φ => h φ - g φ := hhc.sub hgc
  have hcv := angular_change_of_variables huc (by linarith : 0 < p) hβ0 hβ1
  rw [htan] at hcv
  simp only [chart_sub] at hcv
  have hFc : Continuous fun φ => |h φ - g φ| ^ p :=
    (Real.continuous_rpow_const hp0).comp huc.abs
  have hsub : ∫ φ in (-β)..β, |h φ - g φ| ^ p ≤ ∫ φ in (-π)..π, |h φ - g φ| ^ p :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _)
      (hFc.intervalIntegrable _ _)
  have hNc : Continuous fun x => |chart h x - chart g x| ^ p :=
    (Real.continuous_rpow_const hp0).comp (hHc.sub hGc).abs
  have hQc : Continuous fun x => |chart h x - chart g x| ^ p / (1 + x ^ 2) ^ ((p + 2) / 2) :=
    hNc.div (continuous_weight p) (fun x => (weight_pos p x).ne')
  set W : ℝ := (1 + X ^ 2) ^ ((p + 2) / 2) with hW
  have hW0 : 0 < W := weight_pos p X
  have hw : ∫ x in (-X)..X, |chart h x - chart g x| ^ p
      ≤ W * ∫ x in (-X)..X, |chart h x - chart g x| ^ p / (1 + x ^ 2) ^ ((p + 2) / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by linarith) (hNc.intervalIntegrable _ _)
      ((hQc.const_mul W).intervalIntegrable _ _)
    intro x hx
    have hwp := weight_pos p x
    have hwW : (1 + x ^ 2) ^ ((p + 2) / 2) ≤ W := by
      apply Real.rpow_le_rpow (by positivity) _ (by linarith)
      have : x ^ 2 ≤ X ^ 2 := sq_le_sq' hx.1 hx.2
      linarith
    have ha : 0 ≤ |chart h x - chart g x| ^ p := Real.rpow_nonneg (abs_nonneg _) _
    rw [← mul_div_assoc, le_div_iff₀ hwp]
    nlinarith
  have hA : 0 ≤ (1 - θ) ^ (1 - p) := Real.rpow_nonneg (by linarith) _
  have h5 : ∫ x in (-X)..X, |chart h x - chart g x| ^ p
      ≤ W * ∫ φ in (-π)..π, |h φ - g φ| ^ p := by
    rw [← hcv] at hw
    exact hw.trans (mul_le_mul_of_nonneg_left hsub hW0.le)
  have h6 := mul_le_mul_of_nonneg_left h5 hA
  linarith

/-! ## The sine replacement and its loss -/

/-- The paper's replacement of `g` on `[-β, β]` by `A cos θ + B sin θ`,
`A = (g β + g (-β)) / (2 cos β)`, `B = (g β - g (-β)) / (2 sin β)`, made 2π-periodic: for
`θ ∈ [-π, π]` and `0 ≤ β ≤ π` the condition `cos β ≤ cos θ` is `|θ| ≤ β`
(`cos_le_cos_iff_abs_le`). -/
def sineRepl (g : ℝ → ℝ) (β θ : ℝ) : ℝ :=
  if Real.cos β ≤ Real.cos θ then
    (g β + g (-β)) / (2 * Real.cos β) * Real.cos θ + (g β - g (-β)) / (2 * Real.sin β) * Real.sin θ
  else g θ

lemma cos_le_cos_iff_abs_le {β θ : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ π) (hθ : θ ∈ Icc (-π) π) :
    Real.cos β ≤ Real.cos θ ↔ |θ| ≤ β := by
  rw [← Real.cos_abs θ]
  exact Real.strictAntiOn_cos.le_iff_ge ⟨hβ0, hβ⟩ ⟨abs_nonneg _, abs_le.mpr hθ⟩

/-- On `[-π, π]`, the sine replacement is `A cos θ + B sin θ` for `|θ| ≤ β`. -/
lemma sineRepl_of_abs_le (g : ℝ → ℝ) {β θ : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2)
    (hθ : θ ∈ Icc (-π) π) (h : |θ| ≤ β) :
    sineRepl g β θ = (g β + g (-β)) / (2 * Real.cos β) * Real.cos θ
      + (g β - g (-β)) / (2 * Real.sin β) * Real.sin θ := by
  unfold sineRepl
  rw [if_pos ((cos_le_cos_iff_abs_le hβ0.le (by linarith [Real.pi_pos]) hθ).mpr h)]

/-- On `[-π, π]`, the sine replacement is `g θ` for `β ≤ |θ|`. -/
lemma sineRepl_of_le_abs (g : ℝ → ℝ) {β θ : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2)
    (hθ : θ ∈ Icc (-π) π) (h : β ≤ |θ|) : sineRepl g β θ = g θ := by
  obtain ⟨e1, e2⟩ := replacement_interp g hβ0 hβ1
  unfold sineRepl
  split_ifs with hc
  · have habs : |θ| = β :=
      le_antisymm ((cos_le_cos_iff_abs_le hβ0.le (by linarith [Real.pi_pos]) hθ).mp hc) h
    rcases (abs_eq hβ0.le).mp habs with h' | h'
    · rw [h']; exact e1
    · rw [h']; exact e2
  · rfl

/-- The loss of the sine replacement over `[-π, π]` is the loss of `A cos θ + B sin θ` over
`[-β, β]`. -/
lemma sineRepl_loss {g : ℝ → ℝ} (hgc : Continuous g) {p β : ℝ} (hp : 0 < p) (hβ0 : 0 < β)
    (hβ1 : β < π / 2) :
    ∫ θ in (-π)..π, |sineRepl g β θ - g θ| ^ p
      = ∫ θ in (-β)..β, |(g β + g (-β)) / (2 * Real.cos β) * Real.cos θ
          + (g β - g (-β)) / (2 * Real.sin β) * Real.sin θ - g θ| ^ p := by
  have hπ := Real.pi_pos
  set φ : ℝ → ℝ := fun θ => |sineRepl g β θ - g θ| ^ p with hφ
  set ψc : ℝ → ℝ := fun θ => |(g β + g (-β)) / (2 * Real.cos β) * Real.cos θ
          + (g β - g (-β)) / (2 * Real.sin β) * Real.sin θ - g θ| ^ p with hψ
  have hψc : Continuous ψc :=
    (Real.continuous_rpow_const hp.le).comp
      (((continuous_const.mul Real.continuous_cos).add
        (continuous_const.mul Real.continuous_sin)).sub hgc).abs
  have hmid : ∀ θ ∈ Icc (-β) β, φ θ = ψc θ := by
    intro θ hθ
    simp only [hφ, hψ]
    rw [sineRepl_of_abs_le g hβ0 hβ1 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ (abs_le.mpr hθ)]
  have hout : ∀ θ ∈ Icc (-π) π, β ≤ |θ| → φ θ = 0 := by
    intro θ hθ hle
    simp only [hφ]
    rw [sineRepl_of_le_abs g hβ0 hβ1 hθ hle, sub_self, abs_zero, Real.zero_rpow hp.ne']
  have hz1 : ∀ θ ∈ Icc (-π) (-β), φ θ = 0 := fun θ hθ =>
    hout θ ⟨hθ.1, by linarith [hθ.2]⟩ (by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.2])
  have hz3 : ∀ θ ∈ Icc β π, φ θ = 0 := fun θ hθ =>
    hout θ ⟨by linarith [hθ.1], hθ.2⟩ (by rw [abs_of_nonneg (by linarith [hθ.1])]; exact hθ.1)
  have hc1 : ContinuousOn φ (Icc (-π) (-β)) :=
    (continuousOn_const (c := (0 : ℝ))).congr hz1
  have hc2 : ContinuousOn φ (Icc (-β) β) := hψc.continuousOn.congr hmid
  have hc3 : ContinuousOn φ (Icc β π) := (continuousOn_const (c := (0 : ℝ))).congr hz3
  have hi1 : IntervalIntegrable φ volume (-π) (-β) := hc1.intervalIntegrable_of_Icc (by linarith)
  have hi2 : IntervalIntegrable φ volume (-β) β := hc2.intervalIntegrable_of_Icc (by linarith)
  have hi3 : IntervalIntegrable φ volume β π := hc3.intervalIntegrable_of_Icc (by linarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have z1 : ∫ θ in (-π)..(-β), φ θ = 0 := by
    have : ∫ θ in (-π)..(-β), φ θ = ∫ _θ in (-π)..(-β), (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [uIcc_of_le (by linarith)] at hθ
      exact hz1 θ hθ
    rw [this]; simp
  have z3 : ∫ θ in β..π, φ θ = 0 := by
    have : ∫ θ in β..π, φ θ = ∫ _θ in β..π, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [uIcc_of_le (by linarith)] at hθ
      exact hz3 θ hθ
    rw [this]; simp
  rw [z1, z3, zero_add, add_zero]
  apply intervalIntegral.integral_congr
  intro θ hθ
  rw [uIcc_of_le (by linarith)] at hθ
  exact hmid θ hθ

lemma chordLine_affine {G : ℝ → ℝ} {A B X : ℝ} (hX : X ≠ 0) (h1 : A + B * X = G X)
    (h2 : A + B * (-X) = G (-X)) (x : ℝ) : chordLine G X x = A + B * x := by
  unfold chordLine
  rw [← h1, ← h2]
  field_simp
  ring

/-- Upper bound for the angular `L^p` loss of the sine replacement of a continuous target `g`
whose chart is within `Δ` of `c0 + c1 x + d psi_m(x / r)` on `[-b r, b r]`. -/
lemma angular_upper {m : ℕ} {p r d b c0 c1 Δ θ : ℝ} (hp : 1 < p) (hr : 0 < r) (hd : 0 < d)
    (hb : 0 < b) {g : ℝ → ℝ} (hgc : Continuous g)
    (hΔ : ∀ x ∈ Icc (-(b * r)) (b * r), |chart g x - c0 - c1 * x - d * psi m (x / r)| ≤ Δ)
    (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∫ φ in (-π)..π, |sineRepl g (Real.arctan (b * r)) φ - g φ| ^ p
      ≤ (1 - θ) ^ (1 - p) * (r * d ^ p * modelLoss m p b)
        + θ ^ (1 - p) * (2 * Δ) ^ p * (2 * (b * r)) := by
  have hp0 : 0 < p := by linarith
  set X : ℝ := b * r with hXdef
  have hX : 0 < X := by positivity
  set β : ℝ := Real.arctan X with hβdef
  have hβ0 : 0 < β := Real.arctan_pos.mpr hX
  have hβ1 : β < π / 2 := Real.arctan_lt_pi_div_two X
  have htan : Real.tan β = X := Real.tan_arctan X
  have hGc : Continuous (chart g) := chart_continuous hgc
  rw [sineRepl_loss hgc hp0 hβ0 hβ1]
  set A : ℝ := (g β + g (-β)) / (2 * Real.cos β) with hA
  set B : ℝ := (g β - g (-β)) / (2 * Real.sin β) with hB
  have huc : Continuous fun φ => A * Real.cos φ + B * Real.sin φ - g φ :=
    ((continuous_const.mul Real.continuous_cos).add
      (continuous_const.mul Real.continuous_sin)).sub hgc
  have hcv := angular_change_of_variables huc hp0 hβ0 hβ1
  rw [htan] at hcv
  obtain ⟨c1e, c2e⟩ := chart_replacement_endpoints g hβ0 hβ1
  rw [htan] at c1e c2e
  have hchart : ∀ x, chart (fun φ => A * Real.cos φ + B * Real.sin φ - g φ) x
      = chordLine (chart g) X x - chart g x := by
    intro x
    rw [chordLine_affine hX.ne' c1e c2e x]
    show Real.sqrt (1 + x ^ 2)
        * (A * Real.cos (Real.arctan x) + B * Real.sin (Real.arctan x) - g (Real.arctan x))
      = A + B * x - Real.sqrt (1 + x ^ 2) * g (Real.arctan x)
    rw [mul_sub, chart_proj]
  simp only [hchart] at hcv
  rw [hcv]
  have hNc : Continuous fun x => |chordLine (chart g) X x - chart g x| ^ p :=
    (Real.continuous_rpow_const hp0.le).comp ((continuous_chordLine _ _).sub hGc).abs
  have hQc : Continuous fun x => |chordLine (chart g) X x - chart g x| ^ p
      / (1 + x ^ 2) ^ ((p + 2) / 2) :=
    hNc.div (continuous_weight p) (fun x => (weight_pos p x).ne')
  refine le_trans ?_ (chord_loss_upper_p hp hr hd hb hGc.continuousOn hΔ hθ hθ1)
  apply intervalIntegral.integral_mono_on (by linarith) (hQc.intervalIntegrable _ _)
    (hNc.intervalIntegrable _ _)
  intro x _
  apply div_le_self (Real.rpow_nonneg (abs_nonneg _) _)
  exact Real.one_le_rpow (by nlinarith [sq_nonneg x]) (by linarith)

/-! ## The chart family -/

/-- First x-derivative of the chart `G_t = chart (f t)`. -/
def chartD (f f' : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  (x * f t (Real.arctan x) + f' t (Real.arctan x)) / Real.sqrt (1 + x ^ 2)

/-- Second x-derivative of the chart `G_t = chart (f t)`:
`q_t(arctan x) / (1 + x^2)^(3/2)` with `q_t = f_t'' + f_t`. -/
def chartQ (f f'' : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  (f'' t (Real.arctan x) + f t (Real.arctan x)) / (1 + x ^ 2) ^ (3 / 2 : ℝ)

lemma hasDerivAt_chart_family {f f' : ℝ → ℝ → ℝ} {t0 : ℝ}
    (hderiv : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f t) (f' t θ) θ) :
    ∀ t ∈ Ico 0 t0, ∀ x, HasDerivAt (chart (f t)) (chartD f f' t x) x :=
  fun t ht _ => hasDerivAt_chart (hderiv t ht _)

lemma hasDerivAt_chartD {f f' f'' : ℝ → ℝ → ℝ} {t0 : ℝ}
    (hderiv : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f t) (f' t θ) θ)
    (hderiv2 : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f' t) (f'' t θ) θ) :
    ∀ t ∈ Ico 0 t0, ∀ x, HasDerivAt (chartD f f' t) (chartQ f f'' t x) x :=
  fun t ht _ => hasDerivAt_chart_deriv (hderiv t ht _) (hderiv2 t ht _)

/-- Uniform control of the chart family on the window `[-R r_t, R r_t]`, for an arbitrary window
constant `R ≥ 1`, with the window half-width at most a prescribed `ρ > 0`. -/
lemma chart_control {f f' f'' : ℝ → ℝ → ℝ} {t0 κ lam : ℝ} {m : ℕ}
    (hderiv : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f t) (f' t θ) θ)
    (hderiv2 : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f' t) (f'' t θ) θ)
    (hκ : 0 < κ) (hlam : 0 < lam) (hm : 1 ≤ m)
    (hrem : ∀ η > 0, ∃ δ ∈ Ioo 0 t0, ∀ t θ : ℝ, 0 ≤ t → t < δ → |θ| < δ →
      |f'' t θ + f t θ - (-κ * t + lam * θ ^ (2 * m))| ≤ η * (t + |θ| ^ (2 * m)))
    {R : ℝ} (hR1 : 1 ≤ R) {ρ : ℝ} (hρ0 : 0 < ρ) {η : ℝ} (hη : 0 < η) :
    ∃ t1 > 0, ∀ t, 0 < t → t < t1 →
      t < t0 ∧ R * rScale m κ lam t ≤ ρ ∧
      ∀ x ∈ Icc (-(R * rScale m κ lam t)) (R * rScale m κ lam t),
        |chart (f t) x - chart (f t) 0 - chartD f f' t 0 * x
            - dScale m κ lam t * psi m (x / rScale m κ lam t)| ≤ η * dScale m κ lam t :=
  window_control (g := fun t => chart (f t)) (g' := chartD f f') (q := chartQ f f'') hκ hlam hm
    (hasDerivAt_chart_family hderiv) (hasDerivAt_chartD hderiv hderiv2)
    (chart_remainder hκ hlam hrem) hR1 hρ0 hη

lemma comp_arctan_continuousOn {F : ℝ → ℝ → ℝ} {t0 : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Ico 0 t0 ×ˢ (univ : Set ℝ))) (S : Set ℝ) :
    ContinuousOn (fun q : ℝ × ℝ => F q.1 (Real.arctan q.2)) (Ico 0 t0 ×ˢ S) := by
  have h1 : Continuous fun q : ℝ × ℝ => (q.1, Real.arctan q.2) :=
    continuous_fst.prodMk (Real.continuous_arctan.comp continuous_snd)
  exact hF.comp h1.continuousOn (fun q hq => ⟨hq.1, mem_univ _⟩)

/-- Step 1 of the proof of Theorem 2: the chart family `G_t(x) = sqrt(1+x^2) f_t(arctan x)`
satisfies the hypotheses of Theorem 1 on `I = [-1, 1]` (with the same `κ`, `λ`, `m`). -/
theorem chart_contactHyp {f f' f'' : ℝ → ℝ → ℝ} {t0 κ lam : ℝ} {m : ℕ}
    (ht0 : 0 < t0)
    (hf : ContinuousOn (Function.uncurry f) (Ico 0 t0 ×ˢ (univ : Set ℝ)))
    (hf' : ContinuousOn (Function.uncurry f') (Ico 0 t0 ×ˢ (univ : Set ℝ)))
    (hf'' : ContinuousOn (Function.uncurry f'') (Ico 0 t0 ×ˢ (univ : Set ℝ)))
    (hderiv : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f t) (f' t θ) θ)
    (hderiv2 : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f' t) (f'' t θ) θ)
    (hκ : 0 < κ) (hlam : 0 < lam) (hm : 1 ≤ m)
    (hq00 : f'' 0 0 + f 0 0 = 0)
    (hqpos : ∀ θ, Real.cos θ ≠ 1 → 0 < f'' 0 θ + f 0 θ)
    (hrem : ∀ η > 0, ∃ δ ∈ Ioo 0 t0, ∀ t θ : ℝ, 0 ≤ t → t < δ → |θ| < δ →
      |f'' t θ + f t θ - (-κ * t + lam * θ ^ (2 * m))| ≤ η * (t + |θ| ^ (2 * m))) :
    ContactHyp (fun t => chart (f t)) (chartD f f') (chartQ f f'') (-1) 1 t0 κ lam m := by
  have hsq : ContinuousOn (fun q : ℝ × ℝ => Real.sqrt (1 + q.2 ^ 2))
      (Ico 0 t0 ×ˢ Icc (-1 : ℝ) 1) :=
    (Real.continuous_sqrt.comp
      (by fun_prop : Continuous fun q : ℝ × ℝ => 1 + q.2 ^ 2)).continuousOn
  have hsq0 : ∀ q : ℝ × ℝ, Real.sqrt (1 + q.2 ^ 2) ≠ 0 := fun q =>
    (sqrt_one_add_sq_pos q.2).ne'
  have hF := comp_arctan_continuousOn hf (Icc (-1 : ℝ) 1)
  have hF' := comp_arctan_continuousOn hf' (Icc (-1 : ℝ) 1)
  have hF'' := comp_arctan_continuousOn hf'' (Icc (-1 : ℝ) 1)
  refine ⟨by norm_num, by norm_num, ht0, hκ, hlam, hm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ContinuousOn.congr (hsq.mul hF) (fun q _ => rfl)
  · have h2 : ContinuousOn (fun q : ℝ × ℝ => q.2 * f q.1 (Real.arctan q.2)
        + f' q.1 (Real.arctan q.2)) (Ico 0 t0 ×ˢ Icc (-1 : ℝ) 1) :=
      (continuous_snd.continuousOn.mul hF).add hF'
    exact ContinuousOn.congr (h2.div hsq (fun q _ => hsq0 q)) (fun q _ => rfl)
  · have h3 : Continuous fun q : ℝ × ℝ => (1 + q.2 ^ 2) ^ (3 / 2 : ℝ) :=
      Continuous.rpow_const (by fun_prop) (fun q => Or.inl (by positivity))
    exact ContinuousOn.congr ((hF''.add hF).div h3.continuousOn
      (fun q _ => (Real.rpow_pos_of_pos (by positivity) _).ne')) (fun q _ => rfl)
  · exact fun t ht x _ => (hasDerivAt_chart_family hderiv t ht x).hasDerivWithinAt
  · exact fun t ht x _ => (hasDerivAt_chartD hderiv hderiv2 t ht x).hasDerivWithinAt
  · simp [chartQ, hq00]
  · intro x _ hx0
    have hcos : Real.cos (Real.arctan x) ≠ 1 := by
      intro h
      have hs := sqrt_one_add_sq_pos x
      rw [Real.cos_arctan, div_eq_iff hs.ne', one_mul] at h
      have h2 : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
      rw [← h] at h2
      have h3 : x ^ 2 = 0 := by linarith
      exact hx0 (pow_eq_zero_iff (by norm_num) |>.mp h3)
    exact div_pos (hqpos _ hcos) (Real.rpow_pos_of_pos (by positivity) _)
  · intro η hη
    obtain ⟨δ, hδ, h⟩ := chart_remainder hκ hlam hrem η hη
    exact ⟨δ, hδ, fun t x ht htδ hx _ => h t x ht htδ hx⟩

end

end PredictConvexFitLoss

#print axioms PredictConvexFitLoss.chart_remainder
#print axioms PredictConvexFitLoss.window_control
#print axioms PredictConvexFitLoss.chart_control
#print axioms PredictConvexFitLoss.chart_contactHyp
#print axioms PredictConvexFitLoss.scaled_lower_p
#print axioms PredictConvexFitLoss.scaled_model_loss_p
#print axioms PredictConvexFitLoss.modelLoss_pos
#print axioms PredictConvexFitLoss.supportFn_continuous
#print axioms PredictConvexFitLoss.angular_lower
#print axioms PredictConvexFitLoss.sineRepl_loss
#print axioms PredictConvexFitLoss.angular_upper
