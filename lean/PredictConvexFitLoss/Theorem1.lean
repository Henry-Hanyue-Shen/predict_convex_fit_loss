/-
Theorem 1 (the interval law, eqs. (9), (10)) in full.

Setting (Sections 2 and 3): `I = [ℓ, rI]` with `ℓ < 0 < rI`; a family `f t x` with x-derivatives `f' t x`
and `q t x = f_t''(x)`, all jointly continuous on `[0, t0) × I`; hypothesis (4) with the uniform
remainder condition.  `E2 f ℓ rI t` is the infimum of `∫_I (h - f_t)^2` over continuous convex `h`
on `I` (eq. (1), recentred coordinates).

Main results:
* `theorem1`          : `E2(t) / (α² σ E_{m,2} t^(2+5/(2m))) → 1` as `t → 0+`           (eq. (9))
* `theorem1_ninehalf` : for `m = 1`, `E2(t) / ((80√5/567) κ^(9/2)/λ^(5/2) t^(9/2)) → 1` (eq. (10))
* `theorem1_chord`    : the chord replacement on `[-b_{m,2} r_t, b_{m,2} r_t]` is feasible for all
  sufficiently small `t > 0` and attains the leading loss.
-/
import PredictConvexFitLoss.Theorem1Lemmas

open MeasureTheory Set Filter Topology

namespace PredictConvexFitLoss

noncomputable section

/-- Hypotheses of Theorem 1: Section 2, eq. (4) with its regularity and uniform remainder
assumptions. `f' t` and `q t` are the first and second x-derivatives of `f t` on `I = [ℓ, rI]`
(one-sided at the endpoints). -/
structure ContactHyp (f f' q : ℝ → ℝ → ℝ) (ℓ rI t0 κ lam : ℝ) (m : ℕ) : Prop where
  hℓ : ℓ < 0
  hrI : 0 < rI
  ht0 : 0 < t0
  hκ : 0 < κ
  hlam : 0 < lam
  hm : 1 ≤ m
  /-- joint continuity of `f_t`, `f_t'`, `f_t''` on `[0, t0) × I` -/
  hf : ContinuousOn (Function.uncurry f) (Ico 0 t0 ×ˢ Icc ℓ rI)
  hf' : ContinuousOn (Function.uncurry f') (Ico 0 t0 ×ˢ Icc ℓ rI)
  hq : ContinuousOn (Function.uncurry q) (Ico 0 t0 ×ˢ Icc ℓ rI)
  hderiv : ∀ t ∈ Ico 0 t0, ∀ x ∈ Icc ℓ rI, HasDerivWithinAt (f t) (f' t x) (Icc ℓ rI) x
  hderiv2 : ∀ t ∈ Ico 0 t0, ∀ x ∈ Icc ℓ rI, HasDerivWithinAt (f' t) (q t x) (Icc ℓ rI) x
  /-- `q_0(0) = 0`, `q_0(x) > 0` for `x ≠ 0` -/
  hq00 : q 0 0 = 0
  hqpos : ∀ x ∈ Icc ℓ rI, x ≠ 0 → 0 < q 0 x
  /-- `q_t(x) = -κ t + λ x^(2m) + r_q(t,x)` with the uniform remainder condition -/
  hrem : ∀ η > 0, ∃ δ ∈ Ioo 0 t0, ∀ t x : ℝ, 0 ≤ t → t < δ → |x| < δ → x ∈ Icc ℓ rI →
    |q t x - (-κ * t + lam * x ^ (2 * m))| ≤ η * (t + |x| ^ (2 * m))

/-- The class `C(I)` of continuous convex functions on `I = [ℓ, rI]`. -/
def convexClass (ℓ rI : ℝ) : Set (ℝ → ℝ) :=
  {h | ContinuousOn h (Icc ℓ rI) ∧ ConvexOn ℝ (Icc ℓ rI) h}

/-- Squared loss `∫_I (h - g)^2`. -/
def sqLoss (g : ℝ → ℝ) (ℓ rI : ℝ) (h : ℝ → ℝ) : ℝ := ∫ x in ℓ..rI, (h x - g x) ^ 2

/-- `E_2(t)` of eq. (1): infimum of the squared loss over continuous convex functions. -/
def E2 (f : ℝ → ℝ → ℝ) (ℓ rI t : ℝ) : ℝ := sInf (sqLoss (f t) ℓ rI '' convexClass ℓ rI)

/-- The leading coefficient `α² σ E_{m,2}` of eq. (9). -/
def lawCoeff (m : ℕ) (κ lam : ℝ) : ℝ :=
  alpha m κ lam ^ 2 * sigma m κ lam * modelLoss m 2 (b2 m)

/-! ## Positivity of E_{m,2} -/

lemma modelLoss_two_pos {m : ℕ} (hm : 1 ≤ m) : 0 < modelLoss m 2 (b2 m) := by
  have hb := b2_mem m hm
  obtain ⟨c, hc, hcb⟩ := exists_sign_change hm hb
  have hψb : psi m (b2 m) < 0 := psi_neg_of_lt_bMax hm hb.1.le hb.2
  have hc0 : 0 < c := by
    rcases hc.1.eq_or_lt with h | h
    · rw [← h, psi_zero] at hcb; linarith
    · exact h
  have hFc : Continuous fun z => |psi m (b2 m) - psi m z| ^ (2 : ℝ) :=
    (Real.continuous_rpow_const (by norm_num)).comp
      ((continuous_const.sub (continuous_psi m)).abs)
  have hpos : 0 < ∫ z in (-c)..c, |psi m (b2 m) - psi m z| ^ (2 : ℝ) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (hFc.intervalIntegrable _ _)
    · intro z hz
      have hz' : |z| < c := abs_lt.mpr hz
      have h1 : psi m c < psi m |z| := psi_strictAnti hm (abs_nonneg z) hz' hc.2
      rw [psi_abs, hcb] at h1
      exact Real.rpow_pos_of_pos (abs_pos.mpr (by linarith)) _
    · linarith
  have hle : ∫ z in (-c)..c, |psi m (b2 m) - psi m z| ^ (2 : ℝ)
      ≤ ∫ z in (-(b2 m))..(b2 m), |psi m (b2 m) - psi m z| ^ (2 : ℝ) :=
    intervalIntegral.integral_mono_interval (by linarith [hc.2, hb.1]) (by linarith)
      (by linarith [hc.2, hb.1])
      (Eventually.of_forall fun z => Real.rpow_nonneg (abs_nonneg _) _)
      (hFc.intervalIntegrable _ _)
  unfold modelLoss
  linarith

/-! ## Positivity of the curvature away from the contact, for small t -/

lemma far_pos {f f' q : ℝ → ℝ → ℝ} {ℓ rI t0 κ lam : ℝ} {m : ℕ}
    (H : ContactHyp f f' q ℓ rI t0 κ lam m) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t2 > 0, ∀ t, 0 ≤ t → t < t2 → ∀ x ∈ Icc ℓ rI, δ ≤ |x| → 0 < q t x := by
  have ht0 := H.ht0
  set S : Set ℝ := Icc ℓ rI ∩ {x | δ ≤ |x|} with hS
  have hScomp : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have hq0c : ContinuousOn (fun x => q 0 x) S := by
    have h1 : ContinuousOn (fun x : ℝ => ((0 : ℝ), x)) S :=
      (continuous_const.prodMk continuous_id).continuousOn
    exact H.hq.comp h1 (fun x hx => ⟨⟨le_rfl, ht0⟩, hx.1⟩)
  have hμ : ∃ μ > 0, ∀ x ∈ S, μ ≤ q 0 x := by
    by_cases hne : S.Nonempty
    · obtain ⟨x0, hx0, hmin⟩ := hScomp.exists_isMinOn hne hq0c
      have hx0' : x0 ≠ 0 := by
        intro h
        have : δ ≤ |x0| := hx0.2
        rw [h, abs_zero] at this; linarith
      exact ⟨q 0 x0, H.hqpos x0 hx0.1 hx0', fun x hx => hmin hx⟩
    · exact ⟨1, one_pos, fun x hx => absurd ⟨x, hx⟩ hne⟩
  obtain ⟨μ, hμpos, hμle⟩ := hμ
  have hKsub : Icc (0 : ℝ) (t0 / 2) ×ˢ Icc ℓ rI ⊆ Ico 0 t0 ×ˢ Icc ℓ rI :=
    prod_mono (fun t ht => ⟨ht.1, by linarith [ht.2]⟩) le_rfl
  have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
    (H.hq.mono hKsub)
  obtain ⟨δ', hδ', hδ'q⟩ := Metric.uniformContinuousOn_iff.mp huc μ hμpos
  refine ⟨min δ' (t0 / 2), lt_min hδ' (by linarith), fun t ht0' ht x hx hxδ => ?_⟩
  have htδ : t < δ' := lt_of_lt_of_le ht (min_le_left _ _)
  have htt : t ≤ t0 / 2 := (lt_of_lt_of_le ht (min_le_right _ _)).le
  have h1 : ((t, x) : ℝ × ℝ) ∈ Icc (0 : ℝ) (t0 / 2) ×ˢ Icc ℓ rI := ⟨⟨ht0', htt⟩, hx⟩
  have h2 : (((0 : ℝ), x) : ℝ × ℝ) ∈ Icc (0 : ℝ) (t0 / 2) ×ˢ Icc ℓ rI :=
    ⟨⟨le_rfl, by linarith⟩, hx⟩
  have hdist : dist ((t, x) : ℝ × ℝ) ((0 : ℝ), x) < δ' := by
    rw [Prod.dist_eq]
    simp only [dist_self, Real.dist_eq, sub_zero]
    rw [abs_of_nonneg ht0']
    exact max_lt htδ hδ'
  have h3 := hδ'q _ h1 _ h2 hdist
  rw [Real.dist_eq] at h3
  have h4 : μ ≤ q 0 x := hμle x ⟨hx, hxδ⟩
  have h5 := (abs_lt.mp h3).1
  simp only [Function.uncurry] at h5
  linarith

/-! ## Uniform control of the rescaled family for small t -/

set_option maxHeartbeats 1600000 in
/-- For every `η > 0`, for all sufficiently small `t > 0`: the rescaled window `[-R r_t, R r_t]`
(`R = b_{m,2} + 1`) lies in `I`; on it `f_t` minus its affine part is within `η d_t` of
`d_t psi_m(x / r_t)`, and its derivative is within `η d_t / r_t` of the model derivative
(this is the C^1 part of the convergence (6)); and `q_t >= 0` outside `(-b r_t, b r_t)`. -/
lemma eventually_control {f f' q : ℝ → ℝ → ℝ} {ℓ rI t0 κ lam : ℝ} {m : ℕ}
    (H : ContactHyp f f' q ℓ rI t0 κ lam m) {η : ℝ} (hη : 0 < η) :
    ∃ t1 > 0, ∀ t, 0 < t → t < t1 →
      t < t0 ∧
      (b2 m + 1) * rScale m κ lam t ≤ min (-ℓ) rI ∧
      (∀ x ∈ Icc (-((b2 m + 1) * rScale m κ lam t)) ((b2 m + 1) * rScale m κ lam t),
        |f t x - f t 0 - f' t 0 * x - dScale m κ lam t * psi m (x / rScale m κ lam t)|
            ≤ η * dScale m κ lam t ∧
        rScale m κ lam t * |f' t x - f' t 0 - Mod' m κ lam t x| ≤ η * dScale m κ lam t) ∧
      (∀ x ∈ Icc ℓ rI, b2 m * rScale m κ lam t ≤ |x| → 0 ≤ q t x) := by
  have hm := H.hm
  have hκ := H.hκ
  have hlam := H.hlam
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hb := b2_mem m hm
  set b := b2 m with hbdef
  set R : ℝ := b + 1 with hRdef
  have hR1 : 1 ≤ R := by linarith [hb.1]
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
  set η2 : ℝ := min κ (lam / 5) with hη2
  have hη2pos : 0 < η2 := lt_min hκ (by positivity)
  obtain ⟨δ1, hδ1, hrem1⟩ := H.hrem η1 hη1pos
  obtain ⟨δ2, hδ2, hrem2⟩ := H.hrem η2 hη2pos
  obtain ⟨t2, ht2, hfar⟩ := far_pos H hδ2.1
  set δm : ℝ := min (min δ1 δ2) (min (-ℓ) rI) with hδm
  have hδmpos : 0 < δm := lt_min (lt_min hδ1.1 hδ2.1) (lt_min (by linarith [H.hℓ]) H.hrI)
  set ρ : ℝ := δm / R with hρ
  have hρpos : 0 < ρ := by positivity
  refine ⟨min (min (min δ1 δ2) t2) (ρ ^ (2 * m) / σ ^ (2 * m)),
    lt_min (lt_min (lt_min hδ1.1 hδ2.1) ht2) (by positivity), fun t ht htt1 => ?_⟩
  have htδ1 : t < δ1 := lt_of_lt_of_le htt1
    ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have htδ2 : t < δ2 := lt_of_lt_of_le htt1
    ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have htt2 : t < t2 := lt_of_lt_of_le htt1 ((min_le_left _ _).trans (min_le_right _ _))
  have htρ : t < ρ ^ (2 * m) / σ ^ (2 * m) := lt_of_lt_of_le htt1 (min_le_right _ _)
  have htt0 : t < t0 := htδ1.trans hδ1.2
  have htmem : t ∈ Ico 0 t0 := ⟨ht.le, htt0⟩
  have S := scales_of_pos hm hκ hlam ht
  set r := rScale m κ lam t with hrdef
  set d := dScale m κ lam t with hddef
  have hr := S.hr
  have hd := S.hd
  have hrpow : r ^ (2 * m) = σ ^ (2 * m) * t := by
    have h1 := S.h1
    rw [hσpow]
    field_simp
    linarith
  have hrρ : r < ρ := by
    have h1 : r ^ (2 * m) < ρ ^ (2 * m) := by
      rw [hrpow]
      have := (lt_div_iff₀ (by positivity)).mp htρ
      linarith
    exact lt_of_pow_lt_pow_left₀ (2 * m) hρpos.le h1
  have hXδ : R * r < δm := by
    have := mul_lt_mul_of_pos_left hrρ hR0
    rwa [hρ, mul_div_cancel₀ _ hR0.ne'] at this
  have hXI : R * r ≤ min (-ℓ) rI := (hXδ.trans_le (min_le_right _ _)).le
  have hXδ1 : R * r < δ1 := hXδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hX0 : 0 ≤ R * r := by positivity
  have hsubX : Icc (-(R * r)) (R * r) ⊆ Icc ℓ rI :=
    Icc_subset_Icc (by linarith [hXI.trans (min_le_left _ _)]) (hXI.trans (min_le_right _ _))
  have htr2 : t * r ^ 2 = cc * d := by
    have h2 := S.h2
    rw [hcc]; field_simp; linarith
  refine ⟨htt0, hXI, ?_, ?_⟩
  · -- closeness to the model
    set B : ℝ := η1 * K1 * t with hB
    have hBb : ∀ x ∈ Icc (-(R * r)) (R * r), |q t x - (-κ * t + lam * x ^ (2 * m))| ≤ B := by
      intro x hx
      have hxabs : |x| ≤ R * r := abs_le.mpr hx
      have h1 := hrem1 t x ht.le htδ1 (lt_of_le_of_lt hxabs hXδ1) (hsubX hx)
      have h2 : |x| ^ (2 * m) ≤ (R * r) ^ (2 * m) := pow_le_pow_left₀ (abs_nonneg x) hxabs _
      have h3 : (R * r) ^ (2 * m) = R ^ (2 * m) * σ ^ (2 * m) * t := by
        rw [mul_pow, hrpow]; ring
      have h4 : η1 * (t + |x| ^ (2 * m)) ≤ η1 * (t + R ^ (2 * m) * σ ^ (2 * m) * t) :=
        mul_le_mul_of_nonneg_left (by linarith) hη1pos.le
      calc |q t x - (-κ * t + lam * x ^ (2 * m))| ≤ η1 * (t + |x| ^ (2 * m)) := h1
        _ ≤ η1 * (t + R ^ (2 * m) * σ ^ (2 * m) * t) := h4
        _ = B := by simp only [hB, hK1]; ring
    have hDb := D_bounds (m := m) (κ := κ) (lam := lam) (t := t) hX0
      (fun x hx => (H.hderiv t htmem x (hsubX hx)).mono hsubX)
      (fun x hx => (H.hderiv2 t htmem x (hsubX hx)).mono hsubX) hBb
    have hBXX : B * (R * r) * (R * r) = η * d := by
      have : B * (R * r) * (R * r) = η1 * K1 * R ^ 2 * (t * r ^ 2) := by
        simp only [hB]; ring
      rw [this, htr2, hη1]
      field_simp
    have hrBX : r * (B * (R * r)) ≤ η * d := by
      have h1 : r * (B * (R * r)) = η1 * K1 * R * (t * r ^ 2) := by simp only [hB]; ring
      have h2 : η1 * K1 * R * (t * r ^ 2) ≤ η1 * K1 * R ^ 2 * (t * r ^ 2) := by
        have hnn : 0 ≤ η1 * K1 * (t * r ^ 2) := by positivity
        have hRR : R ≤ R ^ 2 := by nlinarith only [hR1]
        calc η1 * K1 * R * (t * r ^ 2) = η1 * K1 * (t * r ^ 2) * R := by ring
          _ ≤ η1 * K1 * (t * r ^ 2) * R ^ 2 := mul_le_mul_of_nonneg_left hRR hnn
          _ = η1 * K1 * R ^ 2 * (t * r ^ 2) := by ring
      have h3 : η1 * K1 * R ^ 2 * (t * r ^ 2) = η * d := by
        rw [htr2, hη1]; field_simp
      rw [h1]; exact h2.trans h3.le
    intro x hx
    obtain ⟨hD1, hD0⟩ := hDb x hx
    constructor
    · rw [← Mod_eq_scaled S hκ hlam x, ← hBXX]; exact hD0
    · exact (mul_le_mul_of_nonneg_left hD1 hr.le).trans hrBX
  · -- nonnegative curvature outside the replacement interval
    intro x hx hxb
    rcases lt_or_ge |x| δ2 with hlt | hge
    · have h1 := hrem2 t x ht.le htδ2 hlt hx
      have hy : |x| ^ (2 * m) = x ^ (2 * m) := Even.pow_abs (even_two_mul m) x
      rw [hy] at h1
      set y := x ^ (2 * m) with hydef
      have hy0 : 0 ≤ y := by rw [← hy]; positivity
      have hyb : (b * r) ^ (2 * m) ≤ y := by
        rw [← hy]; exact pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hb.1.le) hr.le) hxb _
      have hb2m : b ^ (2 * m) = (2 * (m : ℝ) + 3) / 3 := b2_pow hm
      have h5 : 5 * κ * t ≤ lam * y := by
        have e : lam * (b * r) ^ (2 * m) = (2 * (m : ℝ) + 3) / 3 * ((2 * m + 1) * κ * t) := by
          rw [mul_pow, hb2m, ← S.h1]; ring
        have h6 : lam * (b * r) ^ (2 * m) ≤ lam * y := mul_le_mul_of_nonneg_left hyb hlam.le
        have h7 : 5 * (κ * t) ≤ (2 * (m : ℝ) + 3) / 3 * ((2 * m + 1) * (κ * t)) := by
          have hkt : 0 ≤ κ * t := by positivity
          have h8 : (5 : ℝ) ≤ (2 * (m : ℝ) + 3) / 3 * (2 * m + 1) := by nlinarith only [hm1]
          linarith only [mul_le_mul_of_nonneg_right h8 hkt]
        linarith only [e, h6, h7]
      have h8 : η2 * y ≤ lam / 5 * y := mul_le_mul_of_nonneg_right (min_le_right _ _) hy0
      have h9 : η2 * t ≤ κ * t := mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le
      have h10 := (abs_le.mp h1).1
      linarith only [h5, h8, h9, h10, mul_nonneg hκ.le ht.le]
    · exact (hfar t ht.le htt2 x hx hge).le

/-! ## Two-sided bounds for small t -/

set_option maxHeartbeats 1600000 in
/-- For every `ε ∈ (0,1)`, for all sufficiently small `t > 0`: the chord replacement is feasible,
and `(1-ε) L_t ≤ E_2(t) ≤ loss(chord) ≤ (1+ε) L_t` with `L_t = r_t d_t² E_{m,2}`. -/
lemma bounds_eps {f f' q : ℝ → ℝ → ℝ} {ℓ rI t0 κ lam : ℝ} {m : ℕ}
    (H : ContactHyp f f' q ℓ rI t0 κ lam m) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ t1 > 0, ∀ t, 0 < t → t < t1 →
      chordRepl (f t) (b2 m * rScale m κ lam t) ∈ convexClass ℓ rI ∧
      (1 - ε) * (rScale m κ lam t * dScale m κ lam t ^ 2 * modelLoss m 2 (b2 m))
        ≤ E2 f ℓ rI t ∧
      E2 f ℓ rI t ≤ sqLoss (f t) ℓ rI (chordRepl (f t) (b2 m * rScale m κ lam t)) ∧
      sqLoss (f t) ℓ rI (chordRepl (f t) (b2 m * rScale m κ lam t))
        ≤ (1 + ε) * (rScale m κ lam t * dScale m κ lam t ^ 2 * modelLoss m 2 (b2 m)) := by
  have hm := H.hm
  have hκ := H.hκ
  have hlam := H.hlam
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hb := b2_mem m hm
  have hE := modelLoss_two_pos hm
  set b := b2 m with hbdef
  set E := modelLoss m 2 b with hEdef
  set R : ℝ := b + 1 with hRdef
  have hb0 : 0 < b := by linarith [hb.1]
  have hR0 : 0 < R := by linarith
  set η : ℝ := min 1 (ε ^ 2 * E / (48 * b)) with hηdef
  have hηpos : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η ^ 2 * (48 * b) ≤ ε ^ 2 * E := by
    have h1 : η ≤ ε ^ 2 * E / (48 * b) := min_le_right _ _
    have h2 : η * (48 * b) ≤ ε ^ 2 * E := (le_div_iff₀ (by positivity)).mp h1
    have h3 : η ^ 2 ≤ η := by nlinarith only [hηpos, hη1]
    exact (mul_le_mul_of_nonneg_right h3 (by positivity : (0:ℝ) ≤ 48 * b)).trans h2
  obtain ⟨t1, ht1, hctl⟩ := eventually_control H hηpos
  refine ⟨t1, ht1, fun t ht htt1 => ?_⟩
  obtain ⟨htt0, hXI, hclose, hqpos⟩ := hctl t ht htt1
  have htmem : t ∈ Ico 0 t0 := ⟨ht.le, htt0⟩
  have S := scales_of_pos hm hκ hlam ht
  set r := rScale m κ lam t with hrdef
  set d := dScale m κ lam t with hddef
  have hr := S.hr
  have hd := S.hd
  set β : ℝ := b * r with hβdef
  have hβ : 0 < β := by positivity
  have hβX : β ≤ R * r := by rw [hβdef, hRdef]; nlinarith only [hr]
  have hℓX : ℓ ≤ -(R * r) := by linarith [hXI.trans (min_le_left _ _)]
  have hXr : R * r ≤ rI := hXI.trans (min_le_right _ _)
  have hℓβ : ℓ ≤ -β := by linarith
  have hβr : β ≤ rI := by linarith
  have hβmem : β ∈ Icc (-(R * r)) (R * r) := ⟨by linarith, hβX⟩
  have hβmem' : -β ∈ Icc (-(R * r)) (R * r) := ⟨by linarith, by linarith⟩
  have hgc : ContinuousOn (f t) (Icc ℓ rI) := fun x hx => (H.hderiv t htmem x hx).continuousWithinAt
  -- data at ±β
  set A : ℝ → ℝ := fun x => f t x - f t 0 - f' t 0 * x - d * psi m (x / r) with hA
  set A1 : ℝ → ℝ := fun x => f' t x - f' t 0 - Mod' m κ lam t x with hA1
  have hAp := abs_le.mp (hclose β hβmem).1
  have hAm := abs_le.mp (hclose (-β) hβmem').1
  have hA1p := (hclose β hβmem).2
  have hA1m := (hclose (-β) hβmem').2
  have hβr' : β / r = b := by rw [hβdef]; field_simp
  have hψm : psi m (-β / r) = psi m (β / r) := by rw [neg_div, psi_neg]
  -- r * Mod'(β) ≥ 2 d
  have hb2m : b ^ (2 * m) = (2 * (m : ℝ) + 3) / 3 := b2_pow hm
  have hModβ : r * Mod' m κ lam t β = b * (2 * ((m : ℝ) + 1) * d) * (2 * m / 3) := by
    have e : lam * (b * r) ^ (2 * m + 1) = b ^ (2 * m) * b * r * ((2 * m + 1) * κ * t) := by
      rw [← S.h1]; ring
    unfold Mod'
    rw [hβdef, e, hb2m, S.h2]
    have hm21 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  have hModβm : Mod' m κ lam t (-β) = -Mod' m κ lam t β := by
    unfold Mod'
    rw [Odd.neg_pow (by exact ⟨m, by ring⟩)]
    ring
  have hMod2 : 2 * d ≤ r * Mod' m κ lam t β := by
    rw [hModβ]
    have h1 : (2 : ℝ) ≤ (m : ℝ) * (m + 1) := by nlinarith only [hm1]
    have h2 : (m : ℝ) * (m + 1) ≤ b * ((m : ℝ) * (m + 1)) :=
      le_mul_of_one_le_left (by positivity) hb.1.le
    have h3 : b * (2 * ((m : ℝ) + 1) * d) * (2 * m / 3) = 4 / 3 * (b * ((m : ℝ) * (m + 1))) * d := by
      ring
    rw [h3]
    have h4 : (2 : ℝ) ≤ b * ((m : ℝ) * (m + 1)) := h1.trans h2
    linarith only [mul_le_mul_of_nonneg_right h4 hd.le, hd]
  -- slope conditions
  set s : ℝ := (f t β - f t (-β)) / (2 * β) with hs
  have hs_eq : r * s = r * f' t 0 + (A β - A (-β)) / (2 * b) := by
    simp only [hs, hA]
    rw [hψm, hβdef]
    field_simp
    ring
  have hAdiff : |(A β - A (-β)) / (2 * b)| ≤ η * d := by
    rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < 2 * b), div_le_iff₀ (by linarith)]
    have : |A β - A (-β)| ≤ 2 * (η * d) := by
      rw [abs_le]; constructor <;> linarith [hAp.1, hAp.2, hAm.1, hAm.2]
    have hηd : 0 ≤ η * d := by positivity
    calc |A β - A (-β)| ≤ 2 * (η * d) := this
      _ ≤ η * d * (2 * b) := by nlinarith only [hηd, hb.1]
  have hηd1 : η * d ≤ d := by nlinarith only [hη1, hd]
  have hslopeR : s ≤ f' t β := by
    have h1 : r * f' t β = r * f' t 0 + r * Mod' m κ lam t β + r * A1 β := by
      simp only [hA1]; ring
    have h2 := abs_le.mp (by rw [abs_mul, abs_of_pos hr]; exact hA1p : |r * A1 β| ≤ η * d)
    have h3 := abs_le.mp hAdiff
    have h4 : r * s ≤ r * f' t β := by rw [hs_eq, h1]; linarith only [h2.1, h3.2, hMod2, hηd1]
    exact le_of_mul_le_mul_left h4 hr
  have hslopeL : f' t (-β) ≤ s := by
    have h1 : r * f' t (-β) = r * f' t 0 - r * Mod' m κ lam t β + r * A1 (-β) := by
      simp only [hA1]; rw [hModβm]; ring
    have h2 := abs_le.mp (by rw [abs_mul, abs_of_pos hr]; exact hA1m : |r * A1 (-β)| ≤ η * d)
    have h3 := abs_le.mp hAdiff
    have h4 : r * f' t (-β) ≤ r * s := by rw [hs_eq, h1]; linarith only [h2.2, h3.1, hMod2, hηd1]
    exact le_of_mul_le_mul_left h4 hr
  -- feasibility of the chord replacement
  have hfeas : chordRepl (f t) β ∈ convexClass ℓ rI :=
    ⟨chordRepl_continuousOn hβ hℓβ hβr hgc,
      chordRepl_convex hβ hℓβ hβr (H.hderiv t htmem) (H.hderiv2 t htmem) hqpos hslopeR hslopeL⟩
  have hrd : 0 < r * d ^ 2 := by positivity
  have hΔX : ∀ x ∈ Icc (-(R * r)) (R * r),
      |f t x - f t 0 - f' t 0 * x - d * psi m (x / r)| ≤ η * d := fun x hx => (hclose x hx).1
  have hΔβ : ∀ x ∈ Icc (-(b * r)) (b * r),
      |f t x - f t 0 - f' t 0 * x - d * psi m (x / r)| ≤ η * d := fun x hx =>
    hΔX x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hRb : R ≤ 2 * b := by linarith [hb.1]
  have hε2E : 0 ≤ ε ^ 2 * E := by positivity
  -- lower bound
  have hlower : ∀ h ∈ convexClass ℓ rI,
      (1 - ε) * (r * d ^ 2 * E) ≤ sqLoss (f t) ℓ rI h := by
    intro h hh
    have h1 := loss_lower hm hr hd (by linarith : b2 m < R) hℓX hXr hgc hΔX
      (by linarith : (0:ℝ) < ε / 2) (by linarith : ε / 2 < 1) hh.1 hh.2
    have hA' : 1 / (ε / 2) * (η * d) ^ 2 * (2 * (R * r)) = (4 * R * η ^ 2) * (r * d ^ 2) / ε := by
      field_simp; ring
    have hA2 : (4 * R * η ^ 2) * (r * d ^ 2) / ε ≤ ε / 2 * (r * d ^ 2 * E) := by
      rw [div_le_iff₀ hε]
      have h8 : 4 * R * η ^ 2 ≤ ε ^ 2 * E / 2 := by
        linarith only [mul_nonneg (sub_nonneg.mpr hRb) (sq_nonneg η), hη2, hε2E]
      calc (4 * R * η ^ 2) * (r * d ^ 2) ≤ (ε ^ 2 * E / 2) * (r * d ^ 2) :=
            mul_le_mul_of_nonneg_right h8 hrd.le
        _ = ε / 2 * (r * d ^ 2 * E) * ε := by ring
    unfold sqLoss
    rw [hA'] at h1
    linarith only [h1, hA2]
  have hbdd : BddBelow (sqLoss (f t) ℓ rI '' convexClass ℓ rI) :=
    ⟨(1 - ε) * (r * d ^ 2 * E), by rintro _ ⟨h, hh, rfl⟩; exact hlower h hh⟩
  have hE2low : (1 - ε) * (r * d ^ 2 * E) ≤ E2 f ℓ rI t := by
    unfold E2
    apply le_csInf ⟨_, mem_image_of_mem _ hfeas⟩
    rintro _ ⟨h, hh, rfl⟩
    exact hlower h hh
  have hE2up : E2 f ℓ rI t ≤ sqLoss (f t) ℓ rI (chordRepl (f t) β) :=
    csInf_le hbdd (mem_image_of_mem _ hfeas)
  -- upper bound
  have hupper : sqLoss (f t) ℓ rI (chordRepl (f t) β) ≤ (1 + ε) * (r * d ^ 2 * E) := by
    have h1 := loss_upper (m := m) (d := d) hr hb0 hℓβ hβr hgc hΔβ (by linarith : (0:ℝ) < ε / 2)
    have hB' : (1 + 1 / (ε / 2)) * (2 * (η * d)) ^ 2 * (2 * (b * r))
        = ((ε + 2) * 8 * b * η ^ 2) * (r * d ^ 2) / ε := by
      field_simp; ring
    have hB2 : ((ε + 2) * 8 * b * η ^ 2) * (r * d ^ 2) / ε ≤ ε / 2 * (r * d ^ 2 * E) := by
      rw [div_le_iff₀ hε]
      have h8 : (ε + 2) * 8 * b * η ^ 2 ≤ ε ^ 2 * E / 2 := by
        have h9 : (ε + 2) * (8 * b * η ^ 2) ≤ 3 * (8 * b * η ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith only [hε1]) (by positivity)
        linarith only [h9, hη2, hε2E]
      calc ((ε + 2) * 8 * b * η ^ 2) * (r * d ^ 2) ≤ (ε ^ 2 * E / 2) * (r * d ^ 2) :=
            mul_le_mul_of_nonneg_right h8 hrd.le
        _ = ε / 2 * (r * d ^ 2 * E) * ε := by ring
    unfold sqLoss
    rw [hB'] at h1
    linarith only [h1, hB2]
  exact ⟨hfeas, hE2low, hE2up, hupper⟩

/-! ## Theorem 1 -/

lemma lawCoeff_pos {m : ℕ} (hm : 1 ≤ m) {κ lam : ℝ} (hκ : 0 < κ) (hlam : 0 < lam) :
    0 < lawCoeff m κ lam := by
  unfold lawCoeff
  have h1 := alpha_pos (m := m) hκ hlam
  have h2 := sigma_pos (m := m) hκ hlam
  have h3 := modelLoss_two_pos hm
  positivity

lemma scale_eq_law {m : ℕ} (hm : 1 ≤ m) (κ lam t : ℝ) (ht : 0 < t) :
    rScale m κ lam t * dScale m κ lam t ^ 2 * modelLoss m 2 (b2 m)
      = lawCoeff m κ lam * t ^ (2 + 5 / (2 * (m : ℝ))) := by
  rw [scale_product m hm κ lam t ht]; unfold lawCoeff; ring

/-- Squeeze helper: a quantity trapped between `(1-ε) L_t` and `(1+ε) L_t` for all small t,
for every ε in (0,1), is asymptotic to `L_t`. -/
lemma tendsto_ratio_of_bounds {u L : ℝ → ℝ}
    (hL : ∀ t, 0 < t → 0 < L t)
    (h : ∀ ε, 0 < ε → ε < 1 → ∃ t1 > 0, ∀ t, 0 < t → t < t1 →
      (1 - ε) * L t ≤ u t ∧ u t ≤ (1 + ε) * L t) :
    Tendsto (fun t => u t / L t) (𝓝[>] 0) (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ε' : ℝ := min (ε / 2) (1 / 2) with hε'
  have hε'pos : 0 < ε' := lt_min (by linarith) (by norm_num)
  have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε'ε : ε' < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨t1, ht1, hb⟩ := h ε' hε'pos hε'1
  filter_upwards [Ioo_mem_nhdsGT ht1] with t ht
  obtain ⟨h1, h2⟩ := hb t ht.1 ht.2
  have hLt := hL t ht.1
  rw [Real.dist_eq, abs_lt]
  constructor
  · have : 1 - ε' ≤ u t / L t := by rw [le_div_iff₀ hLt]; exact h1
    linarith
  · have : u t / L t ≤ 1 + ε' := by rw [div_le_iff₀ hLt]; exact h2
    linarith

/-- **Theorem 1, eq. (9).** Under hypothesis (4) with its regularity and uniform remainder
assumptions, `E_2(t) ~ α² σ E_{m,2} t^(2 + 5/(2m))` as `t → 0+`. -/
theorem theorem1 {f f' q : ℝ → ℝ → ℝ} {ℓ rI t0 κ lam : ℝ} {m : ℕ}
    (H : ContactHyp f f' q ℓ rI t0 κ lam m) :
    Tendsto (fun t => E2 f ℓ rI t / (lawCoeff m κ lam * t ^ (2 + 5 / (2 * (m : ℝ)))))
      (𝓝[>] 0) (𝓝 1) := by
  apply tendsto_ratio_of_bounds
  · intro t ht
    exact mul_pos (lawCoeff_pos H.hm H.hκ H.hlam) (Real.rpow_pos_of_pos ht _)
  · intro ε hε hε1
    obtain ⟨t1, ht1, hb⟩ := bounds_eps H hε hε1
    refine ⟨t1, ht1, fun t ht htt1 => ?_⟩
    obtain ⟨-, h1, h2, h3⟩ := hb t ht htt1
    rw [scale_eq_law H.hm κ lam t ht] at h1 h3
    exact ⟨h1, h2.trans h3⟩

/-- **Theorem 1, last sentence.** Replacing `f_t` on `[-b_{m,2} r_t, b_{m,2} r_t]` by its endpoint
chord gives a feasible (continuous convex) approximation for all sufficiently small `t > 0`, and
its loss attains the leading loss: `loss ~ α² σ E_{m,2} t^(2 + 5/(2m))`. -/
theorem theorem1_chord {f f' q : ℝ → ℝ → ℝ} {ℓ rI t0 κ lam : ℝ} {m : ℕ}
    (H : ContactHyp f f' q ℓ rI t0 κ lam m) :
    (∀ᶠ t in 𝓝[>] 0, chordRepl (f t) (b2 m * rScale m κ lam t) ∈ convexClass ℓ rI) ∧
    Tendsto (fun t => sqLoss (f t) ℓ rI (chordRepl (f t) (b2 m * rScale m κ lam t))
      / (lawCoeff m κ lam * t ^ (2 + 5 / (2 * (m : ℝ))))) (𝓝[>] 0) (𝓝 1) := by
  constructor
  · obtain ⟨t1, ht1, hb⟩ := bounds_eps H (ε := 1 / 2) (by norm_num) (by norm_num)
    filter_upwards [Ioo_mem_nhdsGT ht1] with t ht
    exact (hb t ht.1 ht.2).1
  · apply tendsto_ratio_of_bounds
    · intro t ht
      exact mul_pos (lawCoeff_pos H.hm H.hκ H.hlam) (Real.rpow_pos_of_pos ht _)
    · intro ε hε hε1
      obtain ⟨t1, ht1, hb⟩ := bounds_eps H hε hε1
      refine ⟨t1, ht1, fun t ht htt1 => ?_⟩
      obtain ⟨-, h1, h2, h3⟩ := hb t ht htt1
      rw [scale_eq_law H.hm κ lam t ht] at h1 h3
      exact ⟨h1.trans h2, h3⟩

/-- **Theorem 1, eq. (10).** For quadratic contact (`m = 1`):
`E_2(t) ~ (80 √5 / 567) κ^(9/2) / λ^(5/2) t^(9/2)`. -/
theorem theorem1_ninehalf {f f' q : ℝ → ℝ → ℝ} {ℓ rI t0 κ lam : ℝ}
    (H : ContactHyp f f' q ℓ rI t0 κ lam 1) :
    Tendsto (fun t => E2 f ℓ rI t
      / (80 * Real.sqrt 5 / 567 * (κ ^ (9 / 2 : ℝ) / lam ^ (5 / 2 : ℝ)) * t ^ (9 / 2 : ℝ)))
      (𝓝[>] 0) (𝓝 1) := by
  have h := theorem1 H
  have e1 : lawCoeff 1 κ lam = 80 * Real.sqrt 5 / 567 * (κ ^ (9 / 2 : ℝ) / lam ^ (5 / 2 : ℝ)) :=
    coeff_ninehalf κ lam H.hκ H.hlam
  have e2 : (2 + 5 / (2 * ((1 : ℕ) : ℝ))) = (9 / 2 : ℝ) := by norm_num
  rw [e1, e2] at h
  exact h

end

end PredictConvexFitLoss

#print axioms PredictConvexFitLoss.theorem1
#print axioms PredictConvexFitLoss.theorem1_chord
#print axioms PredictConvexFitLoss.theorem1_ninehalf
