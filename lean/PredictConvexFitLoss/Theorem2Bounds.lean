/-
Theorem 2 (eq. (12)): the angular law for support functions.

Main results:
* `theorem2_lower`   : the lower half of eq. (12): for every `ε ∈ (0,1)`, eventually as `t → 0+`,
  `(1-ε) α^p σ E_{m,p} t^ν ≤ ∫_T |h - f_t|^p` for EVERY `h ∈ H`, hence `≤ E_p(t)`.
* `theorem2_of_feasible` : Theorem 2 given the feasibility `hfeas`
  in `H` of the sine replacement (proved in `Theorem2.lean`): `E_p(t) / (α^p σ E_{m,p} t^ν) → 1`, and the loss of the
  sine replacement has the same asymptotics.
* `theorem2_upper_replacement` : without any feasibility hypothesis, the loss of the sine
  replacement is eventually `≤ (1+ε) α^p σ E_{m,p} t^ν`.
-/
import PredictConvexFitLoss.Theorem2Lemmas

open MeasureTheory Set Filter Topology
open scoped Real

namespace PredictConvexFitLoss

noncomputable section

/-! ## Small helpers -/

lemma exists_small_of_continuousAt {F : ℝ → ℝ} (hF : ContinuousAt F 0) (h0 : F 0 = 1) {ν : ℝ}
    (hν : 0 < ν) : ∃ s, 0 < s ∧ s < 1 ∧ F s < 1 + ν := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hF ν hν
  have hs0 : (0 : ℝ) < min (δ / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  refine ⟨min (δ / 2) (1 / 2), hs0, lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_⟩
  have h1 : dist (min (δ / 2) (1 / 2)) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs0]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h2 := h h1
  rw [Real.dist_eq, h0] at h2
  linarith [(abs_lt.mp h2).2]

/-- Squeeze helper with `Eventually` hypotheses. -/
lemma tendsto_ratio_of_eventually {u L : ℝ → ℝ} (hL : ∀ t, 0 < t → 0 < L t)
    (h : ∀ ε, 0 < ε → ε < 1 → ∀ᶠ t in 𝓝[>] 0, (1 - ε) * L t ≤ u t ∧ u t ≤ (1 + ε) * L t) :
    Tendsto (fun t => u t / L t) (𝓝[>] 0) (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ε' : ℝ := min (ε / 2) (1 / 2) with hε'
  have hε'pos : 0 < ε' := lt_min (by linarith) (by norm_num)
  have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε'ε : ε' < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  filter_upwards [h ε' hε'pos hε'1, self_mem_nhdsWithin] with t ht ht0
  obtain ⟨h1, h2⟩ := ht
  have hLt := hL t ht0
  rw [Real.dist_eq, abs_lt]
  constructor
  · have : 1 - ε' ≤ u t / L t := by rw [le_div_iff₀ hLt]; exact h1
    linarith
  · have : u t / L t ≤ 1 + ε' := by rw [div_le_iff₀ hLt]; exact h2
    linarith

lemma scale_eq_law_p {m : ℕ} (hm : 1 ≤ m) {κ lam : ℝ} (hκ : 0 < κ) (hlam : 0 < lam) (p b : ℝ)
    {t : ℝ} (ht : 0 < t) :
    rScale m κ lam t * dScale m κ lam t ^ p * modelLoss m p b
      = alpha m κ lam ^ p * sigma m κ lam * modelLoss m p b * t ^ lawExponent m p := by
  rw [scale_product_rpow m hm κ lam t p hκ hlam ht]; ring

lemma law_pos {m : ℕ} (hm : 1 ≤ m) {κ lam : ℝ} (hκ : 0 < κ) (hlam : 0 < lam) {p b : ℝ}
    (hp : 1 < p) (hb : b ∈ Ioo 1 (bMax m)) {t : ℝ} (ht : 0 < t) :
    0 < alpha m κ lam ^ p * sigma m κ lam * modelLoss m p b * t ^ lawExponent m p :=
  mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (alpha_pos hκ hlam) _) (sigma_pos hκ hlam))
    (modelLoss_pos hm (by linarith) hb)) (Real.rpow_pos_of_pos ht _)

lemma angLoss_nonneg (p : ℝ) (g h : ℝ → ℝ) : 0 ≤ ∫ θ in (-π)..π, |h θ - g θ| ^ p :=
  intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
    (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)

lemma angLoss_bddBelow (p : ℝ) (g : ℝ → ℝ) :
    BddBelow ((fun h : ℝ → ℝ => ∫ θ in (-π)..π, |h θ - g θ| ^ p) '' supportClass) :=
  ⟨0, by rintro _ ⟨h, -, rfl⟩; exact angLoss_nonneg p g h⟩

/-! ## Bounds for small t -/

set_option maxHeartbeats 1600000 in
/-- For every `ε ∈ (0,1)`, for all sufficiently small `t > 0`, every `h ∈ H` has loss at least
`(1-ε) r_t d_t^p E_{m,p}`. -/
lemma lower_eps {f f' f'' : ℝ → ℝ → ℝ} {t0 κ lam p b : ℝ} {m : ℕ}
    (hderiv : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f t) (f' t θ) θ)
    (hderiv2 : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f' t) (f'' t θ) θ)
    (hκ : 0 < κ) (hlam : 0 < lam) (hm : 1 ≤ m)
    (hrem : ∀ η > 0, ∃ δ ∈ Ioo 0 t0, ∀ t θ : ℝ, 0 ≤ t → t < δ → |θ| < δ →
      |f'' t θ + f t θ - (-κ * t + lam * θ ^ (2 * m))| ≤ η * (t + |θ| ^ (2 * m)))
    (hp : 1 < p) (hb : b ∈ Ioo 1 (bMax m)) (hbal : balance m p b = 0)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ t1 > 0, ∀ t, 0 < t → t < t1 → ∀ h ∈ supportClass,
      (1 - ε) * (rScale m κ lam t * dScale m κ lam t ^ p * modelLoss m p b)
        ≤ ∫ θ in (-π)..π, |h θ - f t θ| ^ p := by
  have hp0 : 0 < p := by linarith
  have hE : 0 < modelLoss m p b := modelLoss_pos hm hp0.le hb
  have hb1 := hb.1
  set R : ℝ := b + 1 with hRdef
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hRne : R ≠ 0 := hR0.ne'
  have hε2 : (1 - ε / 2) ≠ 0 := by linarith
  set M : ℝ := 1 / (1 - ε / 2) with hM
  have hM1 : 1 < M := by rw [hM, lt_div_iff₀ (by linarith)]; linarith
  set ν : ℝ := min 1 ((M - 1) / 3) with hν
  have hνpos : 0 < ν := lt_min one_pos (by linarith)
  have hν1 : ν ≤ 1 := min_le_left _ _
  have hνM : (1 + ν) * (1 + ν) ≤ M := by
    have h1 : ν ≤ (M - 1) / 3 := min_le_right _ _
    nlinarith only [h1, mul_le_mul_of_nonneg_left hν1 hνpos.le]
  have hFθ : ContinuousAt (fun s : ℝ => (1 - s) ^ (1 - p)) 0 :=
    ContinuousAt.rpow_const (by fun_prop) (Or.inl (by simp))
  obtain ⟨θ, hθ0, hθ1, hθA⟩ := exists_small_of_continuousAt hFθ (by simp) hνpos
  have hFρ : ContinuousAt (fun s : ℝ => (1 + s ^ 2) ^ ((p + 2) / 2)) 0 :=
    (continuous_weight p).continuousAt
  obtain ⟨ρ, hρ0, hρ1, hρW⟩ := exists_small_of_continuousAt hFρ (by simp) hνpos
  have hCpos : 0 < θ ^ (1 - p) := Real.rpow_pos_of_pos hθ0 _
  have hCne : θ ^ (1 - p) ≠ 0 := hCpos.ne'
  set τ : ℝ := ε * modelLoss m p b / (4 * R * θ ^ (1 - p)) with hτ
  have hτpos : 0 < τ := by positivity
  set η : ℝ := τ ^ (1 / p) with hη
  have hηpos : 0 < η := Real.rpow_pos_of_pos hτpos _
  have hηp : η ^ p = τ := by
    rw [hη, ← Real.rpow_mul hτpos.le, one_div, inv_mul_cancel₀ hp0.ne', Real.rpow_one]
  obtain ⟨t1, ht1, hctl⟩ := chart_control hderiv hderiv2 hκ hlam hm hrem hR1 hρ0 hηpos
  refine ⟨t1, ht1, fun t ht htt1 h hh => ?_⟩
  obtain ⟨htt0, hXρ, hclose⟩ := hctl t ht htt1
  have htmem : t ∈ Ico 0 t0 := ⟨ht.le, htt0⟩
  have S := scales_of_pos hm hκ hlam ht
  set r := rScale m κ lam t with hrdef
  set d := dScale m κ lam t with hddef
  have hr := S.hr
  have hd := S.hd
  have hgc : Continuous (f t) :=
    continuous_iff_continuousAt.mpr fun θ => (hderiv t htmem θ).continuousAt
  have hlow := angular_lower hm hp hb hbal hr hd (by linarith : b < R) hgc hclose hθ0 hθ1 hh
  have hL0 := angLoss_nonneg p (f t) h
  set L : ℝ := ∫ θ in (-π)..π, |h θ - f t θ| ^ p with hL
  have hdp : 0 < d ^ p := Real.rpow_pos_of_pos hd p
  have hT0 : 0 < r * d ^ p * modelLoss m p b := mul_pos (mul_pos hr hdp) hE
  have hterm : θ ^ (1 - p) * (η * d) ^ p * (2 * (R * r))
      = ε / 2 * (r * d ^ p * modelLoss m p b) := by
    rw [Real.mul_rpow hηpos.le hd.le, hηp, hτ]
    field_simp
    ring
  set T : ℝ := r * d ^ p * modelLoss m p b with hT
  have hW0 : 0 ≤ (1 + (R * r) ^ 2) ^ ((p + 2) / 2) := (weight_pos p _).le
  have hW : (1 + (R * r) ^ 2) ^ ((p + 2) / 2) ≤ 1 + ν := by
    have h1 : (1 + (R * r) ^ 2) ^ ((p + 2) / 2) ≤ (1 + ρ ^ 2) ^ ((p + 2) / 2) := by
      apply Real.rpow_le_rpow (by positivity) _ (by linarith)
      have : (R * r) ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (by positivity) hXρ 2
      linarith
    linarith
  have hAW : (1 - θ) ^ (1 - p) * ((1 + (R * r) ^ 2) ^ ((p + 2) / 2) * L) ≤ M * L := by
    have h2 : (1 - θ) ^ (1 - p) * (1 + (R * r) ^ 2) ^ ((p + 2) / 2) ≤ (1 + ν) * (1 + ν) :=
      mul_le_mul hθA.le hW hW0 (by linarith)
    calc (1 - θ) ^ (1 - p) * ((1 + (R * r) ^ 2) ^ ((p + 2) / 2) * L)
        = ((1 - θ) ^ (1 - p) * (1 + (R * r) ^ 2) ^ ((p + 2) / 2)) * L := by ring
      _ ≤ M * L := mul_le_mul_of_nonneg_right (h2.trans hνM) hL0
  rw [hterm] at hlow
  have h3 : (1 - ε / 2) * T ≤ M * L := by linarith only [hlow, hAW]
  have h4 : (1 - ε / 2) * ((1 - ε / 2) * T) ≤ (1 - ε / 2) * (M * L) :=
    mul_le_mul_of_nonneg_left h3 (by linarith)
  have h5 : (1 - ε / 2) * (M * L) = L := by
    rw [hM, ← mul_assoc, mul_one_div_cancel hε2, one_mul]
  have h6 : (1 - ε) * T ≤ (1 - ε / 2) * ((1 - ε / 2) * T) := by
    nlinarith only [mul_nonneg (sq_nonneg ε) hT0.le]
  linarith only [h4, h5, h6]

set_option maxHeartbeats 1600000 in
/-- For every `ε ∈ (0,1)`, for all sufficiently small `t > 0`, the sine replacement on
`[-β_t, β_t]`, `β_t = arctan(b r_t)`, has loss at most `(1+ε) r_t d_t^p E_{m,p}`. -/
lemma upper_eps {f f' f'' : ℝ → ℝ → ℝ} {t0 κ lam p b : ℝ} {m : ℕ}
    (hderiv : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f t) (f' t θ) θ)
    (hderiv2 : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f' t) (f'' t θ) θ)
    (hκ : 0 < κ) (hlam : 0 < lam) (hm : 1 ≤ m)
    (hrem : ∀ η > 0, ∃ δ ∈ Ioo 0 t0, ∀ t θ : ℝ, 0 ≤ t → t < δ → |θ| < δ →
      |f'' t θ + f t θ - (-κ * t + lam * θ ^ (2 * m))| ≤ η * (t + |θ| ^ (2 * m)))
    (hp : 1 < p) (hb : b ∈ Ioo 1 (bMax m))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t1 > 0, ∀ t, 0 < t → t < t1 →
      ∫ θ in (-π)..π, |sineRepl (f t) (Real.arctan (b * rScale m κ lam t)) θ - f t θ| ^ p
        ≤ (1 + ε) * (rScale m κ lam t * dScale m κ lam t ^ p * modelLoss m p b) := by
  have hp0 : 0 < p := by linarith
  have hE : 0 < modelLoss m p b := modelLoss_pos hm hp0.le hb
  have hb1 := hb.1
  have hb0 : 0 < b := by linarith
  have hbne : b ≠ 0 := hb0.ne'
  have hFθ : ContinuousAt (fun s : ℝ => (1 - s) ^ (1 - p)) 0 :=
    ContinuousAt.rpow_const (by fun_prop) (Or.inl (by simp))
  obtain ⟨θ, hθ0, hθ1, hθA⟩ :=
    exists_small_of_continuousAt hFθ (by simp) (by linarith : (0 : ℝ) < ε / 2)
  have hCpos : 0 < θ ^ (1 - p) := Real.rpow_pos_of_pos hθ0 _
  have hCne : θ ^ (1 - p) ≠ 0 := hCpos.ne'
  set τ : ℝ := ε * modelLoss m p b / (4 * b * θ ^ (1 - p)) with hτ
  have hτpos : 0 < τ := by positivity
  set η : ℝ := τ ^ (1 / p) / 2 with hη
  have hηpos : 0 < η := div_pos (Real.rpow_pos_of_pos hτpos _) (by norm_num)
  have h2η : 2 * η = τ ^ (1 / p) := by rw [hη]; ring
  have hηp : (2 * η) ^ p = τ := by
    rw [h2η, ← Real.rpow_mul hτpos.le, one_div, inv_mul_cancel₀ hp0.ne', Real.rpow_one]
  obtain ⟨t1, ht1, hctl⟩ :=
    chart_control hderiv hderiv2 hκ hlam hm hrem hb1.le one_pos hηpos
  refine ⟨t1, ht1, fun t ht htt1 => ?_⟩
  obtain ⟨htt0, -, hclose⟩ := hctl t ht htt1
  have htmem : t ∈ Ico 0 t0 := ⟨ht.le, htt0⟩
  have S := scales_of_pos hm hκ hlam ht
  set r := rScale m κ lam t with hrdef
  set d := dScale m κ lam t with hddef
  have hr := S.hr
  have hd := S.hd
  have hgc : Continuous (f t) :=
    continuous_iff_continuousAt.mpr fun θ => (hderiv t htmem θ).continuousAt
  have hup := angular_upper hp hr hd hb0 hgc hclose hθ0 hθ1
  have hdp : 0 < d ^ p := Real.rpow_pos_of_pos hd p
  have hT0 : 0 < r * d ^ p * modelLoss m p b := mul_pos (mul_pos hr hdp) hE
  have hterm : θ ^ (1 - p) * (2 * (η * d)) ^ p * (2 * (b * r))
      = ε / 2 * (r * d ^ p * modelLoss m p b) := by
    rw [show 2 * (η * d) = (2 * η) * d by ring, Real.mul_rpow (by positivity) hd.le, hηp, hτ]
    field_simp
    ring
  rw [hterm] at hup
  have hA : (1 - θ) ^ (1 - p) * (r * d ^ p * modelLoss m p b)
      ≤ (1 + ε / 2) * (r * d ^ p * modelLoss m p b) :=
    mul_le_mul_of_nonneg_right hθA.le hT0.le
  linarith only [hup, hA]

/-! ## Theorem 2 -/

/-- **Theorem 2, lower bound** (the lower half of eq. (12)), under the hypotheses of
Theorem 2: for every `ε ∈ (0,1)`, eventually as `t → 0+`,
`(1-ε) α^p σ E_{m,p} t^ν ≤ ∫_T |h - f_t|^p dθ` for every `h ∈ H`, and hence
`(1-ε) α^p σ E_{m,p} t^ν ≤ E_p(t)`. -/
theorem theorem2_lower
    {f f' f'' : ℝ → ℝ → ℝ} {t0 κ lam p b : ℝ} {m : ℕ}
    (ht0 : 0 < t0)
    (hpos : ∀ t ∈ Ico 0 t0, ∀ θ, 0 < f t θ)
    (hper : ∀ t ∈ Ico 0 t0, Function.Periodic (f t) (2 * π))
    (hf : ContinuousOn (Function.uncurry f) (Ico 0 t0 ×ˢ (univ : Set ℝ)))
    (hf' : ContinuousOn (Function.uncurry f') (Ico 0 t0 ×ˢ (univ : Set ℝ)))
    (hf'' : ContinuousOn (Function.uncurry f'') (Ico 0 t0 ×ˢ (univ : Set ℝ)))
    (hderiv : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f t) (f' t θ) θ)
    (hderiv2 : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f' t) (f'' t θ) θ)
    (hκ : 0 < κ) (hlam : 0 < lam) (hm : 1 ≤ m)
    (hq00 : f'' 0 0 + f 0 0 = 0)
    (hqpos : ∀ θ, Real.cos θ ≠ 1 → 0 < f'' 0 θ + f 0 θ)
    (hrem : ∀ η > 0, ∃ δ ∈ Ioo 0 t0, ∀ t θ : ℝ, 0 ≤ t → t < δ → |θ| < δ →
      |f'' t θ + f t θ - (-κ * t + lam * θ ^ (2 * m))| ≤ η * (t + |θ| ^ (2 * m)))
    (hp : 1 < p) (hb : b ∈ Ioo 1 (bMax m)) (hbal : balance m p b = 0)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    (∀ᶠ t in 𝓝[>] 0, ∀ h ∈ supportClass,
      (1 - ε) * (alpha m κ lam ^ p * sigma m κ lam * modelLoss m p b * t ^ lawExponent m p)
        ≤ ∫ θ in (-π)..π, |h θ - f t θ| ^ p) ∧
    (∀ᶠ t in 𝓝[>] 0,
      (1 - ε) * (alpha m κ lam ^ p * sigma m κ lam * modelLoss m p b * t ^ lawExponent m p)
        ≤ sInf ((fun h : ℝ → ℝ => ∫ θ in (-π)..π, |h θ - f t θ| ^ p) '' supportClass)) := by
  obtain ⟨t1, ht1, hlow⟩ := lower_eps hderiv hderiv2 hκ hlam hm hrem hp hb hbal hε hε1
  have key : ∀ᶠ t in 𝓝[>] 0, ∀ h ∈ supportClass,
      (1 - ε) * (alpha m κ lam ^ p * sigma m κ lam * modelLoss m p b * t ^ lawExponent m p)
        ≤ ∫ θ in (-π)..π, |h θ - f t θ| ^ p := by
    filter_upwards [Ioo_mem_nhdsGT ht1] with t ht h hh
    have h1 := hlow t ht.1 ht.2 h hh
    rw [scale_eq_law_p hm hκ hlam p b ht.1] at h1
    exact h1
  refine ⟨key, ?_⟩
  filter_upwards [key] with t ht
  apply le_csInf (supportClass_nonempty.image _)
  rintro _ ⟨h, hh, rfl⟩
  exact ht h hh

/-- The loss of the paper's sine replacement is eventually at most `(1+ε) α^p σ E_{m,p} t^ν`
(no feasibility hypothesis is needed for this bound on the replacement's loss). -/
theorem theorem2_upper_replacement
    {f f' f'' : ℝ → ℝ → ℝ} {t0 κ lam p b : ℝ} {m : ℕ}
    (hderiv : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f t) (f' t θ) θ)
    (hderiv2 : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f' t) (f'' t θ) θ)
    (hκ : 0 < κ) (hlam : 0 < lam) (hm : 1 ≤ m)
    (hrem : ∀ η > 0, ∃ δ ∈ Ioo 0 t0, ∀ t θ : ℝ, 0 ≤ t → t < δ → |θ| < δ →
      |f'' t θ + f t θ - (-κ * t + lam * θ ^ (2 * m))| ≤ η * (t + |θ| ^ (2 * m)))
    (hp : 1 < p) (hb : b ∈ Ioo 1 (bMax m))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] 0,
      ∫ θ in (-π)..π, |sineRepl (f t) (Real.arctan (b * rScale m κ lam t)) θ - f t θ| ^ p
        ≤ (1 + ε)
          * (alpha m κ lam ^ p * sigma m κ lam * modelLoss m p b * t ^ lawExponent m p) := by
  obtain ⟨t1, ht1, hup⟩ := upper_eps hderiv hderiv2 hκ hlam hm hrem hp hb hε
  filter_upwards [Ioo_mem_nhdsGT ht1] with t ht
  have h1 := hup t ht.1 ht.2
  rw [scale_eq_law_p hm hκ hlam p b ht.1] at h1
  exact h1

/-- Theorem 2 with the hypothesis `hfeas`, the feasibility in H of the
paper's replacement, which the paper derives from a cited characterization of support functions
(h ≥ 0, h''+h ≥ 0 as a measure) that is not formalized.

All other hypotheses are those of Theorem 2.  Conclusions:
`E_p(t) / (α^p σ E_{m,p} t^ν) → 1` as `t → 0+` (eq.
(12)), and the loss of the sine replacement `sineRepl (f t) (arctan (b r_t))` divided by the same
quantity also tends to 1. -/
theorem theorem2_of_feasible
    {f f' f'' : ℝ → ℝ → ℝ} {t0 κ lam p b : ℝ} {m : ℕ}
    (ht0 : 0 < t0)
    (hpos : ∀ t ∈ Ico 0 t0, ∀ θ, 0 < f t θ)
    (hper : ∀ t ∈ Ico 0 t0, Function.Periodic (f t) (2 * π))
    (hf : ContinuousOn (Function.uncurry f) (Ico 0 t0 ×ˢ (univ : Set ℝ)))
    (hf' : ContinuousOn (Function.uncurry f') (Ico 0 t0 ×ˢ (univ : Set ℝ)))
    (hf'' : ContinuousOn (Function.uncurry f'') (Ico 0 t0 ×ˢ (univ : Set ℝ)))
    (hderiv : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f t) (f' t θ) θ)
    (hderiv2 : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f' t) (f'' t θ) θ)
    (hκ : 0 < κ) (hlam : 0 < lam) (hm : 1 ≤ m)
    (hq00 : f'' 0 0 + f 0 0 = 0)
    (hqpos : ∀ θ, Real.cos θ ≠ 1 → 0 < f'' 0 θ + f 0 θ)
    (hrem : ∀ η > 0, ∃ δ ∈ Ioo 0 t0, ∀ t θ : ℝ, 0 ≤ t → t < δ → |θ| < δ →
      |f'' t θ + f t θ - (-κ * t + lam * θ ^ (2 * m))| ≤ η * (t + |θ| ^ (2 * m)))
    (hp : 1 < p) (hb : b ∈ Ioo 1 (bMax m)) (hbal : balance m p b = 0)
    (hfeas : ∀ᶠ t in 𝓝[>] 0,
      sineRepl (f t) (Real.arctan (b * rScale m κ lam t)) ∈ supportClass) :
    Tendsto
      (fun t => sInf ((fun h : ℝ → ℝ => ∫ θ in (-π)..π, |h θ - f t θ| ^ p) '' supportClass)
        / (alpha m κ lam ^ p * sigma m κ lam * modelLoss m p b * t ^ lawExponent m p))
      (𝓝[>] 0) (𝓝 1) ∧
    Tendsto
      (fun t => (∫ θ in (-π)..π,
          |sineRepl (f t) (Real.arctan (b * rScale m κ lam t)) θ - f t θ| ^ p)
        / (alpha m κ lam ^ p * sigma m κ lam * modelLoss m p b * t ^ lawExponent m p))
      (𝓝[>] 0) (𝓝 1) := by
  have hL : ∀ t, 0 < t →
      0 < alpha m κ lam ^ p * sigma m κ lam * modelLoss m p b * t ^ lawExponent m p :=
    fun t ht => law_pos hm hκ hlam hp hb ht
  have hbounds : ∀ ε, 0 < ε → ε < 1 → ∀ᶠ t in 𝓝[>] 0,
      sineRepl (f t) (Real.arctan (b * rScale m κ lam t)) ∈ supportClass ∧
      (∀ h ∈ supportClass,
        (1 - ε) * (alpha m κ lam ^ p * sigma m κ lam * modelLoss m p b * t ^ lawExponent m p)
          ≤ ∫ θ in (-π)..π, |h θ - f t θ| ^ p) ∧
      (1 - ε) * (alpha m κ lam ^ p * sigma m κ lam * modelLoss m p b * t ^ lawExponent m p)
        ≤ sInf ((fun h : ℝ → ℝ => ∫ θ in (-π)..π, |h θ - f t θ| ^ p) '' supportClass) ∧
      ∫ θ in (-π)..π, |sineRepl (f t) (Real.arctan (b * rScale m κ lam t)) θ - f t θ| ^ p
        ≤ (1 + ε)
          * (alpha m κ lam ^ p * sigma m κ lam * modelLoss m p b * t ^ lawExponent m p) := by
    intro ε hε hε1
    obtain ⟨hl1, hl2⟩ := theorem2_lower ht0 hpos hper hf hf' hf'' hderiv hderiv2 hκ hlam hm hq00
      hqpos hrem hp hb hbal hε hε1
    filter_upwards [hfeas, hl1, hl2,
      theorem2_upper_replacement hderiv hderiv2 hκ hlam hm hrem hp hb hε] with t h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  constructor
  · apply tendsto_ratio_of_eventually hL
    intro ε hε hε1
    filter_upwards [hbounds ε hε hε1] with t ht
    obtain ⟨h1, -, h3, h4⟩ := ht
    refine ⟨h3, le_trans ?_ h4⟩
    exact csInf_le (angLoss_bddBelow p (f t)) ⟨_, h1, rfl⟩
  · apply tendsto_ratio_of_eventually hL
    intro ε hε hε1
    filter_upwards [hbounds ε hε hε1] with t ht
    obtain ⟨h1, h2, -, h4⟩ := ht
    exact ⟨h2 _ h1, h4⟩

end

end PredictConvexFitLoss

#print axioms PredictConvexFitLoss.theorem2_lower
#print axioms PredictConvexFitLoss.theorem2_upper_replacement
#print axioms PredictConvexFitLoss.theorem2_of_feasible
