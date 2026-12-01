/-
Remark after Theorem 2: finitely many separated angular contacts.

For contacts at angles `c j` with orders `2 m_j` and data `κ_j`, `λ_j`, the single-contact
construction and lower bound are applied in disjoint neighbourhoods, and the contributions add:
`E_p(t) = Σ_j C_j t^{ν_j} + o(Σ_j t^{ν_j})`, `C_j = α_j^p σ_j E_{m_j,p}`,
`ν_j = p + (2p+1)/(2 m_j)`.

Contents:
* `multi_lower`    : lower bound for every `h ∈ H` (sum of the window lower bounds);
* `multi_upper`    : loss of the simultaneous sine replacement `multiRepl`;
* `multi_feasible` : `multiRepl (f t) c β_t ∈ H` for small `t`, given the membership criterion
                     `hmem` for sine replacements on disjoint arcs;
* `theorem2_multi_of_mem` : the law, in the paper's form and as a ratio.
-/
import PredictConvexFitLoss.Theorem2
import PredictConvexFitLoss.MultiPatch

open MeasureTheory Set Filter Topology
open scoped Real

namespace PredictConvexFitLoss

noncomputable section

/-! ## Rotations of the circle -/

/-- The class `H` is invariant under rotations: `θ ↦ h (θ + c)` is the support function of the
rotated set. -/
lemma supportClass_rotate {h : ℝ → ℝ} (hh : h ∈ supportClass) (c : ℝ) :
    (fun θ => h (θ + c)) ∈ supportClass := by
  obtain ⟨Z, hZ, hZc, h0, rfl⟩ := hh
  set L : ℝ × ℝ → ℝ × ℝ := fun z =>
    (z.1 * Real.cos c + z.2 * Real.sin c, -z.1 * Real.sin c + z.2 * Real.cos c) with hL
  have hLlin : IsLinearMap ℝ L := by
    refine ⟨fun x y => ?_, fun a x => ?_⟩
    · simp only [hL, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.mk.injEq]
      constructor <;> ring
    · simp only [hL, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
      constructor <;> ring
  have hLc : Continuous L := by
    simp only [hL]
    fun_prop
  refine ⟨L '' Z, hZ.image hLc, hZc.is_linear_image hLlin, ⟨_, h0, by simp [hL]⟩, ?_⟩
  funext θ
  simp only [supportFn, image_image]
  congr 1
  apply image_congr
  intro z _
  simp only [hL, Real.cos_add, Real.sin_add]
  ring

lemma rot_hasDerivAt {g g' : ℝ → ℝ} (h : ∀ θ, HasDerivAt g (g' θ) θ) (c θ : ℝ) :
    HasDerivAt (fun φ => g (φ + c)) (g' (θ + c)) θ := by
  have := (h (θ + c)).comp θ ((hasDerivAt_id θ).add_const c)
  simpa using this

/-- The contact expansion (4) at the angle `c`, read for the rotated family `θ ↦ f_t(θ + c)`. -/
lemma rot_hrem {f f'' : ℝ → ℝ → ℝ} {t0 κ lam c : ℝ} {m : ℕ}
    (hrem : ∀ η > 0, ∃ δ ∈ Ioo 0 t0, ∀ t x : ℝ, 0 ≤ t → t < δ → |x| < δ →
      |f'' t (c + x) + f t (c + x) - (-κ * t + lam * x ^ (2 * m))| ≤ η * (t + |x| ^ (2 * m))) :
    ∀ η > 0, ∃ δ ∈ Ioo 0 t0, ∀ t θ : ℝ, 0 ≤ t → t < δ → |θ| < δ →
      |(fun t θ => f'' t (θ + c)) t θ + (fun t θ => f t (θ + c)) t θ
        - (-κ * t + lam * θ ^ (2 * m))| ≤ η * (t + |θ| ^ (2 * m)) := by
  intro η hη
  obtain ⟨δ, hδ, h⟩ := hrem η hη
  refine ⟨δ, hδ, fun t x h1 h2 h3 => ?_⟩
  have := h t x h1 h2 h3
  rw [add_comm c x] at this
  exact this

/-! ## Separation of the contacts -/

/-- Finitely many contact angles in one period are uniformly separated on the circle. -/
lemma exists_arc_sep {n : ℕ} {c : Fin n → ℝ} (hc : StrictMono c) (hspan : ∀ i j, c j < c i + 2 * π) :
    ∃ s > 0, (∀ i j, i < j → c i + s < c j) ∧ ∀ i j, c j + s < c i + 2 * π := by
  have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i j, i < j → c i + s < c j := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i < j
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (hc hij))] with s hs _
      linarith [hs.2]
    · exact Eventually.of_forall fun s h => absurd h hij
  have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i j, c j + s < c i + 2 * π := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (hspan i j))] with s hs
    linarith [hs.2]
  obtain ⟨s, ⟨hs1, hs2⟩, hs0⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  exact ⟨s, hs0, hs1, hs2⟩

/-- Integrals of a nonnegative function over disjoint arcs inside one period add up to at most
the integral over the period. -/
lemma sum_arcs_le {n : ℕ} {c : Fin n → ℝ} {ρ a : ℝ} (hρ : 0 ≤ ρ)
    (hdis : ∀ i j, i < j → c i + ρ < c j - ρ)
    (hin : ∀ j, a ≤ c j - ρ ∧ c j + ρ ≤ a + 2 * π)
    {F : ℝ → ℝ} (hF : Continuous F) (hF0 : ∀ x, 0 ≤ F x) :
    ∑ j, ∫ θ in (c j - ρ)..(c j + ρ), F θ ≤ ∫ θ in a..(a + 2 * π), F θ := by
  have h1 : ∀ j, ∫ θ in (c j - ρ)..(c j + ρ), F θ = ∫ θ in Ioc (c j - ρ) (c j + ρ), F θ :=
    fun j => intervalIntegral.integral_of_le (by linarith)
  simp only [h1]
  have hint : ∀ u v : ℝ, IntegrableOn F (Ioc u v) volume := fun u v =>
    (hF.integrableOn_Icc (a := u) (b := v)).mono_set Ioc_subset_Icc_self
  have hpw : Pairwise (Function.onFun Disjoint fun j => Ioc (c j - ρ) (c j + ρ)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Set.disjoint_left.2 fun x hx hy => by linarith [hx.2, hy.1, hdis i j h]
    · exact Set.disjoint_left.2 fun x hx hy => by linarith [hx.1, hy.2, hdis j i h]
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    ← integral_iUnion_fintype (fun _ => measurableSet_Ioc) hpw (fun j => hint _ _)]
  apply setIntegral_mono_set (hint _ _) (Eventually.of_forall hF0)
  apply HasSubset.Subset.eventuallyLE
  apply iUnion_subset
  intro j
  exact Ioc_subset_Ioc (hin j).1 (hin j).2

/-! ## Window form of the single-contact lower bound -/

/-- `angular_lower` with the loss restricted to the window `[-β, β]`, `β = arctan (R r)`. -/
lemma angular_lower_window {m : ℕ} (hm : 1 ≤ m) {p b : ℝ} (hp : 1 < p)
    (hb : b ∈ Ioo 1 (bMax m))
    (hbal : balance m p b = 0) {r d R c0 c1 Δ θ : ℝ} (hr : 0 < r) (hd : 0 < d) (hR : b < R)
    {g : ℝ → ℝ} (hgc : Continuous g)
    (hΔ : ∀ x ∈ Icc (-(R * r)) (R * r), |chart g x - c0 - c1 * x - d * psi m (x / r)| ≤ Δ)
    (hθ : 0 < θ) (hθ1 : θ < 1) {h : ℝ → ℝ} (hh : h ∈ supportClass) :
    r * d ^ p * modelLoss m p b
      ≤ (1 - θ) ^ (1 - p)
          * ((1 + (R * r) ^ 2) ^ ((p + 2) / 2)
            * ∫ φ in (-Real.arctan (R * r))..(Real.arctan (R * r)), |h φ - g φ| ^ p)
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
  have huc : Continuous fun φ => h φ - g φ := hhc.sub hgc
  have hcv := angular_change_of_variables huc (by linarith : 0 < p) hβ0 hβ1
  rw [htan] at hcv
  simp only [chart_sub] at hcv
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
  rw [← hcv] at hw
  have h6 := mul_le_mul_of_nonneg_left hw hA
  linarith

set_option maxHeartbeats 1600000 in
/-- `lower_eps` with the loss restricted to the window `[-β_t, β_t]`, `β_t = arctan ((b+1) r_t)`,
whose half-width is at most a prescribed `ρ0` for small `t`. -/
lemma lower_eps_window {f f' f'' : ℝ → ℝ → ℝ} {t0 κ lam p b : ℝ} {m : ℕ}
    (hderiv : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f t) (f' t θ) θ)
    (hderiv2 : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f' t) (f'' t θ) θ)
    (hκ : 0 < κ) (hlam : 0 < lam) (hm : 1 ≤ m)
    (hrem : ∀ η > 0, ∃ δ ∈ Ioo 0 t0, ∀ t θ : ℝ, 0 ≤ t → t < δ → |θ| < δ →
      |f'' t θ + f t θ - (-κ * t + lam * θ ^ (2 * m))| ≤ η * (t + |θ| ^ (2 * m)))
    (hp : 1 < p) (hb : b ∈ Ioo 1 (bMax m)) (hbal : balance m p b = 0)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {ρ0 : ℝ} (hρ0 : 0 < ρ0) :
    ∃ t1 > 0, ∀ t, 0 < t → t < t1 →
      t < t0 ∧ 0 < Real.arctan ((b + 1) * rScale m κ lam t) ∧
      Real.arctan ((b + 1) * rScale m κ lam t) ≤ ρ0 ∧
      ∀ h ∈ supportClass,
        (1 - ε) * (rScale m κ lam t * dScale m κ lam t ^ p * modelLoss m p b)
          ≤ ∫ θ in (-Real.arctan ((b + 1) * rScale m κ lam t))..
              (Real.arctan ((b + 1) * rScale m κ lam t)), |h θ - f t θ| ^ p := by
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
  obtain ⟨ρ, hρ0', hρ1, hρW⟩ := exists_small_of_continuousAt hFρ (by simp) hνpos
  have hCpos : 0 < θ ^ (1 - p) := Real.rpow_pos_of_pos hθ0 _
  have hCne : θ ^ (1 - p) ≠ 0 := hCpos.ne'
  set τ : ℝ := ε * modelLoss m p b / (4 * R * θ ^ (1 - p)) with hτ
  have hτpos : 0 < τ := by positivity
  set η : ℝ := τ ^ (1 / p) with hη
  have hηpos : 0 < η := Real.rpow_pos_of_pos hτpos _
  have hηp : η ^ p = τ := by
    rw [hη, ← Real.rpow_mul hτpos.le, one_div, inv_mul_cancel₀ hp0.ne', Real.rpow_one]
  obtain ⟨t1, ht1, hctl⟩ := chart_control hderiv hderiv2 hκ hlam hm hrem hR1
    (lt_min hρ0' hρ0) hηpos
  refine ⟨t1, ht1, fun t ht htt1 => ?_⟩
  obtain ⟨htt0, hXρm, hclose⟩ := hctl t ht htt1
  have hXρ : R * rScale m κ lam t ≤ ρ := hXρm.trans (min_le_left _ _)
  have hXρ0 : R * rScale m κ lam t ≤ ρ0 := hXρm.trans (min_le_right _ _)
  have htmem : t ∈ Ico 0 t0 := ⟨ht.le, htt0⟩
  have S := scales_of_pos hm hκ hlam ht
  set r := rScale m κ lam t with hrdef
  set d := dScale m κ lam t with hddef
  have hr := S.hr
  have hd := S.hd
  have hXpos : 0 < R * r := by positivity
  have hβpos : 0 < Real.arctan (R * r) := Real.arctan_pos.mpr hXpos
  refine ⟨htt0, hβpos, (arctan_le_self_of_nonneg hXpos.le).trans hXρ0, fun h hh => ?_⟩
  have hgc : Continuous (f t) :=
    continuous_iff_continuousAt.mpr fun θ => (hderiv t htmem θ).continuousAt
  have hlow := angular_lower_window hm hp hb hbal hr hd (by linarith : b < R) hgc hclose hθ0 hθ1
    hh
  have hL0 : 0 ≤ ∫ θ in (-Real.arctan (R * r))..(Real.arctan (R * r)), |h θ - f t θ| ^ p :=
    intervalIntegral.integral_nonneg (by linarith)
      (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
  set L : ℝ := ∫ θ in (-Real.arctan (R * r))..(Real.arctan (R * r)), |h θ - f t θ| ^ p with hL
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

/-! ## Lower bound: the contributions of the contacts add -/

/-- Lower bound at one contact at the angle `c`, with the loss taken over the arc
`[c - ρ, c + ρ]` only. -/
lemma contact_lower {f f' f'' : ℝ → ℝ → ℝ} {t0 κ lam p b c : ℝ} {m : ℕ}
    (hderiv : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f t) (f' t θ) θ)
    (hderiv2 : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f' t) (f'' t θ) θ)
    (hκ : 0 < κ) (hlam : 0 < lam) (hm : 1 ≤ m)
    (hrem : ∀ η > 0, ∃ δ ∈ Ioo 0 t0, ∀ t x : ℝ, 0 ≤ t → t < δ → |x| < δ →
      |f'' t (c + x) + f t (c + x) - (-κ * t + lam * x ^ (2 * m))| ≤ η * (t + |x| ^ (2 * m)))
    (hp : 1 < p) (hb : b ∈ Ioo 1 (bMax m)) (hbal : balance m p b = 0)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ t in 𝓝[>] 0, t < t0 ∧ ∀ h ∈ supportClass,
      (1 - ε) * (alpha m κ lam ^ p * sigma m κ lam * modelLoss m p b * t ^ lawExponent m p)
        ≤ ∫ θ in (c - ρ)..(c + ρ), |h θ - f t θ| ^ p := by
  obtain ⟨t1, ht1, hlow⟩ := lower_eps_window (f := fun t θ => f t (θ + c))
    (f' := fun t θ => f' t (θ + c)) (f'' := fun t θ => f'' t (θ + c))
    (fun t ht θ => rot_hasDerivAt (hderiv t ht) c θ)
    (fun t ht θ => rot_hasDerivAt (hderiv2 t ht) c θ) hκ hlam hm (rot_hrem hrem) hp hb hbal
    hε hε1 hρ
  filter_upwards [Ioo_mem_nhdsGT ht1] with t ht
  obtain ⟨htt0, hβ0, hβρ, hl⟩ := hlow t ht.1 ht.2
  refine ⟨htt0, fun h hh => ?_⟩
  have h1 := hl _ (supportClass_rotate hh c)
  rw [scale_eq_law_p hm hκ hlam p b ht.1] at h1
  set β := Real.arctan ((b + 1) * rScale m κ lam t) with hβ
  have hgc : Continuous (f t) :=
    continuous_iff_continuousAt.mpr fun θ => (hderiv t ⟨ht.1.le, htt0⟩ θ).continuousAt
  have hFc : Continuous fun θ => |h θ - f t θ| ^ p :=
    (Real.continuous_rpow_const (by linarith)).comp ((supportClass_continuous hh).sub hgc).abs
  have h2 : ∫ θ in (-β)..β, |h (θ + c) - f t (θ + c)| ^ p
      = ∫ θ in (-β + c)..(β + c), |h θ - f t θ| ^ p :=
    intervalIntegral.integral_comp_add_right (fun θ => |h θ - f t θ| ^ p) c
  have h3 : ∫ θ in (-β + c)..(β + c), |h θ - f t θ| ^ p
      ≤ ∫ θ in (c - ρ)..(c + ρ), |h θ - f t θ| ^ p :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _)
      (hFc.intervalIntegrable _ _)
  exact (h1.trans_eq h2).trans h3

/-- **Lower bound for several contacts.** For every `ε ∈ (0,1)` and all sufficiently small
`t > 0`, every `h ∈ H` has loss at least `(1-ε) Σ_j C_j t^{ν_j}`: the single-contact lower
bounds hold on disjoint arcs around the contacts. -/
theorem multi_lower {n : ℕ} {c : Fin n → ℝ} {m : Fin n → ℕ} {κ lam b : Fin n → ℝ}
    {f f' f'' : ℝ → ℝ → ℝ} {t0 p : ℝ}
    (hn : 0 < n) (hc : StrictMono c) (hspan : ∀ i j, c j < c i + 2 * π)
    (hper : ∀ t ∈ Ico 0 t0, Function.Periodic (f t) (2 * π))
    (hderiv : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f t) (f' t θ) θ)
    (hderiv2 : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f' t) (f'' t θ) θ)
    (hκ : ∀ j, 0 < κ j) (hlam : ∀ j, 0 < lam j) (hm : ∀ j, 1 ≤ m j)
    (hrem : ∀ j, ∀ η > 0, ∃ δ ∈ Ioo 0 t0, ∀ t x : ℝ, 0 ≤ t → t < δ → |x| < δ →
      |f'' t (c j + x) + f t (c j + x) - (-(κ j) * t + lam j * x ^ (2 * m j))|
        ≤ η * (t + |x| ^ (2 * m j)))
    (hp : 1 < p) (hb : ∀ j, b j ∈ Ioo 1 (bMax (m j))) (hbal : ∀ j, balance (m j) p (b j) = 0)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ t in 𝓝[>] 0, ∀ h ∈ supportClass,
      (1 - ε) * ∑ j, alpha (m j) (κ j) (lam j) ^ p * sigma (m j) (κ j) (lam j)
          * modelLoss (m j) p (b j) * t ^ lawExponent (m j) p
        ≤ ∫ θ in (-π)..π, |h θ - f t θ| ^ p := by
  obtain ⟨s, hs0, hs1, hs2⟩ := exists_arc_sep hc hspan
  have hev : ∀ᶠ t in 𝓝[>] 0, ∀ j, t < t0 ∧ ∀ h ∈ supportClass,
      (1 - ε) * (alpha (m j) (κ j) (lam j) ^ p * sigma (m j) (κ j) (lam j)
          * modelLoss (m j) p (b j) * t ^ lawExponent (m j) p)
        ≤ ∫ θ in (c j - s / 4)..(c j + s / 4), |h θ - f t θ| ^ p :=
    eventually_all.2 fun j => contact_lower hderiv hderiv2 (hκ j) (hlam j) (hm j) (hrem j) hp
      (hb j) (hbal j) hε hε1 (by positivity : 0 < s / 4)
  filter_upwards [hev, self_mem_nhdsWithin] with t ht ht0 h hh
  have htt0 : t < t0 := (ht ⟨0, hn⟩).1
  have htmem : t ∈ Ico 0 t0 := ⟨(mem_Ioi.1 ht0).le, htt0⟩
  have hgc : Continuous (f t) :=
    continuous_iff_continuousAt.mpr fun θ => (hderiv t htmem θ).continuousAt
  set F : ℝ → ℝ := fun θ => |h θ - f t θ| ^ p with hF
  have hFc : Continuous F :=
    (Real.continuous_rpow_const (by linarith)).comp ((supportClass_continuous hh).sub hgc).abs
  have hFper : Function.Periodic F (2 * π) := fun θ => by
    simp only [hF, supportClass_periodic hh θ, hper t htmem θ]
  have hmono : ∀ j, c ⟨0, hn⟩ ≤ c j := fun j =>
    hc.monotone (show (⟨0, hn⟩ : Fin n) ≤ j from Nat.zero_le _)
  rw [Finset.mul_sum]
  calc ∑ j, (1 - ε) * (alpha (m j) (κ j) (lam j) ^ p * sigma (m j) (κ j) (lam j)
          * modelLoss (m j) p (b j) * t ^ lawExponent (m j) p)
      ≤ ∑ j, ∫ θ in (c j - s / 4)..(c j + s / 4), F θ :=
        Finset.sum_le_sum fun j _ => (ht j).2 h hh
    _ ≤ ∫ θ in (c ⟨0, hn⟩ - s / 2)..(c ⟨0, hn⟩ - s / 2 + 2 * π), F θ :=
        sum_arcs_le (by positivity) (fun i j hij => by linarith [hs1 i j hij])
          (fun j => ⟨by linarith [hmono j], by linarith [hs2 ⟨0, hn⟩ j]⟩) hFc
          (fun x => Real.rpow_nonneg (abs_nonneg _) _)
    _ = ∫ θ in (-π)..π, F θ := by
        rw [hFper.intervalIntegral_add_eq _ (-π), show -π + 2 * π = π by ring]

/-! ## Upper bound: the loss of the simultaneous sine replacement -/

/-- Every angle has a representative in `[a, a + 2π)`. -/
lemma exists_int_sub_mem (a x : ℝ) : ∃ k : ℤ, x - k * (2 * π) ∈ Ico a (a + 2 * π) := by
  have hπ := Real.pi_pos
  have h1 : ((⌊(x - a) / (2 * π)⌋ : ℤ) : ℝ) ≤ (x - a) / (2 * π) := Int.floor_le _
  have h2 : (x - a) / (2 * π) < (⌊(x - a) / (2 * π)⌋ : ℤ) + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at h1
  rw [div_lt_iff₀ (by positivity)] at h2
  exact ⟨⌊(x - a) / (2 * π)⌋, by linarith, by linarith⟩

/-- Angles with `cos β ≤ cos x` are within `β` of a multiple of `2π`. -/
lemma exists_int_of_cos_le {β x : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ π)
    (h : Real.cos β ≤ Real.cos x) : ∃ k : ℤ, |x - k * (2 * π)| ≤ β := by
  obtain ⟨k, hk⟩ := exists_int_sub_mem (-π) x
  refine ⟨k, ?_⟩
  rw [← Real.cos_sub_int_mul_two_pi x k] at h
  exact (cos_le_cos_iff_abs_le hβ0 hβ ⟨hk.1, by linarith [hk.2]⟩).mp h

/-- Two separated arcs on the circle have no common point. -/
lemma arcs_disjoint {ci cj βi βj θ : ℝ} (hβi : 0 ≤ βi) (hβi' : βi ≤ π) (hβj : 0 ≤ βj)
    (hβj' : βj ≤ π) (hsep : ci + βi < cj - βj) (hwrap : cj + βj < ci - βi + 2 * π)
    (hi : Real.cos βi ≤ Real.cos (θ - ci)) (hj : Real.cos βj ≤ Real.cos (θ - cj)) : False := by
  have hπ := Real.pi_pos
  obtain ⟨k, hk⟩ := exists_int_of_cos_le hβi hβi' hi
  obtain ⟨l, hl⟩ := exists_int_of_cos_le hβj hβj' hj
  have hk' := abs_le.mp hk
  have hl' := abs_le.mp hl
  have h1 : (0 : ℝ) < ((k - l : ℤ) : ℝ) * (2 * π) := by push_cast; linarith
  have h2 : ((k - l : ℤ) : ℝ) * (2 * π) < 1 * (2 * π) := by push_cast; linarith
  have h3 : (0 : ℝ) < ((k - l : ℤ) : ℝ) := by
    by_contra hneg
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) (by positivity : (0 : ℝ) ≤ 2 * π)
    linarith
  have h4 : ((k - l : ℤ) : ℝ) < 1 := lt_of_mul_lt_mul_right h2 (by positivity)
  have h3' : (0 : ℤ) < k - l := by exact_mod_cast h3
  have h4' : k - l < (1 : ℤ) := by exact_mod_cast h4
  omega

/-- On disjoint arcs, the pointwise loss of the simultaneous replacement is the sum of the
pointwise losses of the single replacements (at most one term is nonzero). -/
lemma multiRepl_sub_rpow {g : ℝ → ℝ} {n : ℕ} {c β : Fin n → ℝ} {p : ℝ} (hp : 0 < p)
    (hβ0 : ∀ j, 0 < β j) (hβ1 : ∀ j, β j < π / 2)
    (hsep : ∀ i j, i < j → c i + β i < c j - β j)
    (hwrap : ∀ i j, c j + β j < c i - β i + 2 * π) (θ : ℝ) :
    |multiRepl g c β θ - g θ| ^ p = ∑ j, |sineReplAt g (c j) (β j) θ - g θ| ^ p := by
  have hπ := Real.pi_pos
  have hD : ∀ j, ¬ Real.cos (β j) ≤ Real.cos (θ - c j) →
      sineReplAt g (c j) (β j) θ - g θ = 0 := by
    intro j h
    simp only [sineReplAt, sineRepl, if_neg h, sub_add_cancel, sub_self]
  have hone : ∀ i j, Real.cos (β i) ≤ Real.cos (θ - c i) →
      Real.cos (β j) ≤ Real.cos (θ - c j) → i = j := by
    intro i j hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact arcs_disjoint (hβ0 i).le (by linarith [hβ1 i]) (hβ0 j).le (by linarith [hβ1 j])
        (hsep i j h) (hwrap i j) hi hj
    · exact arcs_disjoint (hβ0 j).le (by linarith [hβ1 j]) (hβ0 i).le (by linarith [hβ1 i])
        (hsep j i h) (hwrap j i) hj hi
  have e : multiRepl g c β θ - g θ = ∑ j, (sineReplAt g (c j) (β j) θ - g θ) := by
    unfold multiRepl; ring
  rw [e]
  by_cases hex : ∃ i, Real.cos (β i) ≤ Real.cos (θ - c i)
  · obtain ⟨i, hi⟩ := hex
    have hz : ∀ j, j ≠ i → sineReplAt g (c j) (β j) θ - g θ = 0 := fun j hj =>
      hD j fun h => hj (hone j i h hi)
    rw [Finset.sum_eq_single i (fun j _ hj => hz j hj)
        (fun h => absurd (Finset.mem_univ i) h),
      Finset.sum_eq_single i
        (fun j _ hj => by rw [hz j hj, abs_zero, Real.zero_rpow hp.ne'])
        (fun h => absurd (Finset.mem_univ i) h)]
  · have hz : ∀ j, sineReplAt g (c j) (β j) θ - g θ = 0 := fun j =>
      hD j fun h => hex ⟨j, h⟩
    simp [hz, Real.zero_rpow hp.ne']

/-- The pointwise loss of a single replacement is the indicator of the arc times a continuous
function; in particular it is integrable on every interval. -/
lemma sineReplAt_loss_intervalIntegrable {g : ℝ → ℝ} (hg : Continuous g) {p : ℝ} (hp : 0 < p)
    (c β a a' : ℝ) :
    IntervalIntegrable (fun θ => |sineReplAt g c β θ - g θ| ^ p) volume a a' := by
  set S : Set ℝ := {θ | Real.cos β ≤ Real.cos (θ - c)} with hS
  set ψ : ℝ → ℝ := fun θ => |(g (β + c) + g (-β + c)) / (2 * Real.cos β) * Real.cos (θ - c)
      + (g (β + c) - g (-β + c)) / (2 * Real.sin β) * Real.sin (θ - c) - g θ| ^ p with hψ
  have hcc : Continuous fun θ : ℝ => Real.cos (θ - c) :=
    Real.continuous_cos.comp (continuous_id.sub continuous_const)
  have hsc : Continuous fun θ : ℝ => Real.sin (θ - c) :=
    Real.continuous_sin.comp (continuous_id.sub continuous_const)
  have hψc : Continuous ψ :=
    (Real.continuous_rpow_const hp.le).comp
      (((continuous_const.mul hcc).add (continuous_const.mul hsc)).sub hg).abs
  have hSm : MeasurableSet S := (isClosed_le continuous_const hcc).measurableSet
  have e : (fun θ => |sineReplAt g c β θ - g θ| ^ p) = S.indicator ψ := by
    funext θ
    by_cases h : Real.cos β ≤ Real.cos (θ - c)
    · rw [Set.indicator_of_mem (show θ ∈ S from h)]
      simp only [sineReplAt, sineRepl, if_pos h, hψ]
    · rw [Set.indicator_of_notMem (show θ ∉ S from h)]
      simp only [sineReplAt, sineRepl, if_neg h, sub_add_cancel, sub_self, abs_zero,
        Real.zero_rpow hp.ne']
  rw [e]
  have hi : IntervalIntegrable ψ volume a a' := hψc.intervalIntegrable a a'
  exact ⟨hi.1.indicator hSm, hi.2.indicator hSm⟩

/-- The loss of the replacement on the arc centred at `c` is the loss of the replacement, on the
arc centred at `0`, of the rotated function. -/
lemma sineReplAt_loss {g : ℝ → ℝ} (hper : Function.Periodic g (2 * π)) (c β p : ℝ) :
    ∫ θ in (-π)..π, |sineReplAt g c β θ - g θ| ^ p
      = ∫ φ in (-π)..π, |sineRepl (fun φ => g (φ + c)) β φ - g (φ + c)| ^ p := by
  set G : ℝ → ℝ := fun φ => |sineRepl (fun φ => g (φ + c)) β φ - g (φ + c)| ^ p with hG
  have hGper : Function.Periodic G (2 * π) := by
    intro φ
    simp only [hG, sineRepl, Real.cos_add_two_pi, Real.sin_add_two_pi]
    rw [show φ + 2 * π + c = φ + c + 2 * π by ring, hper]
  have e : ∀ θ, |sineReplAt g c β θ - g θ| ^ p = G (θ - c) := by
    intro θ
    simp only [hG, sineReplAt, sub_add_cancel]
  simp only [e]
  rw [intervalIntegral.integral_comp_sub_right G c, show π - c = (-π - c) + 2 * π by ring,
    hGper.intervalIntegral_add_eq (-π - c) (-π), show -π + 2 * π = π by ring]

/-- The half-width `β_t = arctan (b r_t)` of the replaced arc is positive and tends to `0`. -/
lemma beta_small {f f' f'' : ℝ → ℝ → ℝ} {t0 κ lam b c : ℝ} {m : ℕ}
    (hderiv : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f t) (f' t θ) θ)
    (hderiv2 : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f' t) (f'' t θ) θ)
    (hκ : 0 < κ) (hlam : 0 < lam) (hm : 1 ≤ m)
    (hrem : ∀ η > 0, ∃ δ ∈ Ioo 0 t0, ∀ t x : ℝ, 0 ≤ t → t < δ → |x| < δ →
      |f'' t (c + x) + f t (c + x) - (-κ * t + lam * x ^ (2 * m))| ≤ η * (t + |x| ^ (2 * m)))
    (hb1 : 1 < b) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ t in 𝓝[>] 0, t < t0 ∧ 0 < Real.arctan (b * rScale m κ lam t) ∧
      Real.arctan (b * rScale m κ lam t) < π / 2 ∧ Real.arctan (b * rScale m κ lam t) ≤ ρ := by
  obtain ⟨t1, ht1, hctl⟩ := chart_control (f := fun t θ => f t (θ + c))
    (f' := fun t θ => f' t (θ + c)) (f'' := fun t θ => f'' t (θ + c))
    (fun t ht θ => rot_hasDerivAt (hderiv t ht) c θ)
    (fun t ht θ => rot_hasDerivAt (hderiv2 t ht) c θ) hκ hlam hm (rot_hrem hrem) hb1.le hρ
    one_pos
  filter_upwards [Ioo_mem_nhdsGT ht1] with t ht
  obtain ⟨htt0, hXρ, -⟩ := hctl t ht.1 ht.2
  have hr := (scales_of_pos hm hκ hlam ht.1).hr
  have hX : 0 < b * rScale m κ lam t := mul_pos (by linarith) hr
  exact ⟨htt0, Real.arctan_pos.mpr hX, Real.arctan_lt_pi_div_two _,
    (arctan_le_self_of_nonneg hX.le).trans hXρ⟩

/-- Upper bound for the loss of the sine replacement at one contact at the angle `c`. -/
lemma contact_upper {f f' f'' : ℝ → ℝ → ℝ} {t0 κ lam p b c : ℝ} {m : ℕ}
    (hper : ∀ t ∈ Ico 0 t0, Function.Periodic (f t) (2 * π))
    (hderiv : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f t) (f' t θ) θ)
    (hderiv2 : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f' t) (f'' t θ) θ)
    (hκ : 0 < κ) (hlam : 0 < lam) (hm : 1 ≤ m)
    (hrem : ∀ η > 0, ∃ δ ∈ Ioo 0 t0, ∀ t x : ℝ, 0 ≤ t → t < δ → |x| < δ →
      |f'' t (c + x) + f t (c + x) - (-κ * t + lam * x ^ (2 * m))| ≤ η * (t + |x| ^ (2 * m)))
    (hp : 1 < p) (hb : b ∈ Ioo 1 (bMax m)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] 0,
      ∫ θ in (-π)..π, |sineReplAt (f t) c (Real.arctan (b * rScale m κ lam t)) θ - f t θ| ^ p
        ≤ (1 + ε)
          * (alpha m κ lam ^ p * sigma m κ lam * modelLoss m p b * t ^ lawExponent m p) := by
  obtain ⟨t1, ht1, hup⟩ := upper_eps (f := fun t θ => f t (θ + c))
    (f' := fun t θ => f' t (θ + c)) (f'' := fun t θ => f'' t (θ + c))
    (fun t ht θ => rot_hasDerivAt (hderiv t ht) c θ)
    (fun t ht θ => rot_hasDerivAt (hderiv2 t ht) c θ) hκ hlam hm (rot_hrem hrem) hp hb hε
  filter_upwards [Ioo_mem_nhdsGT ht1,
    beta_small hderiv hderiv2 hκ hlam hm hrem hb.1 one_pos] with t ht hβ
  have h1 := hup t ht.1 ht.2
  rw [scale_eq_law_p hm hκ hlam p b ht.1] at h1
  rw [sineReplAt_loss (hper t ⟨ht.1.le, hβ.1⟩)]
  exact h1

/-- **Upper bound for several contacts.** For every `ε > 0` and all sufficiently small `t > 0`,
the simultaneous sine replacement on the arcs of half-widths `β_{t,j} = arctan (b_j r_{t,j})`
has loss at most `(1+ε) Σ_j C_j t^{ν_j}`. -/
theorem multi_upper {n : ℕ} {c : Fin n → ℝ} {m : Fin n → ℕ} {κ lam b : Fin n → ℝ}
    {f f' f'' : ℝ → ℝ → ℝ} {t0 p : ℝ}
    (hc : StrictMono c) (hspan : ∀ i j, c j < c i + 2 * π)
    (hper : ∀ t ∈ Ico 0 t0, Function.Periodic (f t) (2 * π))
    (hderiv : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f t) (f' t θ) θ)
    (hderiv2 : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f' t) (f'' t θ) θ)
    (hκ : ∀ j, 0 < κ j) (hlam : ∀ j, 0 < lam j) (hm : ∀ j, 1 ≤ m j)
    (hrem : ∀ j, ∀ η > 0, ∃ δ ∈ Ioo 0 t0, ∀ t x : ℝ, 0 ≤ t → t < δ → |x| < δ →
      |f'' t (c j + x) + f t (c j + x) - (-(κ j) * t + lam j * x ^ (2 * m j))|
        ≤ η * (t + |x| ^ (2 * m j)))
    (hp : 1 < p) (hb : ∀ j, b j ∈ Ioo 1 (bMax (m j)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] 0,
      ∫ θ in (-π)..π, |multiRepl (f t) c
          (fun j => Real.arctan (b j * rScale (m j) (κ j) (lam j) t)) θ - f t θ| ^ p
        ≤ (1 + ε) * ∑ j, alpha (m j) (κ j) (lam j) ^ p * sigma (m j) (κ j) (lam j)
          * modelLoss (m j) p (b j) * t ^ lawExponent (m j) p := by
  have hp0 : 0 < p := by linarith
  obtain ⟨s, hs0, hs1, hs2⟩ := exists_arc_sep hc hspan
  have hev1 : ∀ᶠ t in 𝓝[>] 0, ∀ j, t < t0 ∧
      0 < Real.arctan (b j * rScale (m j) (κ j) (lam j) t) ∧
      Real.arctan (b j * rScale (m j) (κ j) (lam j) t) < π / 2 ∧
      Real.arctan (b j * rScale (m j) (κ j) (lam j) t) ≤ s / 3 :=
    eventually_all.2 fun j => beta_small hderiv hderiv2 (hκ j) (hlam j) (hm j) (hrem j) (hb j).1
      (by positivity : 0 < s / 3)
  have hev2 : ∀ᶠ t in 𝓝[>] 0, ∀ j,
      ∫ θ in (-π)..π, |sineReplAt (f t) (c j)
          (Real.arctan (b j * rScale (m j) (κ j) (lam j) t)) θ - f t θ| ^ p
        ≤ (1 + ε) * (alpha (m j) (κ j) (lam j) ^ p * sigma (m j) (κ j) (lam j)
          * modelLoss (m j) p (b j) * t ^ lawExponent (m j) p) :=
    eventually_all.2 fun j => contact_upper hper hderiv hderiv2 (hκ j) (hlam j) (hm j) (hrem j)
      hp (hb j) hε
  filter_upwards [hev1, hev2, self_mem_nhdsWithin] with t h1 h2 ht0
  have e1 : ∫ θ in (-π)..π, |multiRepl (f t) c
        (fun j => Real.arctan (b j * rScale (m j) (κ j) (lam j) t)) θ - f t θ| ^ p
      = ∫ θ in (-π)..π, ∑ j, |sineReplAt (f t) (c j)
          (Real.arctan (b j * rScale (m j) (κ j) (lam j) t)) θ - f t θ| ^ p :=
    intervalIntegral.integral_congr fun θ _ =>
      multiRepl_sub_rpow (β := fun j => Real.arctan (b j * rScale (m j) (κ j) (lam j) t)) hp0
        (fun j => (h1 j).2.1) (fun j => (h1 j).2.2.1)
        (fun i j hij => by linarith [(h1 i).2.2.2, (h1 j).2.2.2, hs1 i j hij])
        (fun i j => by linarith [(h1 i).2.2.2, (h1 j).2.2.2, hs2 i j]) θ
  rw [e1, intervalIntegral.integral_finsetSum, Finset.mul_sum]
  · exact Finset.sum_le_sum fun j _ => h2 j
  · intro j _
    have hgc : Continuous (f t) := continuous_iff_continuousAt.mpr fun θ =>
      (hderiv t ⟨(mem_Ioi.1 ht0).le, (h1 j).1⟩ θ).continuousAt
    exact sineReplAt_loss_intervalIntegrable hgc hp0 _ _ _ _

/-! ## Feasibility of the simultaneous replacement -/

/-- If `q` is jointly continuous on `[0, t0) × ℝ` and `q 0 > 0` on a compact set `S`, then
`q t > 0` on `S` for all sufficiently small `t ≥ 0`. -/
lemma compact_far_pos {q : ℝ → ℝ → ℝ} {t0 : ℝ} (ht0 : 0 < t0)
    (hq : ContinuousOn (Function.uncurry q) (Ico 0 t0 ×ˢ (univ : Set ℝ)))
    {S : Set ℝ} (hScomp : IsCompact S) (hqpos : ∀ θ ∈ S, 0 < q 0 θ) :
    ∃ t2 > 0, ∀ t, 0 ≤ t → t < t2 → ∀ θ ∈ S, 0 < q t θ := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun t _ _ θ hθ => ((Set.mem_empty_iff_false θ).mp hθ).elim⟩
  have hq0c : ContinuousOn (fun θ => q 0 θ) S := by
    have h1 : ContinuousOn (fun θ : ℝ => ((0 : ℝ), θ)) S :=
      (continuous_const.prodMk continuous_id).continuousOn
    exact hq.comp h1 (fun θ _ => ⟨⟨le_rfl, ht0⟩, mem_univ _⟩)
  obtain ⟨θ0, hθ0, hmin⟩ := hScomp.exists_isMinOn hne hq0c
  set μ := q 0 θ0 with hμ
  have hμpos : 0 < μ := hqpos θ0 hθ0
  have hKsub : Icc (0 : ℝ) (t0 / 2) ×ˢ S ⊆ Ico 0 t0 ×ˢ (univ : Set ℝ) :=
    prod_mono (fun t ht => ⟨ht.1, by linarith [ht.2]⟩) (subset_univ _)
  have huc := (isCompact_Icc.prod hScomp).uniformContinuousOn_of_continuous (hq.mono hKsub)
  obtain ⟨δ', hδ', hδ'q⟩ := Metric.uniformContinuousOn_iff.mp huc μ hμpos
  refine ⟨min δ' (t0 / 2), lt_min hδ' (by linarith), fun t ht0' ht θ hθ => ?_⟩
  have htδ : t < δ' := lt_of_lt_of_le ht (min_le_left _ _)
  have htt : t ≤ t0 / 2 := (lt_of_lt_of_le ht (min_le_right _ _)).le
  have h1 : ((t, θ) : ℝ × ℝ) ∈ Icc (0 : ℝ) (t0 / 2) ×ˢ S := ⟨⟨ht0', htt⟩, hθ⟩
  have h2 : (((0 : ℝ), θ) : ℝ × ℝ) ∈ Icc (0 : ℝ) (t0 / 2) ×ˢ S := ⟨⟨le_rfl, by linarith⟩, hθ⟩
  have hdist : dist ((t, θ) : ℝ × ℝ) ((0 : ℝ), θ) < δ' := by
    rw [Prod.dist_eq]
    simp only [dist_self, Real.dist_eq, sub_zero]
    rw [abs_of_nonneg ht0']
    exact max_lt htδ hδ'
  have h3 := hδ'q _ h1 _ h2 hdist
  rw [Real.dist_eq] at h3
  have h4 : μ ≤ q 0 θ := hmin hθ
  have h5 := (abs_lt.mp h3).1
  simp only [Function.uncurry] at h5
  linarith

lemma rot_continuousOn {F : ℝ → ℝ → ℝ} {t0 : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Ico 0 t0 ×ˢ (univ : Set ℝ))) (c : ℝ) :
    ContinuousOn (Function.uncurry fun t θ => F t (θ + c)) (Ico 0 t0 ×ˢ (univ : Set ℝ)) := by
  have h1 : Continuous fun q : ℝ × ℝ => (q.1, q.2 + c) := by fun_prop
  exact hF.comp h1.continuousOn (fun q hq => ⟨hq.1, mem_univ _⟩)

set_option maxHeartbeats 1600000 in
/-- Local feasibility data at a contact at the angle `0`, using only the positivity of `q_0` near
the contact: for small `t > 0`, with `β = arctan (b r_t)`, the two derivative-jump inequalities
of the sine replacement hold at `± β`, and `q_t ≥ 0` for `β ≤ |y| ≤ arctan ρ0`. -/
lemma local_feasible {f f' f'' : ℝ → ℝ → ℝ} {t0 κ lam b ρ0 : ℝ} {m : ℕ}
    (ht0 : 0 < t0)
    (hf : ContinuousOn (Function.uncurry f) (Ico 0 t0 ×ˢ (univ : Set ℝ)))
    (hf' : ContinuousOn (Function.uncurry f') (Ico 0 t0 ×ˢ (univ : Set ℝ)))
    (hf'' : ContinuousOn (Function.uncurry f'') (Ico 0 t0 ×ˢ (univ : Set ℝ)))
    (hderiv : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f t) (f' t θ) θ)
    (hderiv2 : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f' t) (f'' t θ) θ)
    (hκ : 0 < κ) (hlam : 0 < lam) (hm : 1 ≤ m) (hρ0 : 0 < ρ0)
    (hloc : ∀ x, x ≠ 0 → |x| ≤ ρ0 → 0 < f'' 0 x + f 0 x)
    (hrem : ∀ η > 0, ∃ δ ∈ Ioo 0 t0, ∀ t θ : ℝ, 0 ≤ t → t < δ → |θ| < δ →
      |f'' t θ + f t θ - (-κ * t + lam * θ ^ (2 * m))| ≤ η * (t + |θ| ^ (2 * m)))
    (hb1 : 1 < b) :
    ∃ t1 > 0, ∀ t, 0 < t → t < t1 →
      t < t0 ∧ Real.arctan (b * rScale m κ lam t) ≤ ρ0 ∧
      (-((f t (Real.arctan (b * rScale m κ lam t)) + f t (-Real.arctan (b * rScale m κ lam t)))
            / (2 * Real.cos (Real.arctan (b * rScale m κ lam t))))
          * Real.sin (Real.arctan (b * rScale m κ lam t))
        + (f t (Real.arctan (b * rScale m κ lam t)) - f t (-Real.arctan (b * rScale m κ lam t)))
            / (2 * Real.sin (Real.arctan (b * rScale m κ lam t)))
          * Real.cos (Real.arctan (b * rScale m κ lam t))
        ≤ f' t (Real.arctan (b * rScale m κ lam t))) ∧
      (f' t (-Real.arctan (b * rScale m κ lam t))
        ≤ (f t (Real.arctan (b * rScale m κ lam t)) + f t (-Real.arctan (b * rScale m κ lam t)))
            / (2 * Real.cos (Real.arctan (b * rScale m κ lam t)))
          * Real.sin (Real.arctan (b * rScale m κ lam t))
        + (f t (Real.arctan (b * rScale m κ lam t)) - f t (-Real.arctan (b * rScale m κ lam t)))
            / (2 * Real.sin (Real.arctan (b * rScale m κ lam t)))
          * Real.cos (Real.arctan (b * rScale m κ lam t))) ∧
      ∀ y, Real.arctan (b * rScale m κ lam t) ≤ |y| → |y| ≤ Real.arctan ρ0 →
        0 ≤ f'' t y + f t y := by
  -- `q_0 = 0` at the contact, from the expansion (4)
  have hq00 : f'' 0 0 + f 0 0 = 0 := by
    obtain ⟨δ, hδ, h⟩ := hrem 1 one_pos
    have h1 := h 0 0 le_rfl hδ.1 (by rw [abs_zero]; exact hδ.1)
    have hz : (0 : ℝ) ^ (2 * m) = 0 := zero_pow (by omega)
    simp only [abs_zero, hz, mul_zero, add_zero, sub_zero] at h1
    exact abs_nonpos_iff.mp h1
  -- the chart family satisfies the hypotheses of Theorem 1 on `[-ρ0, ρ0]`
  have H : ContactHyp (fun t => chart (f t)) (chartD f f') (chartQ f f'') (-ρ0) ρ0 t0 κ lam m := by
    have hsq : ContinuousOn (fun q : ℝ × ℝ => Real.sqrt (1 + q.2 ^ 2))
        (Ico 0 t0 ×ˢ Icc (-ρ0) ρ0) :=
      (Real.continuous_sqrt.comp
        (by fun_prop : Continuous fun q : ℝ × ℝ => 1 + q.2 ^ 2)).continuousOn
    have hsq0 : ∀ q : ℝ × ℝ, Real.sqrt (1 + q.2 ^ 2) ≠ 0 := fun q =>
      (sqrt_one_add_sq_pos q.2).ne'
    have hF := comp_arctan_continuousOn hf (Icc (-ρ0) ρ0)
    have hF' := comp_arctan_continuousOn hf' (Icc (-ρ0) ρ0)
    have hF'' := comp_arctan_continuousOn hf'' (Icc (-ρ0) ρ0)
    refine ⟨by linarith, hρ0, ht0, hκ, hlam, hm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ContinuousOn.congr (hsq.mul hF) (fun q _ => rfl)
    · have h2 : ContinuousOn (fun q : ℝ × ℝ => q.2 * f q.1 (Real.arctan q.2)
          + f' q.1 (Real.arctan q.2)) (Ico 0 t0 ×ˢ Icc (-ρ0) ρ0) :=
        (continuous_snd.continuousOn.mul hF).add hF'
      exact ContinuousOn.congr (h2.div hsq (fun q _ => hsq0 q)) (fun q _ => rfl)
    · have h3 : Continuous fun q : ℝ × ℝ => (1 + q.2 ^ 2) ^ (3 / 2 : ℝ) :=
        Continuous.rpow_const (by fun_prop) (fun q => Or.inl (by positivity))
      exact ContinuousOn.congr ((hF''.add hF).div h3.continuousOn
        (fun q _ => (Real.rpow_pos_of_pos (by positivity) _).ne')) (fun q _ => rfl)
    · exact fun t ht x _ => (hasDerivAt_chart_family hderiv t ht x).hasDerivWithinAt
    · exact fun t ht x _ => (hasDerivAt_chartD hderiv hderiv2 t ht x).hasDerivWithinAt
    · simp [chartQ, hq00]
    · intro x hx hx0
      have h1 : Real.arctan x ≠ 0 := fun h => hx0 (Real.arctan_eq_zero_iff.mp h)
      have h2 : |Real.arctan x| ≤ ρ0 := (abs_arctan_le x).trans (abs_le.mpr hx)
      exact div_pos (hloc _ h1 h2) (Real.rpow_pos_of_pos (by positivity) _)
    · intro η hη
      obtain ⟨δ, hδ, h⟩ := chart_remainder hκ hlam hrem η hη
      exact ⟨δ, hδ, fun t x ht htδ hx _ => h t x ht htδ hx⟩
  have hb2m : (1 : ℝ) < b ^ (2 * m) := one_lt_pow₀ hb1 (by omega)
  set η : ℝ := ((m : ℝ) + 1) * b * (b ^ (2 * m) - 1) with hηdef
  have hηpos : 0 < η := by
    have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < b := by linarith
    have h3 : (0 : ℝ) < b ^ (2 * m) - 1 := by linarith
    positivity
  obtain ⟨t1, ht1, hc⟩ := control_gen H hb1 le_rfl hηpos
  refine ⟨t1, ht1, fun t ht htt1 => ?_⟩
  obtain ⟨htt0, hXI, hclose, hQpos⟩ := hc t ht htt1
  have htmem : t ∈ Ico 0 t0 := ⟨ht.le, htt0⟩
  have S := scales_of_pos hm hκ hlam ht
  set r := rScale m κ lam t with hrdef
  set d := dScale m κ lam t with hddef
  have hr := S.hr
  set X : ℝ := b * r with hXdef
  have hX : 0 < X := by positivity
  have hXρ : X ≤ ρ0 := hXI.trans (min_le_right _ _)
  have hXmem : X ∈ Icc (-X) X := ⟨by linarith, le_rfl⟩
  have hXmem' : -X ∈ Icc (-X) X := ⟨le_rfl, by linarith⟩
  have hslopes := chord_slopes_gen (g := chart (f t)) (g' := chartD f f' t) S hb1 hηpos.le le_rfl
    (hclose X hXmem).1 (hclose (-X) hXmem').1 (hclose X hXmem).2 (hclose (-X) hXmem').2
  have hjump := jump_translate (g := f t) (g' := f' t) hX hslopes.1 hslopes.2
  refine ⟨htt0, (arctan_le_self_of_nonneg hX.le).trans hXρ, hjump.1, hjump.2, fun y hy1 hy2 => ?_⟩
  have hy3 : |y| < π / 2 := hy2.trans_lt (Real.arctan_lt_pi_div_two _)
  set x : ℝ := Real.tan y with hx
  have harc : Real.arctan x = y :=
    Real.arctan_tan (by linarith [(abs_lt.mp hy3).1]) (abs_lt.mp hy3).2
  have habs : |y| = Real.arctan |x| := by
    have := abs_arctan x
    rw [harc] at this
    exact this
  rw [habs] at hy1 hy2
  have hx1 : X ≤ |x| := Real.arctan_strictMono.le_iff_le.mp hy1
  have hx2 : |x| ≤ ρ0 := Real.arctan_strictMono.le_iff_le.mp hy2
  have hQ := hQpos x (abs_le.mp hx2) hx1
  unfold chartQ at hQ
  rw [harc] at hQ
  have hden : (0 : ℝ) < (1 + x ^ 2) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  by_contra hneg
  have hlt : f'' t y + f t y < 0 := not_le.mp hneg
  have := div_neg_of_neg_of_pos hlt hden
  linarith

/-- `local_feasible` at a contact at the angle `c`. -/
lemma contact_feasible {f f' f'' : ℝ → ℝ → ℝ} {t0 κ lam b c ρ0 : ℝ} {m : ℕ}
    (ht0 : 0 < t0)
    (hf : ContinuousOn (Function.uncurry f) (Ico 0 t0 ×ˢ (univ : Set ℝ)))
    (hf' : ContinuousOn (Function.uncurry f') (Ico 0 t0 ×ˢ (univ : Set ℝ)))
    (hf'' : ContinuousOn (Function.uncurry f'') (Ico 0 t0 ×ˢ (univ : Set ℝ)))
    (hderiv : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f t) (f' t θ) θ)
    (hderiv2 : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f' t) (f'' t θ) θ)
    (hκ : 0 < κ) (hlam : 0 < lam) (hm : 1 ≤ m) (hρ0 : 0 < ρ0)
    (hloc : ∀ x, x ≠ 0 → |x| ≤ ρ0 → 0 < f'' 0 (c + x) + f 0 (c + x))
    (hrem : ∀ η > 0, ∃ δ ∈ Ioo 0 t0, ∀ t x : ℝ, 0 ≤ t → t < δ → |x| < δ →
      |f'' t (c + x) + f t (c + x) - (-κ * t + lam * x ^ (2 * m))| ≤ η * (t + |x| ^ (2 * m)))
    (hb1 : 1 < b) :
    ∀ᶠ t in 𝓝[>] 0,
      t < t0 ∧ Real.arctan (b * rScale m κ lam t) ≤ ρ0 ∧
      (-((f t (c + Real.arctan (b * rScale m κ lam t))
              + f t (c - Real.arctan (b * rScale m κ lam t)))
            / (2 * Real.cos (Real.arctan (b * rScale m κ lam t))))
          * Real.sin (Real.arctan (b * rScale m κ lam t))
        + (f t (c + Real.arctan (b * rScale m κ lam t))
              - f t (c - Real.arctan (b * rScale m κ lam t)))
            / (2 * Real.sin (Real.arctan (b * rScale m κ lam t)))
          * Real.cos (Real.arctan (b * rScale m κ lam t))
        ≤ f' t (c + Real.arctan (b * rScale m κ lam t))) ∧
      (f' t (c - Real.arctan (b * rScale m κ lam t))
        ≤ (f t (c + Real.arctan (b * rScale m κ lam t))
              + f t (c - Real.arctan (b * rScale m κ lam t)))
            / (2 * Real.cos (Real.arctan (b * rScale m κ lam t)))
          * Real.sin (Real.arctan (b * rScale m κ lam t))
        + (f t (c + Real.arctan (b * rScale m κ lam t))
              - f t (c - Real.arctan (b * rScale m κ lam t)))
            / (2 * Real.sin (Real.arctan (b * rScale m κ lam t)))
          * Real.cos (Real.arctan (b * rScale m κ lam t))) ∧
      ∀ y, Real.arctan (b * rScale m κ lam t) ≤ |y| → |y| ≤ Real.arctan ρ0 →
        0 ≤ f'' t (c + y) + f t (c + y) := by
  obtain ⟨t1, ht1, h⟩ := local_feasible (f := fun t θ => f t (θ + c))
    (f' := fun t θ => f' t (θ + c)) (f'' := fun t θ => f'' t (θ + c)) ht0
    (rot_continuousOn hf c) (rot_continuousOn hf' c) (rot_continuousOn hf'' c)
    (fun t ht θ => rot_hasDerivAt (hderiv t ht) c θ)
    (fun t ht θ => rot_hasDerivAt (hderiv2 t ht) c θ) hκ hlam hm hρ0
    (fun x hx hx' => by
      have := hloc x hx hx'
      rwa [add_comm c x] at this)
    (rot_hrem hrem) hb1
  filter_upwards [Ioo_mem_nhdsGT ht1] with t ht
  obtain ⟨h1, h2, h3, h4, h5⟩ := h t ht.1 ht.2
  set β := Real.arctan (b * rScale m κ lam t) with hβ
  have e1 : β + c = c + β := add_comm _ _
  have e2 : -β + c = c - β := by ring
  refine ⟨h1, h2, ?_, ?_, fun y hy1 hy2 => ?_⟩
  · simpa only [e1, e2] using h3
  · simpa only [e1, e2] using h4
  · have h6 := h5 y hy1 hy2
    simp only [add_comm y c] at h6
    exact h6

set_option maxHeartbeats 1600000 in
/-- **Feasibility for several contacts.** Given the membership criterion `hmem` for sine
replacements on disjoint arcs (nonnegative curvature off the arcs and upward derivative jumps at
the arc ends), the simultaneous replacement of `f_t` on the arcs of half-widths
`β_{t,j} = arctan (b_j r_{t,j})` is a support function for all sufficiently small `t > 0`. -/
theorem multi_feasible {n : ℕ} {c : Fin n → ℝ} {m : Fin n → ℕ} {κ lam b : Fin n → ℝ}
    {f f' f'' : ℝ → ℝ → ℝ} {t0 : ℝ}
    (hc : StrictMono c) (hspan : ∀ i j, c j < c i + 2 * π)
    (ht0 : 0 < t0)
    (hpos : ∀ t ∈ Ico 0 t0, ∀ θ, 0 < f t θ)
    (hper : ∀ t ∈ Ico 0 t0, Function.Periodic (f t) (2 * π))
    (hf : ContinuousOn (Function.uncurry f) (Ico 0 t0 ×ˢ (univ : Set ℝ)))
    (hf' : ContinuousOn (Function.uncurry f') (Ico 0 t0 ×ˢ (univ : Set ℝ)))
    (hf'' : ContinuousOn (Function.uncurry f'') (Ico 0 t0 ×ˢ (univ : Set ℝ)))
    (hderiv : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f t) (f' t θ) θ)
    (hderiv2 : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f' t) (f'' t θ) θ)
    (hκ : ∀ j, 0 < κ j) (hlam : ∀ j, 0 < lam j) (hm : ∀ j, 1 ≤ m j)
    (hqpos : ∀ θ, (∀ j, Real.cos (θ - c j) ≠ 1) → 0 < f'' 0 θ + f 0 θ)
    (hrem : ∀ j, ∀ η > 0, ∃ δ ∈ Ioo 0 t0, ∀ t x : ℝ, 0 ≤ t → t < δ → |x| < δ →
      |f'' t (c j + x) + f t (c j + x) - (-(κ j) * t + lam j * x ^ (2 * m j))|
        ≤ η * (t + |x| ^ (2 * m j)))
    (hb1 : ∀ j, 1 < b j)
    (hmem : ∀ (g g' g'' : ℝ → ℝ) (β : Fin n → ℝ),
      Function.Periodic g (2 * π) → (∀ θ, 0 < g θ) →
      (∀ θ, HasDerivAt g (g' θ) θ) → (∀ θ, HasDerivAt g' (g'' θ) θ) →
      (∀ j, 0 < β j) → (∀ j, β j < π / 2) →
      (∀ i j, i < j → c i + β i < c j - β j) →
      (∀ i j, c j + β j < c i - β i + 2 * π) →
      (∀ θ, (∀ j, Real.cos (θ - c j) ≤ Real.cos (β j)) → 0 ≤ g'' θ + g θ) →
      (∀ j, -((g (c j + β j) + g (c j - β j)) / (2 * Real.cos (β j))) * Real.sin (β j)
            + (g (c j + β j) - g (c j - β j)) / (2 * Real.sin (β j)) * Real.cos (β j)
          ≤ g' (c j + β j)) →
      (∀ j, g' (c j - β j)
          ≤ (g (c j + β j) + g (c j - β j)) / (2 * Real.cos (β j)) * Real.sin (β j)
            + (g (c j + β j) - g (c j - β j)) / (2 * Real.sin (β j)) * Real.cos (β j)) →
      multiRepl g c β ∈ supportClass) :
    ∀ᶠ t in 𝓝[>] 0,
      multiRepl (f t) c (fun j => Real.arctan (b j * rScale (m j) (κ j) (lam j) t))
        ∈ supportClass := by
  have hπ := Real.pi_pos
  obtain ⟨s, hs0, hs1, hs2⟩ := exists_arc_sep hc hspan
  set ρ0 : ℝ := s / 3 with hρ0
  have hρ0pos : 0 < ρ0 := by positivity
  set ρ' : ℝ := Real.arctan ρ0 with hρ'
  have hρ'pos : 0 < ρ' := Real.arctan_pos.mpr hρ0pos
  have hρ'lt : ρ' < π / 2 := Real.arctan_lt_pi_div_two _
  -- `q_0 > 0` near each contact, except at the contact
  have hloc : ∀ j x, x ≠ 0 → |x| ≤ ρ0 → 0 < f'' 0 (c j + x) + f 0 (c j + x) := by
    intro j x hx0 hx
    have hx' := abs_le.mp hx
    apply hqpos
    intro i hcos
    have h0 : c j + x - c i = 0 :=
      (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hs2 j i]) (by linarith [hs2 i j])).mp hcos
    rcases lt_trichotomy i j with h | h | h
    · linarith [hs1 i j h]
    · subst h
      exact hx0 (by linarith)
    · linarith [hs1 j i h]
  -- `q_t > 0` away from all contacts, by compactness
  set K : Set ℝ := Icc 0 (2 * π) ∩ ⋂ j, {θ | Real.cos (θ - c j) ≤ Real.cos ρ'} with hK
  have hKc : IsCompact K := isCompact_Icc.inter_right (isClosed_iInter fun j =>
    isClosed_le (Real.continuous_cos.comp (continuous_id.sub continuous_const))
      continuous_const)
  have hcosρ : Real.cos ρ' < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith : ρ' ≤ π) hρ'pos
    rwa [Real.cos_zero] at this
  have hK0 : ∀ θ ∈ K, 0 < f'' 0 θ + f 0 θ := by
    intro θ hθ
    apply hqpos
    intro j hj
    have h1 : Real.cos (θ - c j) ≤ Real.cos ρ' := mem_iInter.mp hθ.2 j
    linarith
  obtain ⟨t2, ht2, hfar⟩ := compact_far_pos (q := fun t θ => f'' t θ + f t θ) ht0
    (hf''.add hf) hKc hK0
  have hev : ∀ᶠ t in 𝓝[>] 0, ∀ j,
      t < t0 ∧ Real.arctan (b j * rScale (m j) (κ j) (lam j) t) ≤ ρ0 ∧
      (-((f t (c j + Real.arctan (b j * rScale (m j) (κ j) (lam j) t))
              + f t (c j - Real.arctan (b j * rScale (m j) (κ j) (lam j) t)))
            / (2 * Real.cos (Real.arctan (b j * rScale (m j) (κ j) (lam j) t))))
          * Real.sin (Real.arctan (b j * rScale (m j) (κ j) (lam j) t))
        + (f t (c j + Real.arctan (b j * rScale (m j) (κ j) (lam j) t))
              - f t (c j - Real.arctan (b j * rScale (m j) (κ j) (lam j) t)))
            / (2 * Real.sin (Real.arctan (b j * rScale (m j) (κ j) (lam j) t)))
          * Real.cos (Real.arctan (b j * rScale (m j) (κ j) (lam j) t))
        ≤ f' t (c j + Real.arctan (b j * rScale (m j) (κ j) (lam j) t))) ∧
      (f' t (c j - Real.arctan (b j * rScale (m j) (κ j) (lam j) t))
        ≤ (f t (c j + Real.arctan (b j * rScale (m j) (κ j) (lam j) t))
              + f t (c j - Real.arctan (b j * rScale (m j) (κ j) (lam j) t)))
            / (2 * Real.cos (Real.arctan (b j * rScale (m j) (κ j) (lam j) t)))
          * Real.sin (Real.arctan (b j * rScale (m j) (κ j) (lam j) t))
        + (f t (c j + Real.arctan (b j * rScale (m j) (κ j) (lam j) t))
              - f t (c j - Real.arctan (b j * rScale (m j) (κ j) (lam j) t)))
            / (2 * Real.sin (Real.arctan (b j * rScale (m j) (κ j) (lam j) t)))
          * Real.cos (Real.arctan (b j * rScale (m j) (κ j) (lam j) t))) ∧
      ∀ y, Real.arctan (b j * rScale (m j) (κ j) (lam j) t) ≤ |y| → |y| ≤ Real.arctan ρ0 →
        0 ≤ f'' t (c j + y) + f t (c j + y) :=
    eventually_all.2 fun j => contact_feasible ht0 hf hf' hf'' hderiv hderiv2 (hκ j) (hlam j)
      (hm j) hρ0pos (hloc j) (hrem j) (hb1 j)
  filter_upwards [hev, Ioo_mem_nhdsGT ht2, Ioo_mem_nhdsGT ht0] with t h1 ht htt
  have htmem : t ∈ Ico 0 t0 := ⟨htt.1.le, htt.2⟩
  have hperf := hper t htmem
  have hperf' : Function.Periodic (f' t) (2 * π) :=
    periodic_deriv_of_periodic hperf (hderiv t htmem)
  have hperf'' : Function.Periodic (f'' t) (2 * π) :=
    periodic_deriv_of_periodic hperf' (hderiv2 t htmem)
  have hβ0 : ∀ j, 0 < Real.arctan (b j * rScale (m j) (κ j) (lam j) t) := fun j =>
    Real.arctan_pos.mpr
      (mul_pos (by linarith [hb1 j]) (scales_of_pos (hm j) (hκ j) (hlam j) htt.1).hr)
  have hβ1 : ∀ j, Real.arctan (b j * rScale (m j) (κ j) (lam j) t) < π / 2 := fun j =>
    Real.arctan_lt_pi_div_two _
  have hβρ : ∀ j, Real.arctan (b j * rScale (m j) (κ j) (lam j) t) ≤ ρ0 := fun j => (h1 j).2.1
  refine hmem (f t) (f' t) (f'' t) _ hperf (hpos t htmem) (hderiv t htmem) (hderiv2 t htmem)
    hβ0 hβ1 ?_ ?_ ?_ (fun j => (h1 j).2.2.1) (fun j => (h1 j).2.2.2.1)
  · intro i j hij
    linarith [hβρ i, hβρ j, hs1 i j hij]
  · intro i j
    linarith [hβρ i, hβρ j, hs2 i j]
  · intro θ hθ
    by_cases hall : ∀ j, Real.cos (θ - c j) ≤ Real.cos ρ'
    · -- far from all contacts
      obtain ⟨k, hk⟩ := exists_int_sub_mem 0 θ
      have hmemK : θ - k * (2 * π) ∈ K := by
        refine ⟨⟨hk.1, by linarith [hk.2]⟩, mem_iInter.mpr fun j => ?_⟩
        show Real.cos (θ - k * (2 * π) - c j) ≤ Real.cos ρ'
        rw [show θ - k * (2 * π) - c j = θ - c j - k * (2 * π) by ring,
          Real.cos_sub_int_mul_two_pi]
        exact hall j
      have h2 := hfar t ht.1.le ht.2 _ hmemK
      simp only [hperf''.sub_int_mul_eq k, hperf.sub_int_mul_eq k] at h2
      exact h2.le
    · -- near the contact `j`, outside its arc
      obtain ⟨j, hj⟩ := not_forall.mp hall
      have hj' : Real.cos ρ' < Real.cos (θ - c j) := not_le.mp hj
      obtain ⟨l, hl⟩ := exists_int_sub_mem (-π) (θ - c j)
      set y : ℝ := θ - c j - l * (2 * π) with hy
      have hyI : y ∈ Icc (-π) π := ⟨hl.1, by linarith [hl.2]⟩
      have hcy : Real.cos y = Real.cos (θ - c j) := Real.cos_sub_int_mul_two_pi _ l
      have hy1 : |y| ≤ ρ' :=
        (cos_le_cos_iff_abs_le hρ'pos.le (by linarith) hyI).mp (by rw [hcy]; exact hj'.le)
      have hy2 : Real.arctan (b j * rScale (m j) (κ j) (lam j) t) ≤ |y| :=
        abs_ge_of_cos_le (hβ0 j).le (by linarith [hβ1 j]) (abs_le.mpr hyI)
          (by rw [hcy]; exact hθ j)
      have h3 := (h1 j).2.2.2.2 y hy2 hy1
      have e : c j + y = θ - l * (2 * π) := by rw [hy]; ring
      rw [e, hperf''.sub_int_mul_eq l, hperf.sub_int_mul_eq l] at h3
      exact h3

/-! ## The law for several contacts -/

/-- From two-sided bounds `(1-ε) S ≤ E ≤ U ≤ (1+ε) S`, `S = Σ_j C_j t^{ν_j}`, to the asymptotic
statements: `E = S + o(Σ_j t^{ν_j})`, `E / S → 1`, `U / S → 1`. -/
lemma law_forms {n : ℕ} (hn : 0 < n) {C ν : Fin n → ℝ} (hC : ∀ j, 0 < C j) {E U : ℝ → ℝ}
    (hb : ∀ ε, 0 < ε → ε < 1 → ∀ᶠ t in 𝓝[>] 0,
      (1 - ε) * ∑ j, C j * t ^ ν j ≤ E t ∧ E t ≤ U t ∧ U t ≤ (1 + ε) * ∑ j, C j * t ^ ν j) :
    Tendsto (fun t => (E t - ∑ j, C j * t ^ ν j) / ∑ j, t ^ ν j) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t => E t / ∑ j, C j * t ^ ν j) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun t => U t / ∑ j, C j * t ^ ν j) (𝓝[>] 0) (𝓝 1) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hS : ∀ t, 0 < t → 0 < ∑ j, C j * t ^ ν j := fun t ht =>
    Finset.sum_pos (fun j _ => mul_pos (hC j) (Real.rpow_pos_of_pos ht _)) hne
  refine ⟨?_, ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    set K : ℝ := ∑ j, C j with hK
    have hKpos : 0 < K := Finset.sum_pos (fun j _ => hC j) hne
    set ε' : ℝ := min (ε / (2 * K)) (1 / 2) with hε'
    have hε'pos : 0 < ε' := lt_min (by positivity) (by norm_num)
    have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    filter_upwards [hb ε' hε'pos hε'1, self_mem_nhdsWithin] with t ht ht0
    obtain ⟨h1, h2, h3⟩ := ht
    have ht0' : 0 < t := ht0
    have hsum : 0 < ∑ j, t ^ ν j :=
      Finset.sum_pos (fun j _ => Real.rpow_pos_of_pos ht0' _) hne
    have hSK : ∑ j, C j * t ^ ν j ≤ K * ∑ j, t ^ ν j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos ht0' _).le
      exact Finset.single_le_sum (fun i _ => (hC i).le) (Finset.mem_univ j)
    have hSt := hS t ht0'
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hsum, div_lt_iff₀ hsum]
    have habs : |E t - ∑ j, C j * t ^ ν j| ≤ ε' * ∑ j, C j * t ^ ν j :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have hεK : ε' * K ≤ ε / 2 := by
      calc ε' * K ≤ ε / (2 * K) * K := mul_le_mul_of_nonneg_right (min_le_left _ _) hKpos.le
        _ = ε / 2 := by field_simp
    calc |E t - ∑ j, C j * t ^ ν j| ≤ ε' * ∑ j, C j * t ^ ν j := habs
      _ ≤ ε' * (K * ∑ j, t ^ ν j) := mul_le_mul_of_nonneg_left hSK hε'pos.le
      _ = ε' * K * ∑ j, t ^ ν j := by ring
      _ ≤ ε / 2 * ∑ j, t ^ ν j := mul_le_mul_of_nonneg_right hεK hsum.le
      _ < ε * ∑ j, t ^ ν j := mul_lt_mul_of_pos_right (by linarith) hsum
  · refine tendsto_ratio_of_eventually (u := E) (L := fun t => ∑ j, C j * t ^ ν j) hS
      fun ε hε hε1 => ?_
    filter_upwards [hb ε hε hε1] with t ht
    exact ⟨ht.1, ht.2.1.trans ht.2.2⟩
  · refine tendsto_ratio_of_eventually (u := U) (L := fun t => ∑ j, C j * t ^ ν j) hS
      fun ε hε hε1 => ?_
    filter_upwards [hb ε hε hε1] with t ht
    exact ⟨ht.1.trans ht.2.1, ht.2.2⟩

/-- **Remark after Theorem 2: finitely many separated angular contacts.** With contacts at the
angles `c j` (orders `2 m_j`, data `κ_j`, `λ_j`), `b_j` the balance root of eq. (7) for `m_j`,
`C_j = α_j^p σ_j E_{m_j,p}` and `ν_j = p + (2p+1)/(2 m_j)`:

* `E_p(t) = Σ_j C_j t^{ν_j} + o(Σ_j t^{ν_j})` as `t → 0+`;
* `E_p(t) / Σ_j C_j t^{ν_j} → 1`;
* the simultaneous sine replacement on the arcs of half-widths `arctan (b_j r_{t,j})` is
  feasible for small `t`, and its loss has the same asymptotics.

The hypothesis `hmem` is the membership criterion for sine replacements on disjoint arcs
(nonnegative curvature off the arcs, upward derivative jumps at the arc ends). -/
theorem theorem2_multi_of_mem {n : ℕ} {c : Fin n → ℝ} {m : Fin n → ℕ} {κ lam b : Fin n → ℝ}
    {f f' f'' : ℝ → ℝ → ℝ} {t0 p : ℝ}
    (hn : 0 < n) (hc : StrictMono c) (hspan : ∀ i j, c j < c i + 2 * π)
    (ht0 : 0 < t0)
    (hpos : ∀ t ∈ Ico 0 t0, ∀ θ, 0 < f t θ)
    (hper : ∀ t ∈ Ico 0 t0, Function.Periodic (f t) (2 * π))
    (hf : ContinuousOn (Function.uncurry f) (Ico 0 t0 ×ˢ (univ : Set ℝ)))
    (hf' : ContinuousOn (Function.uncurry f') (Ico 0 t0 ×ˢ (univ : Set ℝ)))
    (hf'' : ContinuousOn (Function.uncurry f'') (Ico 0 t0 ×ˢ (univ : Set ℝ)))
    (hderiv : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f t) (f' t θ) θ)
    (hderiv2 : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f' t) (f'' t θ) θ)
    (hκ : ∀ j, 0 < κ j) (hlam : ∀ j, 0 < lam j) (hm : ∀ j, 1 ≤ m j)
    (hqpos : ∀ θ, (∀ j, Real.cos (θ - c j) ≠ 1) → 0 < f'' 0 θ + f 0 θ)
    (hrem : ∀ j, ∀ η > 0, ∃ δ ∈ Ioo 0 t0, ∀ t x : ℝ, 0 ≤ t → t < δ → |x| < δ →
      |f'' t (c j + x) + f t (c j + x) - (-(κ j) * t + lam j * x ^ (2 * m j))|
        ≤ η * (t + |x| ^ (2 * m j)))
    (hp : 1 < p) (hb : ∀ j, b j ∈ Ioo 1 (bMax (m j))) (hbal : ∀ j, balance (m j) p (b j) = 0)
    (hmem : ∀ (g g' g'' : ℝ → ℝ) (β : Fin n → ℝ),
      Function.Periodic g (2 * π) → (∀ θ, 0 < g θ) →
      (∀ θ, HasDerivAt g (g' θ) θ) → (∀ θ, HasDerivAt g' (g'' θ) θ) →
      (∀ j, 0 < β j) → (∀ j, β j < π / 2) →
      (∀ i j, i < j → c i + β i < c j - β j) →
      (∀ i j, c j + β j < c i - β i + 2 * π) →
      (∀ θ, (∀ j, Real.cos (θ - c j) ≤ Real.cos (β j)) → 0 ≤ g'' θ + g θ) →
      (∀ j, -((g (c j + β j) + g (c j - β j)) / (2 * Real.cos (β j))) * Real.sin (β j)
            + (g (c j + β j) - g (c j - β j)) / (2 * Real.sin (β j)) * Real.cos (β j)
          ≤ g' (c j + β j)) →
      (∀ j, g' (c j - β j)
          ≤ (g (c j + β j) + g (c j - β j)) / (2 * Real.cos (β j)) * Real.sin (β j)
            + (g (c j + β j) - g (c j - β j)) / (2 * Real.sin (β j)) * Real.cos (β j)) →
      multiRepl g c β ∈ supportClass) :
    Tendsto
      (fun t => (sInf ((fun h : ℝ → ℝ => ∫ θ in (-π)..π, |h θ - f t θ| ^ p) '' supportClass)
          - ∑ j, alpha (m j) (κ j) (lam j) ^ p * sigma (m j) (κ j) (lam j)
              * modelLoss (m j) p (b j) * t ^ lawExponent (m j) p)
        / ∑ j, t ^ lawExponent (m j) p)
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto
      (fun t => sInf ((fun h : ℝ → ℝ => ∫ θ in (-π)..π, |h θ - f t θ| ^ p) '' supportClass)
        / ∑ j, alpha (m j) (κ j) (lam j) ^ p * sigma (m j) (κ j) (lam j)
              * modelLoss (m j) p (b j) * t ^ lawExponent (m j) p)
      (𝓝[>] 0) (𝓝 1) ∧
    (∀ᶠ t in 𝓝[>] 0,
      multiRepl (f t) c (fun j => Real.arctan (b j * rScale (m j) (κ j) (lam j) t))
        ∈ supportClass) ∧
    Tendsto
      (fun t => (∫ θ in (-π)..π, |multiRepl (f t) c
            (fun j => Real.arctan (b j * rScale (m j) (κ j) (lam j) t)) θ - f t θ| ^ p)
        / ∑ j, alpha (m j) (κ j) (lam j) ^ p * sigma (m j) (κ j) (lam j)
              * modelLoss (m j) p (b j) * t ^ lawExponent (m j) p)
      (𝓝[>] 0) (𝓝 1) := by
  have hfeas := multi_feasible hc hspan ht0 hpos hper hf hf' hf'' hderiv hderiv2 hκ hlam hm
    hqpos hrem (fun j => (hb j).1) hmem
  have hCpos : ∀ j, 0 < alpha (m j) (κ j) (lam j) ^ p * sigma (m j) (κ j) (lam j)
      * modelLoss (m j) p (b j) := fun j =>
    mul_pos (mul_pos (Real.rpow_pos_of_pos (alpha_pos (hκ j) (hlam j)) _)
      (sigma_pos (hκ j) (hlam j))) (modelLoss_pos (hm j) (by linarith) (hb j))
  obtain ⟨a1, a2, a3⟩ := law_forms hn
    (C := fun j => alpha (m j) (κ j) (lam j) ^ p * sigma (m j) (κ j) (lam j)
      * modelLoss (m j) p (b j))
    (ν := fun j => lawExponent (m j) p) hCpos
    (E := fun t => sInf ((fun h : ℝ → ℝ => ∫ θ in (-π)..π, |h θ - f t θ| ^ p) '' supportClass))
    (U := fun t => ∫ θ in (-π)..π, |multiRepl (f t) c
      (fun j => Real.arctan (b j * rScale (m j) (κ j) (lam j) t)) θ - f t θ| ^ p)
    (by
      intro ε hε hε1
      filter_upwards [multi_lower hn hc hspan hper hderiv hderiv2 hκ hlam hm hrem hp hb hbal
          hε hε1,
        multi_upper hc hspan hper hderiv hderiv2 hκ hlam hm hrem hp hb hε, hfeas]
        with t h1 h2 h3
      refine ⟨le_csInf (supportClass_nonempty.image _) ?_,
        csInf_le (angLoss_bddBelow p (f t)) ⟨_, h3, rfl⟩, h2⟩
      rintro _ ⟨h, hh, rfl⟩
      exact h1 h hh)
  exact ⟨a1, a2, hfeas, a3⟩

end

end PredictConvexFitLoss

#print axioms PredictConvexFitLoss.multi_lower
#print axioms PredictConvexFitLoss.multi_upper
#print axioms PredictConvexFitLoss.multi_feasible
#print axioms PredictConvexFitLoss.theorem2_multi_of_mem
