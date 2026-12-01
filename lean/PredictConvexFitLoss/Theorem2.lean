/-
Theorem 2 (eq. (12)) in full.

Assembly of:
* `PredictConvexFitLoss/Theorem2Bounds.lean`           : lower bound, and the law given feasibility of the sine
                                     replacement (`theorem2_of_feasible`);
* `PredictConvexFitLoss/SupportMembership.lean`  : a positive periodic function with h'' + h >= 0 off an arc,
                                     sinusoidal on the arc, with upward derivative jumps, is a
                                     support function (`sineRepl_mem_supportClass`);
* `PredictConvexFitLoss/WindowControl.lean`, `PredictConvexFitLoss/Theorem2Feasibility.lean` : the replacement of f_t satisfies these
                                     conditions for all sufficiently small t > 0.

Main results: `sineRepl_feasible` and `theorem2`.
-/
import PredictConvexFitLoss.Theorem2Bounds
import PredictConvexFitLoss.SupportMembership
import PredictConvexFitLoss.Theorem2Feasibility

open MeasureTheory Set Filter Topology
open scoped Real

namespace PredictConvexFitLoss

noncomputable section

/-! `chartD`, `chartQ` and `chart_contactHyp` (the chart family satisfies the hypotheses of
Theorem 1 on `[-1, 1]`) are in `PredictConvexFitLoss/Theorem2Lemmas.lean`. -/

/-! ## Feasibility of the sine replacement for small t -/

set_option maxHeartbeats 1600000 in
/-- **Feasibility in H** (the step the paper obtains from the cited characterization of support
functions): under the hypotheses of Theorem 2, for every `b > 1` the replacement of `f_t` on
`[-β, β]`, `β = arctan (b r_t)`, by `A cos θ + B sin θ` is a support function, for all sufficiently
small `t > 0`. -/
theorem sineRepl_feasible {f f' f'' : ℝ → ℝ → ℝ} {t0 κ lam b : ℝ} {m : ℕ}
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
    (hb1 : 1 < b) :
    ∀ᶠ t in 𝓝[>] 0, sineRepl (f t) (Real.arctan (b * rScale m κ lam t)) ∈ supportClass := by
  have H := chart_contactHyp ht0 hf hf' hf'' hderiv hderiv2 hκ hlam hm hq00 hqpos hrem
  have hπ := Real.pi_pos
  have hb2m : (1 : ℝ) < b ^ (2 * m) := one_lt_pow₀ hb1 (by omega)
  set η : ℝ := ((m : ℝ) + 1) * b * (b ^ (2 * m) - 1) with hηdef
  have hηpos : 0 < η := by
    have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < b := by linarith
    have h3 : (0 : ℝ) < b ^ (2 * m) - 1 := by linarith
    positivity
  obtain ⟨t1, ht1, hc⟩ := control_gen H hb1 le_rfl hηpos
  have hqc : ContinuousOn (Function.uncurry fun t θ => f'' t θ + f t θ)
      (Ico 0 t0 ×ˢ (univ : Set ℝ)) := hf''.add hf
  obtain ⟨t2, ht2, hfar⟩ := circle_far_pos (q := fun t θ => f'' t θ + f t θ) ht0 hqc hqpos
    (δ := π / 4) (by positivity) (by linarith)
  filter_upwards [Ioo_mem_nhdsGT (lt_min ht1 ht2)] with t ht
  obtain ⟨htt0, hXI, hclose, hQpos⟩ := hc t ht.1 (ht.2.trans_le (min_le_left _ _))
  have htt2 : t < t2 := ht.2.trans_le (min_le_right _ _)
  have htmem : t ∈ Ico 0 t0 := ⟨ht.1.le, htt0⟩
  have S := scales_of_pos hm hκ hlam ht.1
  set r := rScale m κ lam t with hrdef
  set d := dScale m κ lam t with hddef
  have hr := S.hr
  set X : ℝ := b * r with hXdef
  have hX : 0 < X := by positivity
  have hX1 : X ≤ 1 := by
    have := hXI.trans (min_le_right _ _)
    simpa using this
  have hXmem : X ∈ Icc (-X) X := ⟨by linarith, le_rfl⟩
  have hXmem' : -X ∈ Icc (-X) X := ⟨le_rfl, by linarith⟩
  have hslopes := chord_slopes_gen (g := chart (f t)) (g' := chartD f f' t) S hb1 hηpos.le le_rfl
    (hclose X hXmem).1 (hclose (-X) hXmem').1 (hclose X hXmem).2 (hclose (-X) hXmem').2
  have hjump := jump_translate (g := f t) (g' := f' t) hX hslopes.1 hslopes.2
  set β : ℝ := Real.arctan X with hβdef
  have hβ0 : 0 < β := Real.arctan_pos.mpr hX
  have hβ1 : β < π / 2 := Real.arctan_lt_pi_div_two X
  have htanβ : Real.tan β = X := Real.tan_arctan X
  -- periodicity
  have hperf := hper t htmem
  have hperf' : Function.Periodic (f' t) (2 * π) :=
    periodic_deriv_of_periodic hperf (hderiv t htmem)
  have hperf'' : Function.Periodic (f'' t) (2 * π) :=
    periodic_deriv_of_periodic hperf' (hderiv2 t htmem)
  -- nonnegative curvature outside the open arc
  have hq : ∀ θ, Real.cos θ ≤ Real.cos β → 0 ≤ f'' t θ + f t θ := by
    intro θ hθ
    have hperF : Function.Periodic (fun θ => (f'' t θ + f t θ, Real.cos θ)) (2 * π) := by
      intro y
      simp only [hperf'' y, hperf y, Real.cos_add_two_pi]
    obtain ⟨θ0, hθ0, hF⟩ := hperF.exists_mem_Ioc (by positivity : (0 : ℝ) < 2 * π) θ (-π)
    have hF1 : f'' t θ + f t θ = f'' t θ0 + f t θ0 := congrArg Prod.fst hF
    have hF2 : Real.cos θ = Real.cos θ0 := congrArg Prod.snd hF
    rw [hF1]
    rw [hF2] at hθ
    have hθ0abs : |θ0| ≤ π := abs_le.mpr ⟨hθ0.1.le, by linarith [hθ0.2]⟩
    have hβθ : β ≤ |θ0| := abs_ge_of_cos_le hβ0.le (by linarith) hθ0abs hθ
    rcases le_or_gt |θ0| (π / 4) with hnear | hfar'
    · -- chart region
      have hθ0lo : -(π / 2) < θ0 := by linarith [(abs_le.mp hnear).1]
      have hθ0hi : θ0 < π / 2 := by linarith [(abs_le.mp hnear).2]
      set x : ℝ := Real.tan θ0 with hxdef
      have harc : Real.arctan x = θ0 := Real.arctan_tan hθ0lo hθ0hi
      have hmono := Real.strictMonoOn_tan
      have hmem : ∀ y : ℝ, |y| ≤ π / 4 → y ∈ Ioo (-(π / 2)) (π / 2) := fun y hy =>
        ⟨by linarith [(abs_le.mp hy).1], by linarith [(abs_le.mp hy).2]⟩
      have hq4 : (π / 4) ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
      have hq4' : -(π / 4) ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
      have hx1 : x ≤ 1 := by
        rw [← Real.tan_pi_div_four]
        exact hmono.monotoneOn (hmem θ0 hnear) hq4 (abs_le.mp hnear).2
      have hx2 : -1 ≤ x := by
        have : Real.tan (-(π / 4)) = -1 := by rw [Real.tan_neg, Real.tan_pi_div_four]
        rw [← this]
        exact hmono.monotoneOn hq4' (hmem θ0 hnear) (abs_le.mp hnear).1
      have hβmem : β ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith, hβ1⟩
      have hbx : X ≤ |x| := by
        rcases le_total 0 θ0 with h0 | h0
        · rw [abs_of_nonneg h0] at hβθ
          have h1 : Real.tan β ≤ Real.tan θ0 := hmono.monotoneOn hβmem (hmem θ0 hnear) hβθ
          rw [htanβ] at h1
          exact h1.trans (le_abs_self _)
        · rw [abs_of_nonpos h0] at hβθ
          have hneg : -θ0 ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
          have h1 : Real.tan β ≤ Real.tan (-θ0) := hmono.monotoneOn hβmem hneg hβθ
          rw [htanβ, Real.tan_neg] at h1
          exact h1.trans (neg_le_abs _)
      have hQ := hQpos x ⟨hx2, hx1⟩ hbx
      unfold chartQ at hQ
      rw [harc] at hQ
      have hden : (0 : ℝ) < (1 + x ^ 2) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      by_contra hneg
      have hlt : f'' t θ0 + f t θ0 < 0 := not_le.mp hneg
      have := div_neg_of_neg_of_pos hlt hden
      linarith
    · -- far region
      rcases le_total 0 θ0 with h0 | h0
      · rw [abs_of_nonneg h0] at hfar'
        exact (hfar t ht.1.le htt2 θ0 ⟨hfar'.le, by linarith [hθ0.2]⟩).le
      · rw [abs_of_nonpos h0] at hfar'
        have h1 := hfar t ht.1.le htt2 (θ0 + 2 * π) ⟨by linarith [hθ0.1], by linarith⟩
        simp only [hperf'' θ0, hperf θ0] at h1
        exact h1.le
  exact sineRepl_mem_supportClass hβ0 hβ1 hperf (hpos t htmem) (hderiv t htmem)
    (hderiv2 t htmem) hq hjump.1 hjump.2

/-! ## Theorem 2 -/

/-- **Theorem 2, eq. (12).** Under the angular contact hypotheses, with `b = b_{m,p}` the balance
root of eq. (7) and `E_{m,p} = modelLoss m p b`:
`E_p(t) = inf_{h ∈ H} ∫_T |h - f_t|^p dθ ~ α^p σ E_{m,p} t^ν`, `ν = p + (2p+1)/(2m)`, as `t → 0+`.
The second conclusion: the paper's sine replacement attains the leading loss. -/
theorem theorem2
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
    (hp : 1 < p) (hb : b ∈ Ioo 1 (bMax m)) (hbal : balance m p b = 0) :
    Tendsto
      (fun t => sInf ((fun h : ℝ → ℝ => ∫ θ in (-π)..π, |h θ - f t θ| ^ p) '' supportClass)
        / (alpha m κ lam ^ p * sigma m κ lam * modelLoss m p b * t ^ lawExponent m p))
      (𝓝[>] 0) (𝓝 1) ∧
    Tendsto
      (fun t => (∫ θ in (-π)..π,
          |sineRepl (f t) (Real.arctan (b * rScale m κ lam t)) θ - f t θ| ^ p)
        / (alpha m κ lam ^ p * sigma m κ lam * modelLoss m p b * t ^ lawExponent m p))
      (𝓝[>] 0) (𝓝 1) :=
  theorem2_of_feasible ht0 hpos hper hf hf' hf'' hderiv hderiv2 hκ hlam hm hq00 hqpos hrem hp hb hbal
    (sineRepl_feasible ht0 hpos hper hf hf' hf'' hderiv hderiv2 hκ hlam hm hq00 hqpos hrem hb.1)

end

end PredictConvexFitLoss

#print axioms PredictConvexFitLoss.sineRepl_feasible
#print axioms PredictConvexFitLoss.theorem2
