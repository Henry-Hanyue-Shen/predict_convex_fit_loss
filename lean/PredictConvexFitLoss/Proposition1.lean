/-
Proposition 1 (eq. 13): representation transfer by Minkowski's inequality.
-/
import Mathlib

open MeasureTheory Filter Topology Set

namespace PredictConvexFitLoss

noncomputable section

/-- Minkowski's inequality in real (Bochner-integral) form, for real-valued functions in `L^p`,
`p ≥ 1`. -/
theorem integral_rpow_abs_add_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ}
    (hp : 1 ≤ p) {u v : X → ℝ}
    (hu : MemLp u (ENNReal.ofReal p) μ) (hv : MemLp v (ENNReal.ofReal p) μ) :
    (∫ x, |u x + v x| ^ p ∂μ) ^ (1 / p)
      ≤ (∫ x, |u x| ^ p ∂μ) ^ (1 / p) + (∫ x, |v x| ^ p ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have h0 : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  have htop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have h1 : (1 : ENNReal) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp
  have nn : ∀ w : X → ℝ, 0 ≤ (∫ a, ‖w a‖ ^ (ENNReal.ofReal p).toReal ∂μ)
      ^ (ENNReal.ofReal p).toReal⁻¹ := fun w =>
    Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _
  have hadd := eLpNorm_add_le hu.1 hv.1 h1
  rw [(hu.add hv).eLpNorm_eq_integral_rpow_norm h0 htop,
    hu.eLpNorm_eq_integral_rpow_norm h0 htop, hv.eLpNorm_eq_integral_rpow_norm h0 htop,
    ← ENNReal.ofReal_add (nn u) (nn v),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (nn u) (nn v))] at hadd
  simpa [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs, one_div] using hadd

/-- **Proposition 1** (eq. (13)), representation transfer.

`(X, μ)` is the fitting domain with its measure, `A` the feasible class, `W t` the allowed
representation, `f t` the target. Losses are `∫ |h - f_t|^p dμ`; `E_p(t)` and `E_{W_t,p}(t)` are
the infima (`sInf` of the image sets) over `A` and over `W t ∩ A`; `u ~ C t^ν` means
`u / (C t^ν) → 1` as `t → 0+`.

Hypotheses: `E_p(t) ~ C t^ν` (`hE`); the feasible construction `happ t` attains the same leading
loss (`happA`, `happE`); `hW t ∈ W t ∩ A` with `‖hW t - happ t‖_{L^p} = o(t^{ν/p})`
(`hWmem`, `hclose`).

Hypotheses made explicit that are implicit in the paper: `happ t - f t` and `hW t - happ t` are in
`L^p(μ)` for `t` near `0+` (`happL`, `hWL`). The membership hypotheses are only required
eventually as `t → 0+`. -/
theorem transfer {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : ℝ) (hp : 1 < p)
    (A : Set (X → ℝ)) (W : ℝ → Set (X → ℝ)) (f happ hW : ℝ → X → ℝ) (C ν : ℝ) (hC : 0 < C)
    (hE : Tendsto (fun t => sInf ((fun h : X → ℝ => ∫ x, |h x - f t x| ^ p ∂μ) '' A) / (C * t ^ ν))
      (𝓝[>] 0) (𝓝 1))
    (happA : ∀ᶠ t in 𝓝[>] 0, happ t ∈ A)
    (happL : ∀ᶠ t in 𝓝[>] 0, MemLp (fun x => happ t x - f t x) (ENNReal.ofReal p) μ)
    (happE : Tendsto (fun t => (∫ x, |happ t x - f t x| ^ p ∂μ) / (C * t ^ ν)) (𝓝[>] 0) (𝓝 1))
    (hWmem : ∀ᶠ t in 𝓝[>] 0, hW t ∈ W t ∩ A)
    (hWL : ∀ᶠ t in 𝓝[>] 0, MemLp (fun x => hW t x - happ t x) (ENNReal.ofReal p) μ)
    (hclose : Tendsto (fun t => (∫ x, |hW t x - happ t x| ^ p ∂μ) ^ (1 / p) / t ^ (ν / p))
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => sInf ((fun h : X → ℝ => ∫ x, |h x - f t x| ^ p ∂μ) '' (W t ∩ A))
      / (C * t ^ ν)) (𝓝[>] 0) (𝓝 1) := by
  have _ := happA
  have hp0 : 0 < p := by linarith
  have hLnn : ∀ (t : ℝ) (h : X → ℝ), 0 ≤ ∫ x, |h x - f t x| ^ p ∂μ := fun t h =>
    integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  have hbdd : ∀ (t : ℝ) (S : Set (X → ℝ)),
      BddBelow ((fun h : X → ℝ => ∫ x, |h x - f t x| ^ p ∂μ) '' S) := fun t S =>
    ⟨0, by rintro _ ⟨h, -, rfl⟩; exact hLnn t h⟩
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hup : Tendsto (fun t => ((((∫ x, |happ t x - f t x| ^ p ∂μ) / (C * t ^ ν)) ^ (1 / p)
      + ((∫ x, |hW t x - happ t x| ^ p ∂μ) ^ (1 / p) / t ^ (ν / p)) / C ^ (1 / p)) ^ p))
      (𝓝[>] 0) (𝓝 1) := by
    have h1 := (happE.rpow_const (p := 1 / p) (Or.inl one_ne_zero)).add
      (hclose.div_const (C ^ (1 / p)))
    have h2 := h1.rpow_const (p := p) (Or.inr hp0.le)
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hE hup ?_ ?_
  · filter_upwards [hWmem, hpos] with t hW' ht
    have hD : 0 < C * t ^ ν := mul_pos hC (Real.rpow_pos_of_pos ht _)
    refine div_le_div_of_nonneg_right ?_ hD.le
    exact csInf_le_csInf (hbdd t A) ⟨_, mem_image_of_mem _ hW'⟩ (image_mono inter_subset_right)
  · filter_upwards [hWmem, hpos, happL, hWL] with t hW' ht hL1 hL2
    have htν : 0 < t ^ ν := Real.rpow_pos_of_pos ht _
    have hD : 0 < C * t ^ ν := mul_pos hC htν
    have hmk := integral_rpow_abs_add_le hp.le hL2 hL1
    have e : ∀ x, hW t x - happ t x + (happ t x - f t x) = hW t x - f t x := fun x => by ring
    simp only [e] at hmk
    set LW : ℝ := ∫ x, |hW t x - f t x| ^ p ∂μ with hLW
    set a : ℝ := ∫ x, |happ t x - f t x| ^ p ∂μ with ha
    set b : ℝ := (∫ x, |hW t x - happ t x| ^ p ∂μ) ^ (1 / p) with hb
    have hLW0 : 0 ≤ LW := hLnn t _
    have ha0 : 0 ≤ a := hLnn t _
    have hb0 : 0 ≤ b :=
      Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _) _
    have hpp : 1 / p * p = 1 := by field_simp
    have h3 : LW ≤ (b + a ^ (1 / p)) ^ p := by
      have := Real.rpow_le_rpow (Real.rpow_nonneg hLW0 _) hmk hp0.le
      rwa [← Real.rpow_mul hLW0, hpp, Real.rpow_one] at this
    have hDp : (C * t ^ ν) ^ (1 / p) = C ^ (1 / p) * t ^ (ν / p) := by
      rw [Real.mul_rpow hC.le htν.le, ← Real.rpow_mul ht.le, mul_one_div]
    have hCp : 0 < C ^ (1 / p) := Real.rpow_pos_of_pos hC _
    have htp : 0 < t ^ (ν / p) := Real.rpow_pos_of_pos ht _
    have hDpp : ((C * t ^ ν) ^ (1 / p)) ^ p = C * t ^ ν := by
      rw [← Real.rpow_mul hD.le, hpp, Real.rpow_one]
    have hrew : (a / (C * t ^ ν)) ^ (1 / p) + b / t ^ (ν / p) / C ^ (1 / p)
        = (b + a ^ (1 / p)) / (C * t ^ ν) ^ (1 / p) := by
      rw [Real.div_rpow ha0 hD.le, hDp]
      field_simp
      ring
    have hfin : ((a / (C * t ^ ν)) ^ (1 / p) + b / t ^ (ν / p) / C ^ (1 / p)) ^ p
        = (b + a ^ (1 / p)) ^ p / (C * t ^ ν) := by
      rw [hrew, Real.div_rpow (add_nonneg hb0 (Real.rpow_nonneg ha0 _))
        (Real.rpow_nonneg hD.le _), hDpp]
    rw [hfin]
    refine div_le_div_of_nonneg_right ?_ hD.le
    exact (csInf_le (hbdd t _) (mem_image_of_mem _ hW')).trans h3

end

end PredictConvexFitLoss

#print axioms PredictConvexFitLoss.integral_rpow_abs_add_le
#print axioms PredictConvexFitLoss.transfer
