/-
Circle-level lemmas for the feasibility of the sine replacement in
Theorem 2 (positivity of the angular curvature outside the replaced arc, and translation of the
chart derivative jumps into angular derivative jumps).
-/
import PredictConvexFitLoss.WindowControl
import PredictConvexFitLoss.SupportFunctions

open MeasureTheory Set Filter Topology
open scoped Real

namespace PredictConvexFitLoss

noncomputable section

/-! ## Periodicity of derivatives -/

lemma periodic_deriv_of_periodic {g g' : ℝ → ℝ} {T : ℝ} (hper : Function.Periodic g T)
    (hd : ∀ θ, HasDerivAt g (g' θ) θ) : Function.Periodic g' T := by
  intro θ
  have h1 : HasDerivAt (fun x => g (x + T)) (g' (θ + T)) θ := by
    have := (hd (θ + T)).comp θ ((hasDerivAt_id θ).add_const T)
    simpa using this
  have h2 : (fun x => g (x + T)) = g := funext hper
  rw [h2] at h1
  exact h1.unique (hd θ)

/-! ## The arc `cos β ≤ cos θ` on the fundamental interval -/

lemma abs_ge_of_cos_le {β θ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ π) (hθ : |θ| ≤ π)
    (h : Real.cos θ ≤ Real.cos β) : β ≤ |θ| := by
  by_contra hlt
  have hlt' : |θ| < β := not_le.mp hlt
  have h1 : Real.cos β < Real.cos |θ| :=
    Real.strictAntiOn_cos ⟨abs_nonneg θ, hθ⟩ ⟨hβ0, hβ1⟩ hlt'
  rw [Real.cos_abs] at h1
  linarith

/-! ## Positivity of the angular curvature far from the contact -/

/-- If `q` is jointly continuous on `[0, t0) × ℝ` and `q 0 θ > 0` whenever `cos θ ≠ 1`, then for
every `δ ∈ (0, π)` and all sufficiently small `t ≥ 0`, `q t θ > 0` on `[δ, 2π - δ]`. -/
lemma circle_far_pos {q : ℝ → ℝ → ℝ} {t0 : ℝ} (ht0 : 0 < t0)
    (hq : ContinuousOn (Function.uncurry q) (Ico 0 t0 ×ˢ (univ : Set ℝ)))
    (hqpos : ∀ θ, Real.cos θ ≠ 1 → 0 < q 0 θ) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π) :
    ∃ t2 > 0, ∀ t, 0 ≤ t → t < t2 → ∀ θ ∈ Icc δ (2 * π - δ), 0 < q t θ := by
  set S : Set ℝ := Icc δ (2 * π - δ) with hS
  have hScomp : IsCompact S := isCompact_Icc
  have hne : S.Nonempty := ⟨δ, le_rfl, by linarith⟩
  have hq0c : ContinuousOn (fun θ => q 0 θ) S := by
    have h1 : ContinuousOn (fun θ : ℝ => ((0 : ℝ), θ)) S :=
      (continuous_const.prodMk continuous_id).continuousOn
    exact hq.comp h1 (fun θ _ => ⟨⟨le_rfl, ht0⟩, mem_univ _⟩)
  have hcos : ∀ θ ∈ S, Real.cos θ ≠ 1 := by
    intro θ hθ hc
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff θ).mp hc
    have hπ := Real.pi_pos
    have h1 : (0 : ℝ) < n := by
      by_contra hneg
      have hn0 : (n : ℝ) ≤ 0 := not_lt.mp hneg
      have : (n : ℝ) * (2 * π) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn0 (by positivity)
      linarith [hθ.1]
    have h2 : (n : ℝ) < 1 := by
      by_contra hge
      have hn1 : (1 : ℝ) ≤ n := not_lt.mp hge
      have : 1 * (2 * π) ≤ (n : ℝ) * (2 * π) := mul_le_mul_of_nonneg_right hn1 (by positivity)
      linarith [hθ.2]
    have h1' : (0 : ℤ) < n := by exact_mod_cast h1
    have h2' : n < (1 : ℤ) := by exact_mod_cast h2
    omega
  obtain ⟨θ0, hθ0, hmin⟩ := hScomp.exists_isMinOn hne hq0c
  set μ := q 0 θ0 with hμ
  have hμpos : 0 < μ := hqpos θ0 (hcos θ0 hθ0)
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

/-! ## Chart derivative jumps versus angular derivative jumps -/

/-- Algebraic core: with `c = cos β`, `sn = sin β`, `gp = g β`, `gm = g (-β)`. -/
lemma jump_algebra {c sn gp gm : ℝ} (hc : 0 < c) (hsn : 0 < sn) (hsc : sn ^ 2 + c ^ 2 = 1) :
    -((gp + gm) / (2 * c)) * sn + (gp - gm) / (2 * sn) * c
      = ((gp - gm) / (2 * sn) - sn * gp) / c ∧
    (gp + gm) / (2 * c) * sn + (gp - gm) / (2 * sn) * c
      = ((gp - gm) / (2 * sn) + sn * gm) / c := by
  constructor
  · have key : -((gp + gm) / (2 * c)) * sn + (gp - gm) / (2 * sn) * c
        - ((gp - gm) / (2 * sn) - sn * gp) / c
        = (gp - gm) * (sn ^ 2 + c ^ 2 - 1) / (2 * c * sn) := by
      field_simp; ring
    rw [hsc] at key
    have : (gp - gm) * (1 - 1 : ℝ) / (2 * c * sn) = 0 := by simp
    linarith
  · have key : (gp + gm) / (2 * c) * sn + (gp - gm) / (2 * sn) * c
        - ((gp - gm) / (2 * sn) + sn * gm) / c
        = (gp - gm) * (sn ^ 2 + c ^ 2 - 1) / (2 * c * sn) := by
      field_simp; ring
    rw [hsc] at key
    have : (gp - gm) * (1 - 1 : ℝ) / (2 * c * sn) = 0 := by simp
    linarith

/-- The chord-slope inequalities of `G = chart g` at `± X` (with first derivative
`G'(x) = (x g(arctan x) + g'(arctan x)) / sqrt(1 + x^2)`) are the angular derivative-jump
inequalities at `± β`, `β = arctan X`. -/
lemma jump_translate {g g' : ℝ → ℝ} {X : ℝ} (hX : 0 < X)
    (hR : (chart g X - chart g (-X)) / (2 * X)
      ≤ (X * g (Real.arctan X) + g' (Real.arctan X)) / Real.sqrt (1 + X ^ 2))
    (hL : (-X * g (Real.arctan (-X)) + g' (Real.arctan (-X))) / Real.sqrt (1 + (-X) ^ 2)
      ≤ (chart g X - chart g (-X)) / (2 * X)) :
    (-((g (Real.arctan X) + g (-Real.arctan X)) / (2 * Real.cos (Real.arctan X)))
        * Real.sin (Real.arctan X)
      + (g (Real.arctan X) - g (-Real.arctan X)) / (2 * Real.sin (Real.arctan X))
        * Real.cos (Real.arctan X) ≤ g' (Real.arctan X)) ∧
    (g' (-Real.arctan X) ≤ (g (Real.arctan X) + g (-Real.arctan X)) / (2 * Real.cos (Real.arctan X))
        * Real.sin (Real.arctan X)
      + (g (Real.arctan X) - g (-Real.arctan X)) / (2 * Real.sin (Real.arctan X))
        * Real.cos (Real.arctan X)) := by
  set β := Real.arctan X with hβ
  set w : ℝ := Real.sqrt (1 + X ^ 2) with hw
  have hwpos : 0 < w := Real.sqrt_pos.mpr (by positivity)
  have hcos : Real.cos β = 1 / w := Real.cos_arctan X
  have hsin : Real.sin β = X / w := Real.sin_arctan X
  have hc : 0 < Real.cos β := by rw [hcos]; positivity
  have hsn : 0 < Real.sin β := by rw [hsin]; positivity
  have hsc : Real.sin β ^ 2 + Real.cos β ^ 2 = 1 := Real.sin_sq_add_cos_sq β
  have hw2 : Real.sqrt (1 + (-X) ^ 2) = w := by rw [neg_sq]
  have harc : Real.arctan (-X) = -β := Real.arctan_neg X
  have hXeq : X = Real.sin β / Real.cos β := by rw [hsin, hcos]; field_simp
  have hweq : w = 1 / Real.cos β := by rw [hcos]; field_simp
  rw [hw2, harc] at hL
  have hGp : chart g X = g β / Real.cos β := by
    unfold chart; rw [← hw, hweq]; ring
  have hGm : chart g (-X) = g (-β) / Real.cos β := by
    unfold chart; rw [neg_sq, ← hw, harc, hweq]; ring
  set c := Real.cos β with hcdef
  set sn := Real.sin β with hsndef
  set gp := g β with hgp
  set gm := g (-β) with hgm
  obtain ⟨e1, e2⟩ := jump_algebra (gp := gp) (gm := gm) hc hsn hsc
  have hslope : (chart g X - chart g (-X)) / (2 * X) = (gp - gm) / (2 * sn) := by
    rw [hGp, hGm, hXeq]; field_simp
  rw [hslope] at hR hL
  constructor
  · rw [e1, div_le_iff₀ hc]
    have h1 : (X * gp + g' β) / w = sn * gp + g' β * c := by
      rw [hweq, hXeq]; field_simp
    rw [h1] at hR
    linarith
  · rw [e2, le_div_iff₀ hc]
    have h1 : (-X * gm + g' (-β)) / w = -(sn * gm) + g' (-β) * c := by
      rw [hweq, hXeq]; field_simp
    rw [h1] at hL
    linarith

end

end PredictConvexFitLoss
