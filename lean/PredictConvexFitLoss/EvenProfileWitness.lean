/-
The potential witness of a locally even profile (Section 4.5).

Setting: `f` continuous, `2π`-periodic and even, `0 < β < π/2`, reference `h* = sineRepl f β`
(`A cos θ` with `A = f(β)/cos β` on the contact neighbourhood `[-β, β]`, `f` elsewhere), residual
`ρ = A cos - f` with residual balance `∫_0^β ρ cos = 0` and a single sign change.

* `arcCut`, `circleLift` : extension by zero outside `[-β, β]` and `2π`-periodization.
* `evenPotential` : the periodic potential `μ`, equal to `∫_{-β}^θ sin(θ - y) ρ(y) dy` on the
  contact neighbourhood and to `0` elsewhere.
* `evenPotential_properties` : `μ` is `2π`-periodic, nonnegative and `C²`, `Lμ = μ'' + μ = h* - f`
  and `∫_T μ d(Lh*) = 0`.
* `even_profile_witness`, `even_profile_optimal` : if `h* ∈ H`, then
  `∫_T (h* - f)(h - h*) ≥ 0` for every `h ∈ H`, and `h*` minimizes the continuous squared loss.
* `multi_even_profile_witness`, `multi_even_profile_optimal` : the same for several disjoint
  contact neighbourhoods, `h* = multiRepl f c β`, with the sum of the translated potentials.
-/
import PredictConvexFitLoss.PotentialWitnesses
import PredictConvexFitLoss.ValidationDeductions
import PredictConvexFitLoss.PiecewiseSupport

open MeasureTheory Set Filter Topology
open scoped Real

namespace PredictConvexFitLoss

noncomputable section

/-! ## Extension by zero outside the contact neighbourhood -/

/-- If `g(x) = 0`, `g'(x) = 0` and `|F| ≤ |g|`, then `F'(x) = 0`. -/
lemma hasDerivAt_zero_of_abs_le {F g : ℝ → ℝ} {x : ℝ} (hg : HasDerivAt g 0 x) (hgx : g x = 0)
    (hF : ∀ y, |F y| ≤ |g y|) : HasDerivAt F 0 x := by
  have hFx : F x = 0 := by
    have h := hF x
    rw [hgx, abs_zero] at h
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  rw [hasDerivAt_iff_isLittleO] at hg ⊢
  refine (Asymptotics.isBigO_of_le _ fun y => ?_).trans_isLittleO hg
  simp only [hFx, hgx, sub_zero, smul_zero, Real.norm_eq_abs]
  exact hF y

/-- `g` on `[-β, β]`, extended by zero. -/
def arcCut (g : ℝ → ℝ) (β θ : ℝ) : ℝ := if |θ| ≤ β then g θ else 0

lemma arcCut_eq_zero {g : ℝ → ℝ} {β θ : ℝ} (hβ : 0 ≤ β) (h1 : g β = 0) (h2 : g (-β) = 0)
    (h : β ≤ |θ|) : arcCut g β θ = 0 := by
  unfold arcCut
  split_ifs with h'
  · rcases (abs_eq hβ).mp (le_antisymm h' h) with e | e
    · rw [e]; exact h1
    · rw [e]; exact h2
  · rfl

/-- If `g` and `g'` vanish at `±β`, the extension by zero of `g` is differentiable, with
derivative the extension by zero of `g'`. -/
lemma hasDerivAt_arcCut {g g' : ℝ → ℝ} {β : ℝ} (hβ : 0 < β) (hg : ∀ θ, HasDerivAt g (g' θ) θ)
    (h1 : g β = 0) (h2 : g (-β) = 0) (h3 : g' β = 0) (h4 : g' (-β) = 0) (θ : ℝ) :
    HasDerivAt (arcCut g β) (arcCut g' β θ) θ := by
  have hdom : ∀ y, |arcCut g β y| ≤ |g y| := fun y => by
    unfold arcCut
    split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
  rcases lt_trichotomy |θ| β with h | h | h
  · have he : arcCut g β =ᶠ[𝓝 θ] g := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds h] with x hx
      exact if_pos (le_of_lt hx)
    rw [show arcCut g' β θ = g' θ from if_pos h.le]
    exact (hg θ).congr_of_eventuallyEq he
  · have hv : g' θ = 0 ∧ g θ = 0 := by
      rcases (abs_eq hβ.le).mp h with e | e
      · rw [e]; exact ⟨h3, h1⟩
      · rw [e]; exact ⟨h4, h2⟩
    have hgθ := hg θ
    rw [hv.1] at hgθ
    rw [show arcCut g' β θ = 0 from (if_pos h.le).trans hv.1]
    exact hasDerivAt_zero_of_abs_le hgθ hv.2 hdom
  · have he : arcCut g β =ᶠ[𝓝 θ] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds h] with x hx
      exact if_neg (not_le.mpr hx)
    rw [show arcCut g' β θ = 0 from if_neg (not_le.mpr h)]
    exact (hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq he

lemma continuous_arcCut {g : ℝ → ℝ} {β : ℝ} (hβ : 0 ≤ β) (hg : Continuous g) (h1 : g β = 0)
    (h2 : g (-β) = 0) : Continuous (arcCut g β) := by
  show Continuous fun θ => if |θ| ≤ β then g θ else 0
  refine Continuous.if_le hg continuous_const continuous_abs continuous_const fun x hx => ?_
  rcases (abs_eq hβ).mp hx with e | e
  · rw [e]; exact h1
  · rw [e]; exact h2

/-! ## Periodization -/

/-- The `2π`-periodic function equal to `F` on `[-π, π)`. -/
def circleLift (F : ℝ → ℝ) (θ : ℝ) : ℝ := F (θ - (⌊(θ + π) / (2 * π)⌋ : ℤ) * (2 * π))

/-- The representative of `θ` modulo `2π` lies in `[-π, π)`. -/
lemma circleRep_mem (θ : ℝ) : θ - (⌊(θ + π) / (2 * π)⌋ : ℤ) * (2 * π) ∈ Ico (-π) π := by
  have hπ := Real.pi_pos
  have h1 := Int.floor_le ((θ + π) / (2 * π))
  have h2 := Int.lt_floor_add_one ((θ + π) / (2 * π))
  rw [le_div_iff₀ (by positivity)] at h1
  rw [div_lt_iff₀ (by positivity)] at h2
  constructor <;> linarith

lemma circleLift_periodic (F : ℝ → ℝ) : Function.Periodic (circleLift F) (2 * π) := by
  intro θ
  have hπ := Real.pi_pos
  have e : (θ + 2 * π + π) / (2 * π) = (θ + π) / (2 * π) + 1 := by
    rw [div_add_one (by positivity)]
    congr 1
    ring
  unfold circleLift
  rw [e, Int.floor_add_one]
  congr 1
  push_cast
  ring

/-- Near every point, the periodization of a function vanishing outside `[-β, β]`, `β < π/2`, is
a fixed translate of that function. -/
lemma circleLift_eventuallyEq {F : ℝ → ℝ} {β : ℝ} (hβ : β < π / 2)
    (hF : ∀ y, β < |y| → F y = 0) (θ : ℝ) :
    circleLift F =ᶠ[𝓝 θ] fun x => F (x - (⌊(θ + π) / (2 * π)⌋ : ℤ) * (2 * π)) := by
  have hπ := Real.pi_pos
  filter_upwards [Metric.ball_mem_nhds θ (by positivity : (0 : ℝ) < π / 2)] with x hx
  rw [Metric.mem_ball, Real.dist_eq] at hx
  obtain ⟨hx1, hx2⟩ := abs_lt.mp hx
  have hy := circleRep_mem θ
  have hz := circleRep_mem x
  show F (x - (⌊(x + π) / (2 * π)⌋ : ℤ) * (2 * π)) = F (x - (⌊(θ + π) / (2 * π)⌋ : ℤ) * (2 * π))
  generalize ⌊(θ + π) / (2 * π)⌋ = k at hy ⊢
  generalize ⌊(x + π) / (2 * π)⌋ = k' at hz ⊢
  by_cases hkk : k' = k
  · rw [hkk]
  · have h1 : (1 : ℝ) ≤ |((k - k' : ℤ) : ℝ)| := by
      have h : (1 : ℤ) ≤ |k - k'| := Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hkk))
      exact_mod_cast h
    push_cast at h1
    have key : β < |x - (k' : ℝ) * (2 * π)| ∧ β < |x - (k : ℝ) * (2 * π)| := by
      rcases le_abs.mp h1 with hd | hd
      · have h2 := mul_le_mul_of_nonneg_right hd (by positivity : (0 : ℝ) ≤ 2 * π)
        exact ⟨lt_abs.mpr (Or.inl (by linarith [hy.1, hy.2, hz.1, hz.2])),
          lt_abs.mpr (Or.inr (by linarith [hy.1, hy.2, hz.1, hz.2]))⟩
      · have h2 := mul_le_mul_of_nonneg_right hd (by positivity : (0 : ℝ) ≤ 2 * π)
        exact ⟨lt_abs.mpr (Or.inr (by linarith [hy.1, hy.2, hz.1, hz.2])),
          lt_abs.mpr (Or.inl (by linarith [hy.1, hy.2, hz.1, hz.2]))⟩
    rw [hF _ key.1, hF _ key.2]

lemma hasDerivAt_circleLift {F F' : ℝ → ℝ} {β : ℝ} (hβ : β < π / 2)
    (hF0 : ∀ y, β < |y| → F y = 0) (hF : ∀ y, HasDerivAt F (F' y) y) (θ : ℝ) :
    HasDerivAt (circleLift F) (circleLift F' θ) θ := by
  have h := (hF (θ - (⌊(θ + π) / (2 * π)⌋ : ℤ) * (2 * π))).comp_sub_const θ
    ((⌊(θ + π) / (2 * π)⌋ : ℤ) * (2 * π))
  exact h.congr_of_eventuallyEq (circleLift_eventuallyEq hβ hF0 θ)

lemma continuous_circleLift {F : ℝ → ℝ} {β : ℝ} (hβ : β < π / 2)
    (hF0 : ∀ y, β < |y| → F y = 0) (hF : Continuous F) : Continuous (circleLift F) := by
  refine continuous_iff_continuousAt.mpr fun θ => ?_
  have h : ContinuousAt (fun x => F (x - (⌊(θ + π) / (2 * π)⌋ : ℤ) * (2 * π))) θ :=
    (hF.comp (continuous_id.sub continuous_const)).continuousAt
  exact h.congr (circleLift_eventuallyEq hβ hF0 θ).symm

/-! ## The periodic potential of a locally even profile (Section 4.5) -/

/-- The periodic potential `μ`: `∫_{-β}^θ sin(θ - y) ρ(y) dy` on the contact neighbourhood
`[-β, β]` (mod `2π`), `ρ = A cos - f`, and `0` elsewhere. -/
def evenPotential (f : ℝ → ℝ) (β : ℝ) : ℝ → ℝ :=
  circleLift (arcCut (arcPotential (evenResidual f β) β) β)

/-- Its derivative `μ'`. -/
def evenPotentialDeriv (f : ℝ → ℝ) (β : ℝ) : ℝ → ℝ :=
  circleLift (arcCut (arcPotentialDeriv (evenResidual f β) β) β)

/-- Its second derivative `μ'' = ρ - μ` on the contact neighbourhood, `0` elsewhere. -/
def evenPotentialDeriv2 (f : ℝ → ℝ) (β : ℝ) : ℝ → ℝ :=
  circleLift (arcCut (fun θ => evenResidual f β θ - arcPotential (evenResidual f β) β θ) β)

/-- `μ(θ)` is the arc potential at the representative of `θ` in `[-π, π)` on the contact
neighbourhood `cos β ≤ cos θ`, and `0` elsewhere. -/
lemma evenPotential_eq (f : ℝ → ℝ) {β : ℝ} (hβ0 : 0 < β) (hβ : β < π / 2) (θ : ℝ) :
    evenPotential f β θ = if Real.cos β ≤ Real.cos θ then
      arcPotential (evenResidual f β) β (θ - (⌊(θ + π) / (2 * π)⌋ : ℤ) * (2 * π)) else 0 := by
  have hy := circleRep_mem θ
  have hc := cos_le_cos_iff_abs_le hβ0.le (by linarith [Real.pi_pos]) ⟨hy.1, hy.2.le⟩
  rw [Real.cos_sub_int_mul_two_pi] at hc
  show arcCut _ β _ = _
  unfold arcCut
  by_cases h : Real.cos β ≤ Real.cos θ
  · rw [if_pos h, if_pos (hc.mp h)]
  · rw [if_neg h, if_neg fun h' => h (hc.mpr h')]

/-- The residual of the reference vanishes at the junctions `±β`. -/
lemma evenResidual_junction {f : ℝ → ℝ} {β : ℝ} (hβ0 : 0 < β) (hβ : β < π / 2)
    (heven : ∀ θ, f (-θ) = f θ) : evenResidual f β β = 0 ∧ evenResidual f β (-β) = 0 := by
  have hc : Real.cos β ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hβ⟩).ne'
  unfold evenResidual
  rw [Real.cos_neg, heven, div_mul_cancel₀ _ hc, sub_self]
  exact ⟨rfl, rfl⟩

/-- On `[-π, π]`, `h* - f` is the residual `ρ` on `[-β, β]` and `0` elsewhere. -/
lemma sineRepl_sub_eq_arcCut {f : ℝ → ℝ} {β y : ℝ} (hβ0 : 0 < β) (hβ : β < π / 2)
    (heven : ∀ θ, f (-θ) = f θ) (hy : y ∈ Icc (-π) π) :
    sineRepl f β y - f y = arcCut (evenResidual f β) β y := by
  unfold arcCut
  by_cases h : |y| ≤ β
  · rw [if_pos h, sineRepl_even_of_abs_le f heven hβ0 hβ h]
    rfl
  · rw [if_neg h, sineRepl_of_le_abs f hβ0 hβ hy (le_of_lt (not_le.mp h)), sub_self]

/-- **The periodic potential of a locally even profile** (Section 4.5).  Let `f` be continuous,
`2π`-periodic and even, `0 < β < π/2`, and assume the residual balance `∫_0^β ρ cos θ dθ = 0` and
a single sign change of `ρ = A cos - f` on `[0, β]`.  Then `μ = evenPotential f β` is
`2π`-periodic, nonnegative and twice differentiable with continuous `μ''`, it solves
`Lμ = μ'' + μ = h* - f` with `h* = sineRepl f β`, and `∫_T μ d(Lh*) = ∫_T (μ'' + μ) h* dθ = 0`. -/
theorem evenPotential_properties {f : ℝ → ℝ} {β θ₁ : ℝ} (hβ0 : 0 < β) (hβ : β < π / 2)
    (hf : Continuous f) (hper : Function.Periodic f (2 * π)) (heven : ∀ θ, f (-θ) = f θ)
    (hbal : ∫ θ in (0 : ℝ)..β, evenResidual f β θ * Real.cos θ = 0)
    (hneg : ∀ θ ∈ Icc 0 θ₁, evenResidual f β θ ≤ 0)
    (hpos : ∀ θ ∈ Icc θ₁ β, 0 ≤ evenResidual f β θ) :
    Function.Periodic (evenPotential f β) (2 * π) ∧
    (∀ θ, 0 ≤ evenPotential f β θ) ∧
    (∀ θ, HasDerivAt (evenPotential f β) (evenPotentialDeriv f β θ) θ) ∧
    (∀ θ, HasDerivAt (evenPotentialDeriv f β) (evenPotentialDeriv2 f β θ) θ) ∧
    Continuous (evenPotentialDeriv2 f β) ∧
    (∀ θ, evenPotentialDeriv2 f β θ + evenPotential f β θ = sineRepl f β θ - f θ) ∧
    ∫ θ in (-π)..π, (evenPotentialDeriv2 f β θ + evenPotential f β θ) * sineRepl f β θ = 0 := by
  have hπ := Real.pi_pos
  obtain ⟨hd1, hd2, a1, a2, a3, a4, hnn⟩ :=
    even_profile_potential hβ0 hβ hf heven hbal hneg hpos
  obtain ⟨r1, r2⟩ := evenResidual_junction hβ0 hβ heven
  have hρ : Continuous (evenResidual f β) := by
    show Continuous fun θ => f β / Real.cos β * Real.cos θ - f θ
    fun_prop
  have hμc : Continuous (arcPotential (evenResidual f β) β) :=
    continuous_iff_continuousAt.mpr fun x => (hd1 x).continuousAt
  have g1 : (fun θ => evenResidual f β θ - arcPotential (evenResidual f β) β θ) β = 0 := by
    show evenResidual f β β - arcPotential (evenResidual f β) β β = 0
    rw [r1, a3, sub_self]
  have g2 : (fun θ => evenResidual f β θ - arcPotential (evenResidual f β) β θ) (-β) = 0 := by
    show evenResidual f β (-β) - arcPotential (evenResidual f β) β (-β) = 0
    rw [r2, a1, sub_self]
  have hzero : ∀ (g : ℝ → ℝ) (y : ℝ), β < |y| → arcCut g β y = 0 :=
    fun g y hy => if_neg (not_le.mpr hy)
  -- `Lμ = h* - f` (ii)
  have hL : ∀ θ, evenPotentialDeriv2 f β θ + evenPotential f β θ = sineRepl f β θ - f θ := by
    intro θ
    have hy := circleRep_mem θ
    have e1 : sineRepl f β (θ - (⌊(θ + π) / (2 * π)⌋ : ℤ) * (2 * π)) = sineRepl f β θ := by
      simp only [sineRepl, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi,
        hper.sub_int_mul_eq]
    have e2 := sineRepl_sub_eq_arcCut hβ0 hβ heven ⟨hy.1, hy.2.le⟩
    rw [e1, hper.sub_int_mul_eq] at e2
    rw [e2]
    unfold evenPotentialDeriv2 evenPotential circleLift arcCut
    split_ifs <;> ring
  refine ⟨circleLift_periodic _, ?_, ?_, ?_, ?_, hL, ?_⟩
  · intro θ
    show 0 ≤ arcCut _ β _
    unfold arcCut
    split_ifs with h
    · exact hnn _ (abs_le.mp h)
    · exact le_rfl
  · exact hasDerivAt_circleLift hβ (hzero _) (hasDerivAt_arcCut hβ0 hd1 a3 a1 a4 a2)
  · exact hasDerivAt_circleLift hβ (hzero _)
      (hasDerivAt_arcCut (g' := fun θ => evenResidual f β θ - arcPotential (evenResidual f β) β θ)
        hβ0 hd2 a4 a2 g1 g2)
  · exact continuous_circleLift hβ (hzero _) (continuous_arcCut hβ0.le (hρ.sub hμc) g1 g2)
  · -- `∫_T μ d(Lh*) = A ∫_{-β}^β ρ cos = 0` (iii)
    have hKc : Continuous fun θ =>
        arcCut (evenResidual f β) β θ * (f β / Real.cos β * Real.cos θ) :=
      (continuous_arcCut hβ0.le hρ r1 r2).mul (by fun_prop)
    have i : ∀ u v, IntervalIntegrable (fun θ =>
        arcCut (evenResidual f β) β θ * (f β / Real.cos β * Real.cos θ)) volume u v :=
      fun u v => hKc.intervalIntegrable u v
    have e0 : ∫ θ in (-π)..π, (evenPotentialDeriv2 f β θ + evenPotential f β θ) * sineRepl f β θ
        = ∫ θ in (-π)..π,
          arcCut (evenResidual f β) β θ * (f β / Real.cos β * Real.cos θ) := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [uIcc_of_le (by linarith)] at hθ
      show (evenPotentialDeriv2 f β θ + evenPotential f β θ) * sineRepl f β θ
        = arcCut (evenResidual f β) β θ * (f β / Real.cos β * Real.cos θ)
      rw [hL, sineRepl_sub_eq_arcCut hβ0 hβ heven hθ]
      by_cases h : |θ| ≤ β
      · rw [sineRepl_even_of_abs_le f heven hβ0 hβ h]
      · rw [show arcCut (evenResidual f β) β θ = 0 from if_neg h, zero_mul, zero_mul]
    have z1 : ∫ θ in (-π)..(-β),
        arcCut (evenResidual f β) β θ * (f β / Real.cos β * Real.cos θ) = 0 := by
      have e : ∫ θ in (-π)..(-β),
          arcCut (evenResidual f β) β θ * (f β / Real.cos β * Real.cos θ)
          = ∫ _θ in (-π)..(-β), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        rw [uIcc_of_le (by linarith)] at hθ
        show arcCut (evenResidual f β) β θ * (f β / Real.cos β * Real.cos θ) = 0
        rw [arcCut_eq_zero hβ0.le r1 r2 (le_abs.mpr (Or.inr (by linarith [hθ.2]))), zero_mul]
      rw [e, intervalIntegral.integral_zero]
    have z3 : ∫ θ in β..π,
        arcCut (evenResidual f β) β θ * (f β / Real.cos β * Real.cos θ) = 0 := by
      have e : ∫ θ in β..π,
          arcCut (evenResidual f β) β θ * (f β / Real.cos β * Real.cos θ)
          = ∫ _θ in β..π, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        rw [uIcc_of_le (by linarith)] at hθ
        show arcCut (evenResidual f β) β θ * (f β / Real.cos β * Real.cos θ) = 0
        rw [arcCut_eq_zero hβ0.le r1 r2 (le_abs.mpr (Or.inl hθ.1)), zero_mul]
      rw [e, intervalIntegral.integral_zero]
    have hgc : Continuous fun θ => evenResidual f β θ * Real.cos θ := by fun_prop
    have hge : ∀ y, (fun θ => evenResidual f β θ * Real.cos θ) (-y)
        = (fun θ => evenResidual f β θ * Real.cos θ) y := fun y => by
      show evenResidual f β (-y) * Real.cos (-y) = evenResidual f β y * Real.cos y
      unfold evenResidual
      rw [Real.cos_neg, heven]
    have hsym := integral_neg_of_even (g := fun θ => evenResidual f β θ * Real.cos θ) hge 0 β
    rw [neg_zero] at hsym
    have z2 : ∫ θ in (-β)..β,
        arcCut (evenResidual f β) β θ * (f β / Real.cos β * Real.cos θ) = 0 := by
      have e : ∫ θ in (-β)..β,
          arcCut (evenResidual f β) β θ * (f β / Real.cos β * Real.cos θ)
          = ∫ θ in (-β)..β, f β / Real.cos β * (evenResidual f β θ * Real.cos θ) := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        rw [uIcc_of_le (by linarith)] at hθ
        show arcCut (evenResidual f β) β θ * (f β / Real.cos β * Real.cos θ)
          = f β / Real.cos β * (evenResidual f β θ * Real.cos θ)
        rw [show arcCut (evenResidual f β) β θ = evenResidual f β θ from
          if_pos (abs_le.mpr hθ)]
        ring
      rw [e, intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add_adjacent_intervals (hgc.intervalIntegrable (-β) 0)
          (hgc.intervalIntegrable 0 β), hsym, hbal]
      ring
    rw [e0, ← intervalIntegral.integral_add_adjacent_intervals (i (-π) (-β)) (i (-β) π),
      ← intervalIntegral.integral_add_adjacent_intervals (i (-β) β) (i β π), z1, z2, z3]
    ring

/-- **Potential witness for a locally even profile** (Section 4.5).  If moreover the reference
`h* = sineRepl f β` is feasible, `h* ∈ H`, then for every `h ∈ H`,
`∫_T (h* - f)(h - h*) dθ = ∫_T μ d(Lh) ≥ 0`, and `h*` minimizes the continuous squared loss. -/
theorem even_profile_witness {f : ℝ → ℝ} {β θ₁ : ℝ} (hβ0 : 0 < β) (hβ : β < π / 2)
    (hf : Continuous f) (hper : Function.Periodic f (2 * π)) (heven : ∀ θ, f (-θ) = f θ)
    (hbal : ∫ θ in (0 : ℝ)..β, evenResidual f β θ * Real.cos θ = 0)
    (hneg : ∀ θ ∈ Icc 0 θ₁, evenResidual f β θ ≤ 0)
    (hpos : ∀ θ ∈ Icc θ₁ β, 0 ≤ evenResidual f β θ)
    (hfeas : sineRepl f β ∈ supportClass) {h : ℝ → ℝ} (hh : h ∈ supportClass) :
    0 ≤ ∫ θ in (-π)..π, (sineRepl f β θ - f θ) * (h θ - sineRepl f β θ) ∧
    ∫ θ in (-π)..π, (sineRepl f β θ - f θ) ^ 2 ≤ ∫ θ in (-π)..π, (h θ - f θ) ^ 2 := by
  obtain ⟨hp, hμ, hd, hd2, hc2, hL, hcomp⟩ :=
    evenPotential_properties hβ0 hβ hf hper heven hbal hneg hpos
  exact potential_witness hfeas hd hd2 hc2 hp hμ hL hcomp hh

/-- **Optimality of the reference of a locally even profile** (Section 4.5): under residual
balance, a single sign change and feasibility, `h* = sineRepl f β` minimizes the continuous
squared loss over `H`. -/
theorem even_profile_optimal {f : ℝ → ℝ} {β θ₁ : ℝ} (hβ0 : 0 < β) (hβ : β < π / 2)
    (hf : Continuous f) (hper : Function.Periodic f (2 * π)) (heven : ∀ θ, f (-θ) = f θ)
    (hbal : ∫ θ in (0 : ℝ)..β, evenResidual f β θ * Real.cos θ = 0)
    (hneg : ∀ θ ∈ Icc 0 θ₁, evenResidual f β θ ≤ 0)
    (hpos : ∀ θ ∈ Icc θ₁ β, 0 ≤ evenResidual f β θ)
    (hfeas : sineRepl f β ∈ supportClass) {h : ℝ → ℝ} (hh : h ∈ supportClass) :
    ∫ θ in (-π)..π, (sineRepl f β θ - f θ) ^ 2 ≤ ∫ θ in (-π)..π, (h θ - f θ) ^ 2 :=
  (even_profile_witness hβ0 hβ hf hper heven hbal hneg hpos hfeas hh).2

/-! ## Several contact neighbourhoods (Section 4.5) -/

/-- **Potential witness for several locally even contacts** (Section 4.5).  Let `f` be
continuous and `2π`-periodic, and let the arcs `[c_j - β_j, c_j + β_j]`, `0 < β_j < π/2`, be
pairwise disjoint on the circle.  Assume that `f` is even about each centre `c_j`, and that each
local residual `ρ_j(x) = A_j cos x - f(c_j + x)`, `A_j = f(c_j + β_j)/cos β_j`, satisfies the
residual balance `∫_0^{β_j} ρ_j cos = 0` and has a single sign change on `[0, β_j]`.  If the
reference `h* = multiRepl f c β` is feasible, then the sum `μ` of the translated arc potentials
shows it: for every `h ∈ H`, `∫_T (h* - f)(h - h*) dθ = ∫_T μ d(Lh) ≥ 0`, and `h*` minimizes
the continuous squared loss. -/
theorem multi_even_profile_witness {f : ℝ → ℝ} {n : ℕ} {c β θ₁ : Fin n → ℝ}
    (hβ0 : ∀ j, 0 < β j) (hβ1 : ∀ j, β j < π / 2)
    (hsep : ∀ i j, i < j → c i + β i < c j - β j)
    (hwrap : ∀ i j, c j + β j < c i - β i + 2 * π)
    (hf : Continuous f) (hper : Function.Periodic f (2 * π))
    (heven : ∀ j x, f (c j + x) = f (c j - x))
    (hbal : ∀ j, ∫ θ in (0 : ℝ)..β j,
      evenResidual (fun φ => f (φ + c j)) (β j) θ * Real.cos θ = 0)
    (hneg : ∀ j, ∀ θ ∈ Icc 0 (θ₁ j), evenResidual (fun φ => f (φ + c j)) (β j) θ ≤ 0)
    (hpos : ∀ j, ∀ θ ∈ Icc (θ₁ j) (β j), 0 ≤ evenResidual (fun φ => f (φ + c j)) (β j) θ)
    (hfeas : multiRepl f c β ∈ supportClass) {h : ℝ → ℝ} (hh : h ∈ supportClass) :
    0 ≤ ∫ θ in (-π)..π, (multiRepl f c β θ - f θ) * (h θ - multiRepl f c β θ) ∧
    ∫ θ in (-π)..π, (multiRepl f c β θ - f θ) ^ 2 ≤ ∫ θ in (-π)..π, (h θ - f θ) ^ 2 := by
  have hgc : ∀ j, Continuous fun φ => f (φ + c j) := fun j => by fun_prop
  have hgp : ∀ j, Function.Periodic (fun φ => f (φ + c j)) (2 * π) := fun j φ => by
    show f (φ + 2 * π + c j) = f (φ + c j)
    rw [show φ + 2 * π + c j = φ + c j + 2 * π by ring, hper]
  have hge : ∀ j φ, (fun φ => f (φ + c j)) (-φ) = (fun φ => f (φ + c j)) φ := fun j φ => by
    show f (-φ + c j) = f (φ + c j)
    rw [show -φ + c j = c j - φ by ring, ← heven, add_comm]
  have P := fun j =>
    evenPotential_properties (hβ0 j) (hβ1 j) (hgc j) (hgp j) (hge j) (hbal j) (hneg j) (hpos j)
  -- the potential is the sum of the translated arc potentials
  have hd : ∀ θ, HasDerivAt
      (fun θ => ∑ j, evenPotential (fun φ => f (φ + c j)) (β j) (θ - c j))
      (∑ j, evenPotentialDeriv (fun φ => f (φ + c j)) (β j) (θ - c j)) θ := fun θ =>
    HasDerivAt.fun_sum fun j _ => ((P j).2.2.1 (θ - c j)).comp_sub_const θ (c j)
  have hd2 : ∀ θ, HasDerivAt
      (fun θ => ∑ j, evenPotentialDeriv (fun φ => f (φ + c j)) (β j) (θ - c j))
      (∑ j, evenPotentialDeriv2 (fun φ => f (φ + c j)) (β j) (θ - c j)) θ := fun θ =>
    HasDerivAt.fun_sum fun j _ => ((P j).2.2.2.1 (θ - c j)).comp_sub_const θ (c j)
  have hc2 : Continuous fun θ =>
      ∑ j, evenPotentialDeriv2 (fun φ => f (φ + c j)) (β j) (θ - c j) :=
    continuous_finsetSum _ fun j _ =>
      (P j).2.2.2.2.1.comp (continuous_id.sub continuous_const)
  have hμp : Function.Periodic
      (fun θ => ∑ j, evenPotential (fun φ => f (φ + c j)) (β j) (θ - c j)) (2 * π) := by
    intro θ
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show θ + 2 * π - c j = θ - c j + 2 * π by ring, (P j).1]
  have hμ : ∀ θ, 0 ≤ ∑ j, evenPotential (fun φ => f (φ + c j)) (β j) (θ - c j) := fun θ =>
    Finset.sum_nonneg fun j _ => (P j).2.1 _
  -- `Lμ = h* - f`
  have hL : ∀ θ, (∑ j, evenPotentialDeriv2 (fun φ => f (φ + c j)) (β j) (θ - c j))
      + (∑ j, evenPotential (fun φ => f (φ + c j)) (β j) (θ - c j))
      = multiRepl f c β θ - f θ := by
    intro θ
    unfold multiRepl
    rw [← Finset.sum_add_distrib, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(P j).2.2.2.2.2.1]
    simp only [sineReplAt, sub_add_cancel]
  -- `∫_T μ d(Lh*) = 0`: each arc contributes its own balance
  have hcomp : ∫ θ in (-π)..π,
      ((∑ j, evenPotentialDeriv2 (fun φ => f (φ + c j)) (β j) (θ - c j))
        + (∑ j, evenPotential (fun φ => f (φ + c j)) (β j) (θ - c j)))
        * multiRepl f c β θ = 0 := by
    have hDc : ∀ j, Continuous fun φ =>
        (evenPotentialDeriv2 (fun φ => f (φ + c j)) (β j) φ
          + evenPotential (fun φ => f (φ + c j)) (β j) φ)
          * (f (β j + c j) / Real.cos (β j) * Real.cos φ) := fun j =>
      ((P j).2.2.2.2.1.add
        (continuous_iff_continuousAt.mpr fun x => ((P j).2.2.1 x).continuousAt)).mul
        (by fun_prop)
    have hDp : ∀ j, Function.Periodic (fun φ =>
        (evenPotentialDeriv2 (fun φ => f (φ + c j)) (β j) φ
          + evenPotential (fun φ => f (φ + c j)) (β j) φ)
          * (f (β j + c j) / Real.cos (β j) * Real.cos φ)) (2 * π) := fun j φ => by
      show (evenPotentialDeriv2 (fun φ => f (φ + c j)) (β j) (φ + 2 * π)
          + evenPotential (fun φ => f (φ + c j)) (β j) (φ + 2 * π))
          * (f (β j + c j) / Real.cos (β j) * Real.cos (φ + 2 * π)) = _
      rw [(P j).1 φ, Real.cos_add_two_pi,
        show evenPotentialDeriv2 (fun φ => f (φ + c j)) (β j) (φ + 2 * π)
          = evenPotentialDeriv2 (fun φ => f (φ + c j)) (β j) φ from circleLift_periodic _ φ]
    -- on the `j`-th arc `h* = A_j cos(θ - c_j)`; off it the `j`-th term of `Lμ` vanishes
    have hA : ∀ j φ, (evenPotentialDeriv2 (fun φ => f (φ + c j)) (β j) φ
          + evenPotential (fun φ => f (φ + c j)) (β j) φ)
          * sineRepl (fun φ => f (φ + c j)) (β j) φ
        = (evenPotentialDeriv2 (fun φ => f (φ + c j)) (β j) φ
          + evenPotential (fun φ => f (φ + c j)) (β j) φ)
          * (f (β j + c j) / Real.cos (β j) * Real.cos φ) := by
      intro j φ
      by_cases hφ : Real.cos (β j) ≤ Real.cos φ
      · rw [sineRepl_even _ (hge j), if_pos hφ]
      · rw [(P j).2.2.2.2.2.1, sineRepl_even _ (hge j), if_neg hφ, sub_self, zero_mul, zero_mul]
    have hterm : ∀ j θ, (evenPotentialDeriv2 (fun φ => f (φ + c j)) (β j) (θ - c j)
          + evenPotential (fun φ => f (φ + c j)) (β j) (θ - c j)) * multiRepl f c β θ
        = (evenPotentialDeriv2 (fun φ => f (φ + c j)) (β j) (θ - c j)
          + evenPotential (fun φ => f (φ + c j)) (β j) (θ - c j))
          * (f (β j + c j) / Real.cos (β j) * Real.cos (θ - c j)) := by
      intro j θ
      by_cases hθ : Real.cos (β j) ≤ Real.cos (θ - c j)
      · rw [multiRepl_of_mem_arc hβ0 hβ1 hsep hwrap j hθ]
        exact hA j (θ - c j)
      · rw [(P j).2.2.2.2.2.1, sineRepl_even _ (hge j), if_neg hθ, sub_self, zero_mul,
          zero_mul]
    have hzero : ∀ j, ∫ θ in (-π)..π,
        (evenPotentialDeriv2 (fun φ => f (φ + c j)) (β j) (θ - c j)
          + evenPotential (fun φ => f (φ + c j)) (β j) (θ - c j))
          * (f (β j + c j) / Real.cos (β j) * Real.cos (θ - c j)) = 0 := by
      intro j
      have h1 := integral_shift_periodic_aux (hDp j) (-c j)
      simp only [← sub_eq_add_neg] at h1
      rw [h1, ← (P j).2.2.2.2.2.2]
      exact intervalIntegral.integral_congr fun φ _ => (hA j φ).symm
    have e : ∫ θ in (-π)..π,
        ((∑ j, evenPotentialDeriv2 (fun φ => f (φ + c j)) (β j) (θ - c j))
          + (∑ j, evenPotential (fun φ => f (φ + c j)) (β j) (θ - c j)))
          * multiRepl f c β θ
        = ∫ θ in (-π)..π, ∑ j,
          (evenPotentialDeriv2 (fun φ => f (φ + c j)) (β j) (θ - c j)
            + evenPotential (fun φ => f (φ + c j)) (β j) (θ - c j))
            * (f (β j + c j) / Real.cos (β j) * Real.cos (θ - c j)) := by
      apply intervalIntegral.integral_congr
      intro θ _
      show ((∑ j, evenPotentialDeriv2 (fun φ => f (φ + c j)) (β j) (θ - c j))
          + (∑ j, evenPotential (fun φ => f (φ + c j)) (β j) (θ - c j)))
          * multiRepl f c β θ = _
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => hterm j θ
    have hint : ∀ j ∈ (Finset.univ : Finset (Fin n)), IntervalIntegrable (fun θ =>
        (evenPotentialDeriv2 (fun φ => f (φ + c j)) (β j) (θ - c j)
          + evenPotential (fun φ => f (φ + c j)) (β j) (θ - c j))
          * (f (β j + c j) / Real.cos (β j) * Real.cos (θ - c j))) volume (-π) π := fun j _ =>
      ((hDc j).comp (continuous_id.sub continuous_const :
        Continuous fun θ : ℝ => θ - c j)).intervalIntegrable _ _
    rw [e, intervalIntegral.integral_finsetSum hint]
    exact Finset.sum_eq_zero fun j _ => hzero j
  exact potential_witness hfeas hd hd2 hc2 hμp hμ hL hcomp hh

/-- **Optimality of the reference for several locally even contacts** (Section 4.5). -/
theorem multi_even_profile_optimal {f : ℝ → ℝ} {n : ℕ} {c β θ₁ : Fin n → ℝ}
    (hβ0 : ∀ j, 0 < β j) (hβ1 : ∀ j, β j < π / 2)
    (hsep : ∀ i j, i < j → c i + β i < c j - β j)
    (hwrap : ∀ i j, c j + β j < c i - β i + 2 * π)
    (hf : Continuous f) (hper : Function.Periodic f (2 * π))
    (heven : ∀ j x, f (c j + x) = f (c j - x))
    (hbal : ∀ j, ∫ θ in (0 : ℝ)..β j,
      evenResidual (fun φ => f (φ + c j)) (β j) θ * Real.cos θ = 0)
    (hneg : ∀ j, ∀ θ ∈ Icc 0 (θ₁ j), evenResidual (fun φ => f (φ + c j)) (β j) θ ≤ 0)
    (hpos : ∀ j, ∀ θ ∈ Icc (θ₁ j) (β j), 0 ≤ evenResidual (fun φ => f (φ + c j)) (β j) θ)
    (hfeas : multiRepl f c β ∈ supportClass) {h : ℝ → ℝ} (hh : h ∈ supportClass) :
    ∫ θ in (-π)..π, (multiRepl f c β θ - f θ) ^ 2 ≤ ∫ θ in (-π)..π, (h θ - f θ) ^ 2 :=
  (multi_even_profile_witness hβ0 hβ1 hsep hwrap hf hper heven hbal hneg hpos hfeas hh).2

end

end PredictConvexFitLoss

#print axioms PredictConvexFitLoss.evenPotential_properties
#print axioms PredictConvexFitLoss.even_profile_witness
#print axioms PredictConvexFitLoss.even_profile_optimal
#print axioms PredictConvexFitLoss.multi_even_profile_witness
#print axioms PredictConvexFitLoss.multi_even_profile_optimal
