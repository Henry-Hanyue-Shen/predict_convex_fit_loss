/-
Piecewise-smooth members of the support class `H` (Section 3.1) and the sine replacement on
several disjoint arcs (remark after Theorem 2).

* `mem_supportClass_of_PW`: a nonnegative `2π`-periodic function that is piecewise `C²` with
  `w'' + w ≥ 0` on every piece and nonnegative derivative jumps at every breakpoint is a support
  function of a compact convex set containing the origin.
* `mem_supportClass_of_smooth`: the smooth case, `h ≥ 0` and `h'' + h ≥ 0` pointwise.
* `multiRepl_mem_supportClass`: the simultaneous sine replacement on finitely many disjoint arcs
  is in `H`.
-/
import PredictConvexFitLoss.SupportMembership
import PredictConvexFitLoss.MultiPatch

open Set
open scoped Real

namespace PredictConvexFitLoss

/-! ## Piecewise `C²` functions with upward kinks -/

/-- `PW s a b σa σb`: on `[a, b]` the function `s` is piecewise `C²`, each piece `w` satisfies
`w'' + w ≥ 0`, the derivative jumps upward at every breakpoint, the right slope at `a` is `σa`
and the left slope at `b` is `σb`. -/
inductive PW (s : ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ → Prop
  | single (w w' w'' : ℝ → ℝ) (a b σa σb : ℝ) (hab : a ≤ b)
      (hd : ∀ τ, HasDerivAt w (w' τ) τ) (hd2 : ∀ τ, HasDerivAt w' (w'' τ) τ)
      (hs : ∀ τ ∈ Set.Icc a b, s τ = w τ) (hq : ∀ τ ∈ Set.Icc a b, 0 ≤ w'' τ + w τ)
      (ha : σa = w' a) (hb : σb = w' b) : PW s a b σa σb
  | glue (a k b σa σk₁ σk₂ σb : ℝ) :
      PW s a k σa σk₁ → PW s k b σk₂ σb → σk₁ ≤ σk₂ → PW s a b σa σb

/-- `d/dτ [w τ cos (ψ - τ) + w' τ sin (ψ - τ)] = (w'' τ + w τ) sin (ψ - τ)`. -/
private lemma hasDerivAt_tangentValue {w w' w'' : ℝ → ℝ} (hd : ∀ τ, HasDerivAt w (w' τ) τ)
    (hd2 : ∀ τ, HasDerivAt w' (w'' τ) τ) (ψ τ : ℝ) :
    HasDerivAt (fun τ => w τ * Real.cos (ψ - τ) + w' τ * Real.sin (ψ - τ))
      ((w'' τ + w τ) * Real.sin (ψ - τ)) τ := by
  have h1 : HasDerivAt (fun τ : ℝ => ψ - τ) (-1) τ := by
    simpa using (hasDerivAt_id τ).const_sub ψ
  have hcos : HasDerivAt (fun τ : ℝ => Real.cos (ψ - τ)) (-Real.sin (ψ - τ) * -1) τ := h1.cos
  have hsin : HasDerivAt (fun τ : ℝ => Real.sin (ψ - τ)) (Real.cos (ψ - τ) * -1) τ := h1.sin
  have h : HasDerivAt (fun τ => w τ * Real.cos (ψ - τ) + w' τ * Real.sin (ψ - τ))
      ((w' τ * Real.cos (ψ - τ) + w τ * (-Real.sin (ψ - τ) * -1))
        + (w'' τ * Real.sin (ψ - τ) + w' τ * (Real.cos (ψ - τ) * -1))) τ :=
    ((hd τ).mul hcos).add ((hd2 τ).mul hsin)
  convert h using 1
  ring

namespace PW

variable {s : ℝ → ℝ} {a b σa σb : ℝ}

lemma le (h : PW s a b σa σb) : a ≤ b := by
  induction h with
  | single w w' w'' a b σa σb hab hd hd2 hs hq ha hb => exact hab
  | glue a k b σa σk₁ σk₂ σb h1 h2 hk ih1 ih2 => exact ih1.trans ih2

/-- Seen from `ψ ∈ [b, a + π]`, the value at `ψ` of the tangent sinusoid increases along
`[a, b]`. -/
lemma forward (h : PW s a b σa σb) : ∀ ψ, b ≤ ψ → ψ ≤ a + π →
    s a * Real.cos (ψ - a) + σa * Real.sin (ψ - a)
      ≤ s b * Real.cos (ψ - b) + σb * Real.sin (ψ - b) := by
  induction h with
  | single w w' w'' a b σa σb hab hd hd2 hs hq ha hb =>
    intro ψ h1 h2
    have hm : MonotoneOn (fun τ => w τ * Real.cos (ψ - τ) + w' τ * Real.sin (ψ - τ))
        (Set.Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
      · exact fun x _ => (hasDerivAt_tangentValue hd hd2 ψ x).continuousAt.continuousWithinAt
      · exact fun x _ =>
          (hasDerivAt_tangentValue hd hd2 ψ x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hasDerivAt_tangentValue hd hd2 ψ x).deriv]
        exact mul_nonneg (hq x ⟨hx.1.le, hx.2.le⟩)
          (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.2]) (by linarith [hx.1]))
    have key := hm (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
    rw [hs a (Set.left_mem_Icc.mpr hab), hs b (Set.right_mem_Icc.mpr hab), ha, hb]
    exact key
  | glue a k b σa σk₁ σk₂ σb h1 h2 hk ih1 ih2 =>
    intro ψ hb hπ
    have l1 := h1.le
    have l2 := h2.le
    have e1 := ih1 ψ (by linarith) hπ
    have e2 := ih2 ψ hb (by linarith)
    have hsin : 0 ≤ Real.sin (ψ - k) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_right hk hsin
    linarith

/-- Seen from `ψ ∈ [b - π, a]`, the value at `ψ` of the tangent sinusoid decreases along
`[a, b]`. -/
lemma backward (h : PW s a b σa σb) : ∀ ψ, ψ ≤ a → b ≤ ψ + π →
    s b * Real.cos (ψ - b) + σb * Real.sin (ψ - b)
      ≤ s a * Real.cos (ψ - a) + σa * Real.sin (ψ - a) := by
  induction h with
  | single w w' w'' a b σa σb hab hd hd2 hs hq ha hb =>
    intro ψ h1 h2
    have hm : AntitoneOn (fun τ => w τ * Real.cos (ψ - τ) + w' τ * Real.sin (ψ - τ))
        (Set.Icc a b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
      · exact fun x _ => (hasDerivAt_tangentValue hd hd2 ψ x).continuousAt.continuousWithinAt
      · exact fun x _ =>
          (hasDerivAt_tangentValue hd hd2 ψ x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hasDerivAt_tangentValue hd hd2 ψ x).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (hq x ⟨hx.1.le, hx.2.le⟩)
          (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hx.1]) (by linarith [hx.2]))
    have key := hm (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
    rw [hs a (Set.left_mem_Icc.mpr hab), hs b (Set.right_mem_Icc.mpr hab), ha, hb]
    exact key
  | glue a k b σa σk₁ σk₂ σb h1 h2 hk ih1 ih2 =>
    intro ψ ha hπ
    have l1 := h1.le
    have l2 := h2.le
    have e1 := ih1 ψ ha (by linarith)
    have e2 := ih2 ψ (by linarith) hπ
    have hsin : Real.sin (ψ - k) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    have := mul_le_mul_of_nonpos_right hk hsin
    linarith

/-- A piecewise description can be cut at any interior point; the cut is an upward kink. -/
lemma split (h : PW s a b σa σb) : ∀ c, a ≤ c → c ≤ b →
    ∃ σ₁ σ₂, σ₁ ≤ σ₂ ∧ PW s a c σa σ₁ ∧ PW s c b σ₂ σb := by
  induction h with
  | single w w' w'' a b σa σb hab hd hd2 hs hq ha hb =>
    intro c h1 h2
    exact ⟨w' c, w' c, le_rfl,
      PW.single w w' w'' a c σa (w' c) h1 hd hd2 (fun τ hτ => hs τ ⟨hτ.1, hτ.2.trans h2⟩)
        (fun τ hτ => hq τ ⟨hτ.1, hτ.2.trans h2⟩) ha rfl,
      PW.single w w' w'' c b (w' c) σb h2 hd hd2 (fun τ hτ => hs τ ⟨h1.trans hτ.1, hτ.2⟩)
        (fun τ hτ => hq τ ⟨h1.trans hτ.1, hτ.2⟩) rfl hb⟩
  | glue a k b σa σk₁ σk₂ σb h1 h2 hk ih1 ih2 =>
    intro c hc1 hc2
    rcases le_total c k with hck | hkc
    · obtain ⟨σ₁, σ₂, hσ, p1, p2⟩ := ih1 c hc1 hck
      exact ⟨σ₁, σ₂, hσ, p1, PW.glue _ _ _ _ _ _ _ p2 h2 hk⟩
    · obtain ⟨σ₁, σ₂, hσ, p1, p2⟩ := ih2 c hkc hc2
      exact ⟨σ₁, σ₂, hσ, PW.glue _ _ _ _ _ _ _ h1 p1 hk, p2⟩

/-- Tangent inequality: at every `c ∈ [a, b]` some tangent sinusoid lies below `s` on the part
of `[a, b]` within distance `π` of `c`. -/
lemma tangent (h : PW s a b σa σb) {c : ℝ} (hc1 : a ≤ c) (hc2 : c ≤ b) :
    ∃ σ, ∀ ψ, a ≤ ψ → ψ ≤ b → |ψ - c| ≤ π →
      s c * Real.cos (ψ - c) + σ * Real.sin (ψ - c) ≤ s ψ := by
  obtain ⟨σ₁, σ₂, hσ, p1, p2⟩ := h.split c hc1 hc2
  refine ⟨σ₂, fun ψ h1 h2 h3 => ?_⟩
  have h3' := abs_le.mp h3
  rcases le_total c ψ with hle | hle
  · obtain ⟨τ₁, τ₂, -, q1, -⟩ := p2.split ψ hle h2
    have key := q1.forward ψ le_rfl (by linarith)
    rw [sub_self, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero] at key
    exact key
  · obtain ⟨τ₁, τ₂, -, -, q2⟩ := p1.split ψ h1 hle
    have key := q2.backward ψ le_rfl (by linarith)
    rw [sub_self, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero] at key
    have hsin : Real.sin (ψ - c) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    have := mul_le_mul_of_nonpos_right hσ hsin
    linarith

/-- Translation by a period of `s`. -/
lemma shift (h : PW s a b σa σb) (t : ℝ) (ht : ∀ x, s (x + t) = s x) :
    PW s (a + t) (b + t) σa σb := by
  induction h with
  | single w w' w'' a b σa σb hab hd hd2 hs hq ha hb =>
    refine PW.single (fun τ => w (τ - t)) (fun τ => w' (τ - t)) (fun τ => w'' (τ - t))
      (a + t) (b + t) σa σb (by linarith) (fun τ => (hd (τ - t)).comp_sub_const τ t)
      (fun τ => (hd2 (τ - t)).comp_sub_const τ t) ?_ ?_ ?_ ?_
    · intro τ hτ
      have := hs (τ - t) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      show s τ = w (τ - t)
      rw [← this, ← ht (τ - t), sub_add_cancel]
    · intro τ hτ
      exact hq (τ - t) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    · show σa = w' (a + t - t)
      rw [add_sub_cancel_right]; exact ha
    · show σb = w' (b + t - t)
      rw [add_sub_cancel_right]; exact hb
  | glue a k b σa σk₁ σk₂ σb h1 h2 hk ih1 ih2 =>
    exact PW.glue _ _ _ _ _ _ _ ih1 ih2 hk

end PW

/-- **Piecewise-smooth support functions.**  A nonnegative `2π`-periodic function which, over one
period, is piecewise `C²` with `w'' + w ≥ 0` on each piece and nonnegative derivative jumps at
the breakpoints (including the one where the period closes up) belongs to the class `H`. -/
theorem mem_supportClass_of_PW {s : ℝ → ℝ} (hs0 : ∀ θ, 0 ≤ s θ)
    (hper : Function.Periodic s (2 * π)) {a σa σb : ℝ}
    (hPW : PW s a (a + 2 * π) σa σb) (hwrap : σb ≤ σa) : s ∈ supportClass := by
  have hpi := Real.pi_pos
  have hsper : ∀ (θ : ℝ) (k : ℤ), s (θ + k * (2 * π)) = s θ := fun θ k => hper.int_mul k θ
  have hm : ∀ x, s (x + -(2 * π)) = s x := by
    intro x
    have := hper (x + -(2 * π))
    rw [neg_add_cancel_right] at this
    exact this.symm
  have P0 := hPW.shift (-(2 * π)) hm
  have P2 := hPW.shift (2 * π) hper
  have e0 : a + 2 * π + -(2 * π) = a := by ring
  rw [e0] at P0
  -- three consecutive periods
  have P := PW.glue _ _ _ _ _ _ _ (PW.glue _ _ _ _ _ _ _ P0 hPW hwrap) P2 hwrap
  apply mem_supportClass_of_tangent hs0
  intro θ
  obtain ⟨k, hk⟩ := exists_rep a θ
  obtain ⟨σ, hσ⟩ := P.tangent (c := θ + k * (2 * π)) (by linarith [hk.1]) (by linarith [hk.2])
  refine ⟨σ, fun φ => ?_⟩
  obtain ⟨m, hm'⟩ := exists_rep (θ + k * (2 * π) - π) φ
  have h := hσ (φ + m * (2 * π)) (by linarith [hm'.1, hk.1]) (by linarith [hm'.2, hk.2])
    (by rw [abs_le]; constructor <;> linarith [hm'.1, hm'.2])
  have e : φ + (m : ℝ) * (2 * π) - (θ + (k : ℝ) * (2 * π))
      = (φ - θ) + ((m - k : ℤ) : ℝ) * (2 * π) := by push_cast; ring
  rw [hsper, hsper, e, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi] at h
  exact h

/-- The derivative of a `2π`-periodic differentiable function is `2π`-periodic. -/
private lemma deriv_periodic {g g' : ℝ → ℝ} (hper : Function.Periodic g (2 * π))
    (hd : ∀ θ, HasDerivAt g (g' θ) θ) (θ : ℝ) : g' (θ + 2 * π) = g' θ := by
  have h1 : HasDerivAt (fun x => g (x + 2 * π)) (g' (θ + 2 * π)) θ :=
    (hd (θ + 2 * π)).comp_add_const θ (2 * π)
  have h2 : (fun x => g (x + 2 * π)) = g := funext hper
  rw [h2] at h1
  exact h1.unique (hd θ)

/-- **Smooth support functions.**  A `2π`-periodic `C²` function with `h ≥ 0` and
`h'' + h ≥ 0` pointwise belongs to the class `H`. -/
theorem mem_supportClass_of_smooth {h h' h'' : ℝ → ℝ} (hper : Function.Periodic h (2 * π))
    (h0 : ∀ θ, 0 ≤ h θ) (hd : ∀ θ, HasDerivAt h (h' θ) θ) (hd2 : ∀ θ, HasDerivAt h' (h'' θ) θ)
    (hq : ∀ θ, 0 ≤ h'' θ + h θ) : h ∈ supportClass := by
  have P : PW h 0 (0 + 2 * π) (h' 0) (h' (0 + 2 * π)) :=
    PW.single h h' h'' 0 (0 + 2 * π) _ _ (by linarith [Real.pi_pos]) hd hd2 (fun _ _ => rfl)
      (fun τ _ => hq τ) rfl rfl
  exact mem_supportClass_of_PW h0 hper P (le_of_eq (deriv_periodic hper hd 0))

/-! ## Arcs modulo `2π` -/

/-- `cos β ≤ cos x` means that `x` is within `β` of a multiple of `2π`. -/
private lemma cos_le_arc {β x : ℝ} (hβ0 : 0 ≤ β) (hβπ : β ≤ π)
    (h : Real.cos β ≤ Real.cos x) : ∃ k : ℤ, |x + k * (2 * π)| ≤ β := by
  obtain ⟨k, hk⟩ := exists_rep (-π) x
  refine ⟨k, ?_⟩
  have hmem : x + k * (2 * π) ∈ Icc (-π) π := ⟨hk.1, by linarith [hk.2]⟩
  rw [← Real.cos_add_int_mul_two_pi x k] at h
  exact (cos_le_cos_iff_abs_le hβ0 hβπ hmem).mp h

private lemma cos_lt_arc {β x : ℝ} (hβ0 : 0 ≤ β) (hβπ : β ≤ π)
    (h : Real.cos β < Real.cos x) : ∃ k : ℤ, |x + k * (2 * π)| < β := by
  obtain ⟨k, hk⟩ := exists_rep (-π) x
  refine ⟨k, ?_⟩
  have hmem : x + k * (2 * π) ∈ Icc (-π) π := ⟨hk.1, by linarith [hk.2]⟩
  rw [← Real.cos_add_int_mul_two_pi x k, ← Real.cos_abs (x + k * (2 * π))] at h
  exact (Real.strictAntiOn_cos.lt_iff_gt ⟨hβ0, hβπ⟩ ⟨abs_nonneg _, abs_le.mpr hmem⟩).mp h

private lemma cos_arc_of_abs_le {β x : ℝ} (hβπ : β ≤ π) (h : |x| ≤ β) :
    Real.cos β ≤ Real.cos x := by
  have hx := abs_le.mp h
  exact (cos_le_cos_iff_abs_le ((abs_nonneg x).trans h) hβπ
    ⟨by linarith [hx.1], by linarith [hx.2]⟩).mpr h

private lemma int_eq_zero_of {k : ℤ} (h1 : -(2 * π) < (k : ℝ) * (2 * π))
    (h2 : (k : ℝ) * (2 * π) < 2 * π) : k = 0 := by
  have hpi := Real.pi_pos
  have a1 : (-1 : ℝ) < k := by
    by_contra hc
    push Not at hc
    nlinarith
  have a2 : (k : ℝ) < 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have b1 : (-1 : ℤ) < k := by exact_mod_cast a1
  have b2 : k < 1 := by exact_mod_cast a2
  omega

/-- The sinusoid with the paper's coefficients interpolates the end values. -/
private lemma interp_pm (p m : ℝ) {β : ℝ} (h0 : 0 < β) (h1 : β < π / 2) :
    (p + m) / (2 * Real.cos β) * Real.cos β + (p - m) / (2 * Real.sin β) * Real.sin β = p ∧
    (p + m) / (2 * Real.cos β) * Real.cos β - (p - m) / (2 * Real.sin β) * Real.sin β = m := by
  have hc : Real.cos β ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩).ne'
  have hs : Real.sin β ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])).ne'
  constructor
  · field_simp
    ring
  · field_simp
    ring

private lemma sineReplAt_of_mem {g : ℝ → ℝ} {c β θ : ℝ}
    (h : Real.cos β ≤ Real.cos (θ - c)) :
    sineReplAt g c β θ = (g (c + β) + g (c - β)) / (2 * Real.cos β) * Real.cos (θ - c)
      + (g (c + β) - g (c - β)) / (2 * Real.sin β) * Real.sin (θ - c) := by
  have e1 : β + c = c + β := add_comm _ _
  have e2 : -β + c = c - β := by ring
  unfold sineReplAt sineRepl
  rw [if_pos h]
  simp only [e1, e2]

private lemma sineReplAt_of_not_mem {g : ℝ → ℝ} {c β θ : ℝ}
    (h : ¬ Real.cos β ≤ Real.cos (θ - c)) : sineReplAt g c β θ = g θ := by
  unfold sineReplAt sineRepl
  rw [if_neg h]
  simp only [sub_add_cancel]

section MultiArc

variable {g : ℝ → ℝ} {n : ℕ} {c β : Fin n → ℝ}

/-- Separated arcs fitting in one period are pairwise disjoint modulo `2π`. -/
private lemma arcs_disjoint (hβ0 : ∀ j, 0 < β j) (hβ1 : ∀ j, β j < π / 2)
    (hsep : ∀ i j, i < j → c i + β i < c j - β j)
    (hwrap : ∀ i j, c j + β j < c i - β i + 2 * π) {θ : ℝ} {i j : Fin n}
    (hi : Real.cos (β i) ≤ Real.cos (θ - c i)) (hj : Real.cos (β j) ≤ Real.cos (θ - c j)) :
    i = j := by
  have hpi := Real.pi_pos
  have key : ∀ i j : Fin n, i < j → Real.cos (β i) ≤ Real.cos (θ - c i) →
      Real.cos (β j) ≤ Real.cos (θ - c j) → False := by
    intro i j hij hi hj
    obtain ⟨k, hk⟩ := cos_le_arc (hβ0 i).le (by linarith [hβ1 i]) hi
    obtain ⟨m, hm⟩ := cos_le_arc (hβ0 j).le (by linarith [hβ1 j]) hj
    rw [abs_le] at hk hm
    have s1 := hsep i j hij
    have s2 := hwrap i j
    have a1 : (0 : ℝ) < ((m - k : ℤ) : ℝ) * (2 * π) := by push_cast; linarith [hk.2, hm.1]
    have a2 : ((m - k : ℤ) : ℝ) * (2 * π) < 2 * π := by push_cast; linarith [hk.1, hm.2]
    have b1 : (0 : ℝ) < ((m - k : ℤ) : ℝ) := by
      by_contra hc
      push Not at hc
      nlinarith
    have b2 : ((m - k : ℤ) : ℝ) < 1 := by
      by_contra hc
      push Not at hc
      nlinarith
    have d1 : (0 : ℤ) < m - k := by exact_mod_cast b1
    have d2 : m - k < 1 := by exact_mod_cast b2
    omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact key i j h hi hj
  · exact key j i h hj hi

/-- On the `j`-th arc the multi-arc replacement is the `j`-th sine replacement. -/
lemma multiRepl_of_mem_arc (hβ0 : ∀ j, 0 < β j) (hβ1 : ∀ j, β j < π / 2)
    (hsep : ∀ i j, i < j → c i + β i < c j - β j)
    (hwrap : ∀ i j, c j + β j < c i - β i + 2 * π) {θ : ℝ} (j : Fin n)
    (hθ : Real.cos (β j) ≤ Real.cos (θ - c j)) :
    multiRepl g c β θ = sineReplAt g (c j) (β j) θ := by
  unfold multiRepl
  rw [Finset.sum_eq_single j]
  · ring
  · intro i _ hij
    have hni : ¬ Real.cos (β i) ≤ Real.cos (θ - c i) :=
      fun h => hij (arcs_disjoint hβ0 hβ1 hsep hwrap h hθ)
    rw [sineReplAt_of_not_mem hni, sub_self]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- Outside all arcs the multi-arc replacement is `g`. -/
lemma multiRepl_of_not_mem_arc {θ : ℝ}
    (hθ : ∀ j, ¬ Real.cos (β j) ≤ Real.cos (θ - c j)) : multiRepl g c β θ = g θ := by
  unfold multiRepl
  rw [Finset.sum_eq_zero, add_zero]
  intro i _
  rw [sineReplAt_of_not_mem (hθ i), sub_self]

lemma multiRepl_periodic (hper : Function.Periodic g (2 * π)) :
    Function.Periodic (multiRepl g c β) (2 * π) := by
  intro θ
  have key : ∀ j, sineReplAt g (c j) (β j) (θ + 2 * π) = sineReplAt g (c j) (β j) θ := by
    intro j
    unfold sineReplAt sineRepl
    have e : θ + 2 * π - c j = (θ - c j) + 2 * π := by ring
    have e2 : θ - c j + 2 * π + c j = (θ - c j + c j) + 2 * π := by ring
    rw [e]
    simp only [Real.cos_add_two_pi, Real.sin_add_two_pi, e2, hper (θ - c j + c j)]
  unfold multiRepl
  simp only [key, hper θ]

/-- **The multi-arc sine replacement is a support function.**  Let `g` be positive,
`2π`-periodic and `C²`, with `g'' + g ≥ 0` outside the open arcs `(c j - β j, c j + β j)`, which
are separated and fit in one period.  Replace `g` on each arc by the sinusoid interpolating it at
the arc ends; if the derivative jumps upward at every arc end, the result belongs to `H`. -/
theorem multiRepl_mem_supportClass {g g' g'' : ℝ → ℝ} {n : ℕ} (hn : 0 < n) {c β : Fin n → ℝ}
    (hper : Function.Periodic g (2 * π)) (hpos : ∀ θ, 0 < g θ)
    (hd : ∀ θ, HasDerivAt g (g' θ) θ) (hd2 : ∀ θ, HasDerivAt g' (g'' θ) θ)
    (hβ0 : ∀ j, 0 < β j) (hβ1 : ∀ j, β j < π / 2)
    (hsep : ∀ i j, i < j → c i + β i < c j - β j)
    (hwrap : ∀ i j, c j + β j < c i - β i + 2 * π)
    (hq : ∀ θ, (∀ j, Real.cos (θ - c j) ≤ Real.cos (β j)) → 0 ≤ g'' θ + g θ)
    (hR : ∀ j, -((g (c j + β j) + g (c j - β j)) / (2 * Real.cos (β j))) * Real.sin (β j)
          + (g (c j + β j) - g (c j - β j)) / (2 * Real.sin (β j)) * Real.cos (β j)
        ≤ g' (c j + β j))
    (hL : ∀ j, g' (c j - β j)
        ≤ (g (c j + β j) + g (c j - β j)) / (2 * Real.cos (β j)) * Real.sin (β j)
          + (g (c j + β j) - g (c j - β j)) / (2 * Real.sin (β j)) * Real.cos (β j)) :
    multiRepl g c β ∈ supportClass := by
  have hpi := Real.pi_pos
  -- coefficients of the sinusoids
  obtain ⟨A, hA⟩ : ∃ A : Fin n → ℝ,
      A = fun j => (g (c j + β j) + g (c j - β j)) / (2 * Real.cos (β j)) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin n → ℝ,
      B = fun j => (g (c j + β j) - g (c j - β j)) / (2 * Real.sin (β j)) := ⟨_, rfl⟩
  have hR' : ∀ j, -A j * Real.sin (β j) + B j * Real.cos (β j) ≤ g' (c j + β j) := by
    intro j; rw [hA, hB]; exact hR j
  have hL' : ∀ j, g' (c j - β j) ≤ A j * Real.sin (β j) + B j * Real.cos (β j) := by
    intro j; rw [hA, hB]; exact hL j
  have hIp : ∀ j, A j * Real.cos (β j) + B j * Real.sin (β j) = g (c j + β j) := by
    intro j; rw [hA, hB]; exact (interp_pm _ _ (hβ0 j) (hβ1 j)).1
  have hIm : ∀ j, A j * Real.cos (β j) - B j * Real.sin (β j) = g (c j - β j) := by
    intro j; rw [hA, hB]; exact (interp_pm _ _ (hβ0 j) (hβ1 j)).2
  have hβπ : ∀ j, β j ≤ π := fun j => by linarith [hβ1 j]
  have hper' : ∀ θ, g' (θ + 2 * π) = g' θ := deriv_periodic hper hd
  -- the replaced function
  obtain ⟨s, hs⟩ : ∃ s : ℝ → ℝ, s = multiRepl g c β := ⟨_, rfl⟩
  rw [← hs]
  have hsp : Function.Periodic s (2 * π) := by rw [hs]; exact multiRepl_periodic hper
  have hsA : ∀ θ j, Real.cos (β j) ≤ Real.cos (θ - c j) →
      s θ = A j * Real.cos (θ - c j) + B j * Real.sin (θ - c j) := by
    intro θ j h
    rw [hs, multiRepl_of_mem_arc hβ0 hβ1 hsep hwrap j h, sineReplAt_of_mem h, hA, hB]
  have hsg : ∀ θ, (∀ j, ¬ Real.cos (β j) ≤ Real.cos (θ - c j)) → s θ = g θ := by
    intro θ h; rw [hs]; exact multiRepl_of_not_mem_arc h
  -- nonnegativity
  have hs0 : ∀ θ, 0 ≤ s θ := by
    intro θ
    by_cases h : ∃ j, Real.cos (β j) ≤ Real.cos (θ - c j)
    · obtain ⟨j, hj⟩ := h
      rw [hsA θ j hj]
      obtain ⟨k, hk⟩ := cos_le_arc (hβ0 j).le (hβπ j) hj
      rw [abs_le] at hk
      have hneg := sinusoid_nonpos (a := -A j) (b := -B j) (θ := 0) (c := -β j) (e := β j)
        (φ := θ - c j + k * (2 * π))
        (by rw [sub_zero, Real.cos_neg, Real.sin_neg]; linarith [hpos (c j - β j), hIm j])
        (by rw [sub_zero]; linarith [hpos (c j + β j), hIp j]) hk.1 hk.2
        (by linarith [hβ1 j])
      rw [sub_zero, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi] at hneg
      linarith
    · push Not at h
      rw [hsg θ (fun j => not_le.mpr (h j))]
      exact (hpos θ).le
  -- the arcs in increasing order inside the period starting at the left end of the first arc
  have hmonoR : ∀ i j : Fin n, i ≤ j → c i + β i ≤ c j + β j := by
    intro i j hij
    rcases eq_or_lt_of_le hij with h | h
    · rw [h]
    · linarith [hsep i j h, hβ0 j]
  have hmonoL : ∀ i j : Fin n, i ≤ j → c i - β i ≤ c j - β j := by
    intro i j hij
    rcases eq_or_lt_of_le hij with h | h
    · rw [h]
    · linarith [hsep i j h, hβ0 i]
  have hlo : ∀ j : Fin n, c ⟨0, hn⟩ - β ⟨0, hn⟩ ≤ c j - β j :=
    fun j => hmonoL ⟨0, hn⟩ j (Fin.le_def.mpr (Nat.zero_le _))
  have hhi : ∀ j : Fin n, c j + β j < c ⟨0, hn⟩ - β ⟨0, hn⟩ + 2 * π := fun j => hwrap ⟨0, hn⟩ j
  -- off the open arcs, within the period: `s = g`
  have hG : ∀ τ, c ⟨0, hn⟩ - β ⟨0, hn⟩ ≤ τ → τ < c ⟨0, hn⟩ - β ⟨0, hn⟩ + 2 * π →
      (∀ i, τ ≤ c i - β i ∨ c i + β i ≤ τ) → s τ = g τ := by
    intro τ h1 h2 hside
    by_cases h : ∃ i, Real.cos (β i) ≤ Real.cos (τ - c i)
    · obtain ⟨i, hi⟩ := h
      obtain ⟨k, hk⟩ := cos_le_arc (hβ0 i).le (hβπ i) hi
      rw [abs_le] at hk
      have hk0 : k = 0 := int_eq_zero_of (by linarith [hk.1, hlo i]) (by linarith [hk.2, hhi i])
      rw [hk0] at hk
      simp only [Int.cast_zero, zero_mul, add_zero] at hk
      rw [hsA τ i hi]
      rcases hside i with h' | h'
      · have e : τ = c i - β i := by linarith [hk.1]
        have e2 : c i - β i - c i = -β i := by ring
        rw [e, e2, Real.cos_neg, Real.sin_neg]
        linarith [hIm i]
      · have e : τ = c i + β i := by linarith [hk.2]
        have e2 : c i + β i - c i = β i := by ring
        rw [e, e2]
        exact hIp i
    · push Not at h
      exact hsg τ (fun j => not_le.mpr (h j))
  have hG' : ∀ τ, c ⟨0, hn⟩ - β ⟨0, hn⟩ ≤ τ → τ ≤ c ⟨0, hn⟩ - β ⟨0, hn⟩ + 2 * π →
      (∀ i, τ ≤ c i - β i ∨ c i + β i ≤ τ) → s τ = g τ := by
    intro τ h1 h2 hside
    rcases eq_or_lt_of_le h2 with e | e
    · rw [e, hsp, hper]
      exact hG _ le_rfl (by linarith) (fun i => Or.inl (hlo i))
    · exact hG τ h1 e hside
  -- off the open arcs, within the period: `g'' + g ≥ 0`
  have hQ : ∀ τ, c ⟨0, hn⟩ - β ⟨0, hn⟩ ≤ τ → τ ≤ c ⟨0, hn⟩ - β ⟨0, hn⟩ + 2 * π →
      (∀ i, τ ≤ c i - β i ∨ c i + β i ≤ τ) → 0 ≤ g'' τ + g τ := by
    intro τ h1 h2 hside
    apply hq
    intro i
    by_contra hc
    rw [not_le] at hc
    obtain ⟨k, hk⟩ := cos_lt_arc (hβ0 i).le (hβπ i) hc
    rw [abs_lt] at hk
    have hk0 : k = 0 := int_eq_zero_of (by linarith [hk.1, hlo i]) (by linarith [hk.2, hhi i])
    rw [hk0] at hk
    simp only [Int.cast_zero, zero_mul, add_zero] at hk
    rcases hside i with h' | h' <;> linarith [hk.1, hk.2]
  -- `L k`: left end of arc `k`, and the end of the period for `k = n`
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ → ℝ, L = fun k =>
      if h : k < n then c ⟨k, h⟩ - β ⟨k, h⟩ else c ⟨0, hn⟩ - β ⟨0, hn⟩ + 2 * π := ⟨_, rfl⟩
  have hL1 : ∀ k (h : k < n), L k = c ⟨k, h⟩ - β ⟨k, h⟩ := by
    intro k h; rw [hLdef]; exact dif_pos h
  have hL2 : ∀ k, ¬ k < n → L k = c ⟨0, hn⟩ - β ⟨0, hn⟩ + 2 * π := by
    intro k h; rw [hLdef]; exact dif_neg h
  have hLhi : ∀ k, L k ≤ c ⟨0, hn⟩ - β ⟨0, hn⟩ + 2 * π := by
    intro k
    by_cases h : k < n
    · rw [hL1 k h]; linarith [hhi ⟨k, h⟩, hβ0 ⟨k, h⟩]
    · rw [hL2 k h]
  -- arc `j` followed by the gap after it
  have piece : ∀ j : Fin n, PW s (c j - β j) (L (j.val + 1))
      (A j * Real.sin (β j) + B j * Real.cos (β j)) (g' (L (j.val + 1))) := by
    intro j
    have hgapside : ∀ τ, c j + β j ≤ τ → τ ≤ L (j.val + 1) →
        ∀ i, τ ≤ c i - β i ∨ c i + β i ≤ τ := by
      intro τ h1 h2 i
      rcases le_or_gt i j with hij | hij
      · right; linarith [hmonoR i j hij]
      · left
        have hij' : j.val + 1 ≤ i.val := Nat.succ_le_of_lt (Fin.lt_def.mp hij)
        have hlt : j.val + 1 < n := lt_of_le_of_lt hij' i.isLt
        rw [hL1 _ hlt] at h2
        have := hmonoL ⟨j.val + 1, hlt⟩ i (Fin.le_def.mpr hij')
        linarith
    have hgaple : c j + β j ≤ L (j.val + 1) := by
      by_cases h : j.val + 1 < n
      · rw [hL1 _ h]
        exact (hsep j ⟨j.val + 1, h⟩ (Fin.lt_def.mpr (Nat.lt_succ_self _))).le
      · rw [hL2 _ h]; exact (hhi j).le
    have hd1 : ∀ τ, HasDerivAt (fun τ => A j * Real.cos (τ - c j) + B j * Real.sin (τ - c j))
        (-A j * Real.sin (τ - c j) + B j * Real.cos (τ - c j)) τ := by
      intro τ
      have h1 : HasDerivAt (fun τ : ℝ => τ - c j) 1 τ := (hasDerivAt_id τ).sub_const (c j)
      have h := ((h1.cos).const_mul (A j)).add ((h1.sin).const_mul (B j))
      convert h using 1
      ring
    have hd1' : ∀ τ, HasDerivAt (fun τ => -A j * Real.sin (τ - c j) + B j * Real.cos (τ - c j))
        (-A j * Real.cos (τ - c j) - B j * Real.sin (τ - c j)) τ := by
      intro τ
      have h1 : HasDerivAt (fun τ : ℝ => τ - c j) 1 τ := (hasDerivAt_id τ).sub_const (c j)
      have h := ((h1.sin).const_mul (-A j)).add ((h1.cos).const_mul (B j))
      convert h using 1
      ring
    have eL : c j - β j - c j = -β j := by ring
    have eR : c j + β j - c j = β j := by ring
    have arc : PW s (c j - β j) (c j + β j) (A j * Real.sin (β j) + B j * Real.cos (β j))
        (-A j * Real.sin (β j) + B j * Real.cos (β j)) := by
      refine PW.single _ _ _ _ _ _ _ (by linarith [hβ0 j]) hd1 hd1' ?_ ?_ ?_ ?_
      · intro τ hτ
        exact hsA τ j (cos_arc_of_abs_le (hβπ j)
          (abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩))
      · intro τ _
        show (0 : ℝ) ≤ (-A j * Real.cos (τ - c j) - B j * Real.sin (τ - c j))
          + (A j * Real.cos (τ - c j) + B j * Real.sin (τ - c j))
        linarith
      · show A j * Real.sin (β j) + B j * Real.cos (β j)
          = -A j * Real.sin (c j - β j - c j) + B j * Real.cos (c j - β j - c j)
        rw [eL, Real.sin_neg, Real.cos_neg]; ring
      · show -A j * Real.sin (β j) + B j * Real.cos (β j)
          = -A j * Real.sin (c j + β j - c j) + B j * Real.cos (c j + β j - c j)
        rw [eR]
    have gap : PW s (c j + β j) (L (j.val + 1)) (g' (c j + β j)) (g' (L (j.val + 1))) :=
      PW.single g g' g'' _ _ _ _ hgaple hd hd2
        (fun τ hτ => hG' τ (by linarith [hτ.1, hlo j, hβ0 j]) (hτ.2.trans (hLhi _))
          (hgapside τ hτ.1 hτ.2))
        (fun τ hτ => hQ τ (by linarith [hτ.1, hlo j, hβ0 j]) (hτ.2.trans (hLhi _))
          (hgapside τ hτ.1 hτ.2)) rfl rfl
    exact PW.glue _ _ _ _ _ _ _ arc gap (hR' j)
  -- chain the pieces; the kink entering arc `k + 1` is `hL`
  have chain : ∀ k (hk : k < n), PW s (c ⟨0, hn⟩ - β ⟨0, hn⟩) (L (k + 1))
      (A ⟨0, hn⟩ * Real.sin (β ⟨0, hn⟩) + B ⟨0, hn⟩ * Real.cos (β ⟨0, hn⟩))
      (g' (L (k + 1))) := by
    intro k
    induction k with
    | zero => intro _; exact piece ⟨0, hn⟩
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      rw [hL1 (k + 1) hk] at ih'
      exact PW.glue _ _ _ _ _ _ _ ih' (piece ⟨k + 1, hk⟩) (hL' ⟨k + 1, hk⟩)
  have full := chain (n - 1) (by omega)
  have e : n - 1 + 1 = n := by omega
  rw [e, hL2 n (lt_irrefl n)] at full
  -- closing the period: the kink entering the first arc
  exact mem_supportClass_of_PW hs0 hsp full (by rw [hper']; exact hL' ⟨0, hn⟩)

end MultiArc

end PredictConvexFitLoss

#print axioms PredictConvexFitLoss.mem_supportClass_of_PW
#print axioms PredictConvexFitLoss.mem_supportClass_of_smooth
#print axioms PredictConvexFitLoss.multiRepl_of_mem_arc
#print axioms PredictConvexFitLoss.multiRepl_of_not_mem_arc
#print axioms PredictConvexFitLoss.multiRepl_periodic
#print axioms PredictConvexFitLoss.multiRepl_mem_supportClass
