/-
Auxiliary lemmas for Theorem 1 (the interval law, eq. (9)).

Contents (all for a fixed parameter value; the limit t -> 0+ is taken in `Theorem1.lean`):
* generic calculus helpers (monotonicity / convexity from one-sided derivative data on `Icc`);
* the chord replacement `chordRepl` and its convexity (`chordRepl_convex`);
* the local model `Mod` in x-coordinates, with `Mod'' = -κ t + λ x^(2m)` and
  `Mod t x = d_t psi_m(x / r_t)` (`Mod_eq_scaled`);
* remainder bounds (`D_bounds`), the rescaled Lemma 1 (`scaled_lower`, `scaled_model_loss`),
  and the fixed-t lower and upper loss bounds (`loss_lower`, `loss_upper`).
-/
import PredictConvexFitLoss.ClosedForms

open MeasureTheory Set Filter Topology

namespace PredictConvexFitLoss

noncomputable section

/-! ## Generic calculus helpers -/

lemma monotoneOn_of_hasDerivWithinAt_Icc {a b : ℝ} {g g' : ℝ → ℝ}
    (hg : ∀ x ∈ Icc a b, HasDerivWithinAt g (g' x) (Icc a b) x)
    (h0 : ∀ x ∈ Ioo a b, 0 ≤ g' x) : MonotoneOn g (Icc a b) := by
  have hd : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x := fun x hx =>
    (hg x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
  · exact fun x hx => (hg x hx).continuousWithinAt
  · rw [interior_Icc]; exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]; intro x hx; rw [(hd x hx).deriv]; exact h0 x hx

lemma antitoneOn_of_hasDerivWithinAt_Icc {a b : ℝ} {g g' : ℝ → ℝ}
    (hg : ∀ x ∈ Icc a b, HasDerivWithinAt g (g' x) (Icc a b) x)
    (h0 : ∀ x ∈ Ioo a b, g' x ≤ 0) : AntitoneOn g (Icc a b) := by
  have hd : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x := fun x hx =>
    (hg x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
  · exact fun x hx => (hg x hx).continuousWithinAt
  · rw [interior_Icc]; exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]; intro x hx; rw [(hd x hx).deriv]; exact h0 x hx

lemma convexOn_of_hasDerivWithinAt2_Icc {a b : ℝ} {g g' g'' : ℝ → ℝ}
    (hg : ∀ x ∈ Icc a b, HasDerivWithinAt g (g' x) (Icc a b) x)
    (hg' : ∀ x ∈ Icc a b, HasDerivWithinAt g' (g'' x) (Icc a b) x)
    (h0 : ∀ x ∈ Ioo a b, 0 ≤ g'' x) : ConvexOn ℝ (Icc a b) g := by
  have hd : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x := fun x hx =>
    (hg x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hmono : MonotoneOn g' (Icc a b) := monotoneOn_of_hasDerivWithinAt_Icc hg' h0
  apply MonotoneOn.convexOn_of_deriv (convex_Icc a b)
  · exact fun x hx => (hg x hx).continuousWithinAt
  · rw [interior_Icc]; exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hd x hx).deriv, (hd y hy).deriv]
    exact hmono (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hxy

lemma convexOn_comp_max {φ : ℝ → ℝ} {ℓ β r : ℝ} (hφc : ConvexOn ℝ (Icc β r) φ)
    (hφm : MonotoneOn φ (Icc β r)) (hβr : β ≤ r) :
    ConvexOn ℝ (Icc ℓ r) (fun x => φ (max x β)) := by
  refine ⟨convex_Icc _ _, fun x hx y hy a c ha hc hac => ?_⟩
  have hmx : max x β ∈ Icc β r := ⟨le_max_right _ _, max_le hx.2 hβr⟩
  have hmy : max y β ∈ Icc β r := ⟨le_max_right _ _, max_le hy.2 hβr⟩
  have hcomb : a • max x β + c • max y β ∈ Icc β r := (convex_Icc β r) hmx hmy ha hc hac
  have hz : a • x + c • y ∈ Icc ℓ r := (convex_Icc ℓ r) hx hy ha hc hac
  have hmz : max (a • x + c • y) β ∈ Icc β r := ⟨le_max_right _ _, max_le hz.2 hβr⟩
  have hle : max (a • x + c • y) β ≤ a • max x β + c • max y β := by
    apply max_le
    · simp only [smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left (le_max_left x β) ha
      have h2 := mul_le_mul_of_nonneg_left (le_max_left y β) hc
      linarith
    · exact hcomb.1
  exact (hφm hmz hcomb hle).trans (hφc.2 hmx hmy ha hc hac)

lemma convexOn_comp_min {φ : ℝ → ℝ} {ℓ β r : ℝ} (hφc : ConvexOn ℝ (Icc ℓ β) φ)
    (hφm : AntitoneOn φ (Icc ℓ β)) (hℓβ : ℓ ≤ β) :
    ConvexOn ℝ (Icc ℓ r) (fun x => φ (min x β)) := by
  refine ⟨convex_Icc _ _, fun x hx y hy a c ha hc hac => ?_⟩
  have hmx : min x β ∈ Icc ℓ β := ⟨le_min hx.1 hℓβ, min_le_right _ _⟩
  have hmy : min y β ∈ Icc ℓ β := ⟨le_min hy.1 hℓβ, min_le_right _ _⟩
  have hcomb : a • min x β + c • min y β ∈ Icc ℓ β := (convex_Icc ℓ β) hmx hmy ha hc hac
  have hz : a • x + c • y ∈ Icc ℓ r := (convex_Icc ℓ r) hx hy ha hc hac
  have hmz : min (a • x + c • y) β ∈ Icc ℓ β := ⟨le_min hz.1 hℓβ, min_le_right _ _⟩
  have hle : a • min x β + c • min y β ≤ min (a • x + c • y) β := by
    apply le_min
    · simp only [smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left (min_le_left x β) ha
      have h2 := mul_le_mul_of_nonneg_left (min_le_left y β) hc
      linarith
    · exact hcomb.2
  exact (hφm hcomb hmz hle).trans (hφc.2 hmx hmy ha hc hac)

lemma abs_rpow_two (x : ℝ) : |x| ^ (2 : ℝ) = x ^ 2 := by
  rw [Real.rpow_two, sq_abs]

/-! ## The chord replacement -/

/-- The chord of `g` through the points at `-β` and `β`. -/
def chordLine (g : ℝ → ℝ) (β x : ℝ) : ℝ := g (-β) + (g β - g (-β)) / (2 * β) * (x + β)

/-- Theorem 1's feasible approximation: replace `g` on `[-β, β]` by its endpoint chord. -/
def chordRepl (g : ℝ → ℝ) (β x : ℝ) : ℝ := if |x| ≤ β then chordLine g β x else g x

lemma chordLine_right (g : ℝ → ℝ) {β : ℝ} (hβ : 0 < β) : chordLine g β β = g β := by
  unfold chordLine; field_simp; ring

lemma chordLine_left (g : ℝ → ℝ) (β : ℝ) : chordLine g β (-β) = g (-β) := by
  unfold chordLine; simp

lemma chordRepl_of_le (g : ℝ → ℝ) {β : ℝ} (hβ : 0 < β) {x : ℝ} (hx : β ≤ |x|) :
    chordRepl g β x = g x := by
  unfold chordRepl
  split_ifs with h
  · have habs : |x| = β := le_antisymm h hx
    rcases (abs_eq hβ.le).mp habs with h1 | h1
    · rw [h1, chordLine_right g hβ]
    · rw [h1, chordLine_left]
  · rfl

lemma chordRepl_of_mem (g : ℝ → ℝ) {β x : ℝ} (hx : x ∈ Icc (-β) β) :
    chordRepl g β x = chordLine g β x := by
  unfold chordRepl; rw [if_pos (abs_le.mpr hx)]

lemma chordRepl_eq (g : ℝ → ℝ) {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    chordRepl g β x = chordLine g β x + (g (max x β) - chordLine g β (max x β))
      + (g (min x (-β)) - chordLine g β (min x (-β))) := by
  unfold chordRepl
  split_ifs with h
  · have h' := abs_le.mp h
    rw [max_eq_right h'.2, min_eq_right h'.1, chordLine_right g hβ, chordLine_left]; ring
  · have h := not_le.mp h
    rcases lt_abs.mp h with h1 | h1
    · rw [max_eq_left h1.le, min_eq_right (by linarith), chordLine_left]; ring
    · rw [max_eq_right (by linarith), min_eq_left (by linarith), chordLine_right g hβ]; ring

lemma continuous_chordLine (g : ℝ → ℝ) (β : ℝ) : Continuous (chordLine g β) := by
  unfold chordLine; fun_prop

lemma chordRepl_continuousOn {g : ℝ → ℝ} {ℓ r β : ℝ} (hβ : 0 < β) (hℓ : ℓ ≤ -β) (hr : β ≤ r)
    (hg : ContinuousOn g (Icc ℓ r)) : ContinuousOn (chordRepl g β) (Icc ℓ r) := by
  have hmax : ContinuousOn (fun x => max x β) (Icc ℓ r) :=
    (continuous_id.max continuous_const).continuousOn
  have hmin : ContinuousOn (fun x => min x (-β)) (Icc ℓ r) :=
    (continuous_id.min continuous_const).continuousOn
  have hmapmax : MapsTo (fun x => max x β) (Icc ℓ r) (Icc ℓ r) := fun x hx =>
    ⟨hx.1.trans (le_max_left _ _), max_le hx.2 hr⟩
  have hmapmin : MapsTo (fun x => min x (-β)) (Icc ℓ r) (Icc ℓ r) := fun x hx =>
    ⟨le_min hx.1 hℓ, (min_le_left _ _).trans hx.2⟩
  have hL := (continuous_chordLine g β).continuousOn (s := Icc ℓ r)
  have h1 : ContinuousOn (fun x => g (max x β) - chordLine g β (max x β)) (Icc ℓ r) :=
    (hg.comp hmax hmapmax).sub (hL.comp hmax hmapmax)
  have h2 : ContinuousOn (fun x => g (min x (-β)) - chordLine g β (min x (-β))) (Icc ℓ r) :=
    (hg.comp hmin hmapmin).sub (hL.comp hmin hmapmin)
  have h3 := (hL.add h1).add h2
  refine h3.congr fun x _ => ?_
  rw [chordRepl_eq g hβ x]
  rfl

/-- Convexity of the chord replacement: nonnegative second derivative outside `(-β, β)` and
nonnegative derivative jumps at `±β`. -/
lemma chordRepl_convex {g g' g'' : ℝ → ℝ} {ℓ r β : ℝ} (hβ : 0 < β) (hℓ : ℓ ≤ -β) (hr : β ≤ r)
    (hg : ∀ x ∈ Icc ℓ r, HasDerivWithinAt g (g' x) (Icc ℓ r) x)
    (hg' : ∀ x ∈ Icc ℓ r, HasDerivWithinAt g' (g'' x) (Icc ℓ r) x)
    (hpos : ∀ x ∈ Icc ℓ r, β ≤ |x| → 0 ≤ g'' x)
    (hR : (g β - g (-β)) / (2 * β) ≤ g' β) (hL : g' (-β) ≤ (g β - g (-β)) / (2 * β)) :
    ConvexOn ℝ (Icc ℓ r) (chordRepl g β) := by
  set s : ℝ := (g β - g (-β)) / (2 * β) with hs
  set φ : ℝ → ℝ := fun x => g x - chordLine g β x with hφ
  have hLine : ∀ x, HasDerivAt (chordLine g β) s x := by
    intro x
    have h := (((hasDerivAt_id x).add_const β).const_mul s).const_add (g (-β))
    simp only [mul_one] at h
    exact h
  have hφd : ∀ x ∈ Icc ℓ r, HasDerivWithinAt φ (g' x - s) (Icc ℓ r) x := fun x hx =>
    (hg x hx).sub (hLine x).hasDerivWithinAt
  have hφd' : ∀ x ∈ Icc ℓ r, HasDerivWithinAt (fun x => g' x - s) (g'' x) (Icc ℓ r) x :=
    fun x hx => (hg' x hx).sub_const s
  -- right piece
  have hsubR : Icc β r ⊆ Icc ℓ r := Icc_subset_Icc (by linarith) le_rfl
  have hβR : β ∈ Icc β r := ⟨le_rfl, hr⟩
  have hg'R : MonotoneOn g' (Icc β r) :=
    monotoneOn_of_hasDerivWithinAt_Icc (fun x hx => (hg' x (hsubR hx)).mono hsubR)
      (fun x hx => hpos x (hsubR (Ioo_subset_Icc_self hx))
        (by rw [abs_of_pos (by linarith [hx.1])]; exact hx.1.le))
  have hφRm : MonotoneOn φ (Icc β r) :=
    monotoneOn_of_hasDerivWithinAt_Icc (fun x hx => (hφd x (hsubR hx)).mono hsubR)
      (fun x hx => by
        have := hg'R hβR (Ioo_subset_Icc_self hx) hx.1.le
        linarith)
  have hφRc : ConvexOn ℝ (Icc β r) φ :=
    convexOn_of_hasDerivWithinAt2_Icc (fun x hx => (hφd x (hsubR hx)).mono hsubR)
      (fun x hx => (hφd' x (hsubR hx)).mono hsubR)
      (fun x hx => hpos x (hsubR (Ioo_subset_Icc_self hx))
        (by rw [abs_of_pos (by linarith [hx.1])]; exact hx.1.le))
  -- left piece
  have hsubL : Icc ℓ (-β) ⊆ Icc ℓ r := Icc_subset_Icc le_rfl (by linarith)
  have hβL : -β ∈ Icc ℓ (-β) := ⟨hℓ, le_rfl⟩
  have hg'L : MonotoneOn g' (Icc ℓ (-β)) :=
    monotoneOn_of_hasDerivWithinAt_Icc (fun x hx => (hg' x (hsubL hx)).mono hsubL)
      (fun x hx => hpos x (hsubL (Ioo_subset_Icc_self hx))
        (by rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2]))
  have hφLm : AntitoneOn φ (Icc ℓ (-β)) :=
    antitoneOn_of_hasDerivWithinAt_Icc (fun x hx => (hφd x (hsubL hx)).mono hsubL)
      (fun x hx => by
        have := hg'L (Ioo_subset_Icc_self hx) hβL hx.2.le
        linarith)
  have hφLc : ConvexOn ℝ (Icc ℓ (-β)) φ :=
    convexOn_of_hasDerivWithinAt2_Icc (fun x hx => (hφd x (hsubL hx)).mono hsubL)
      (fun x hx => (hφd' x (hsubL hx)).mono hsubL)
      (fun x hx => hpos x (hsubL (Ioo_subset_Icc_self hx))
        (by rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2]))
  have hc1 : ConvexOn ℝ (Icc ℓ r) (fun x => φ (max x β)) := convexOn_comp_max hφRc hφRm hr
  have hc2 : ConvexOn ℝ (Icc ℓ r) (fun x => φ (min x (-β))) := convexOn_comp_min hφLc hφLm hℓ
  have hc0 : ConvexOn ℝ (Icc ℓ r) (chordLine g β) := by
    refine ⟨convex_Icc _ _, fun x _ y _ a c _ _ hac => le_of_eq ?_⟩
    obtain rfl : c = 1 - a := by linarith
    unfold chordLine
    simp only [smul_eq_mul]; ring
  have hsum := (hc0.add hc1).add hc2
  refine hsum.congr fun x _ => ?_
  simp only [Pi.add_apply, hφ]
  rw [chordRepl_eq g hβ x]

/-! ## The local model in x-coordinates -/

/-- `Mod t x = λ x^(2m+2)/((2m+1)(2m+2)) - κ t x^2/2`; its second x-derivative is
`-κ t + λ x^(2m)`, the leading part of hypothesis (4). -/
def Mod (m : ℕ) (κ lam t x : ℝ) : ℝ :=
  lam * x ^ (2 * m + 2) / ((2 * m + 1) * (2 * m + 2)) - κ * t * x ^ 2 / 2

/-- First x-derivative of `Mod`. -/
def Mod' (m : ℕ) (κ lam t x : ℝ) : ℝ := lam * x ^ (2 * m + 1) / (2 * m + 1) - κ * t * x

lemma hasDerivAt_Mod (m : ℕ) (κ lam t x : ℝ) :
    HasDerivAt (Mod m κ lam t) (Mod' m κ lam t x) x := by
  have h := (((hasDerivAt_pow (2 * m + 2) x).const_mul lam).div_const
    ((2 * (m : ℝ) + 1) * (2 * m + 2))).sub
    (((hasDerivAt_pow 2 x).const_mul (κ * t)).div_const 2)
  have hm1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  have hm2 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
  convert h using 1
  unfold Mod'
  simp only [Nat.add_succ_sub_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.reduceSub,
    pow_one]
  field_simp

lemma hasDerivAt_Mod' (m : ℕ) (κ lam t x : ℝ) :
    HasDerivAt (Mod' m κ lam t) (-κ * t + lam * x ^ (2 * m)) x := by
  have h := (((hasDerivAt_pow (2 * m + 1) x).const_mul lam).div_const
    (2 * (m : ℝ) + 1)).sub ((hasDerivAt_id x).const_mul (κ * t))
  have hm1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  convert h using 1
  simp only [Nat.add_succ_sub_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    add_zero, mul_one]
  field_simp
  ring

lemma Mod_zero (m : ℕ) (κ lam t : ℝ) : Mod m κ lam t 0 = 0 := by
  unfold Mod; simp

lemma Mod'_zero (m : ℕ) (κ lam t : ℝ) : Mod' m κ lam t 0 = 0 := by
  unfold Mod'; simp

/-- The scale relations between `t`, `r = r_t` and `d = d_t` of eq. (5), in algebraic form. -/
structure Scales (m : ℕ) (κ lam t r d : ℝ) : Prop where
  ht : 0 < t
  hr : 0 < r
  hd : 0 < d
  h1 : lam * r ^ (2 * m) = (2 * m + 1) * κ * t
  h2 : 2 * (m + 1) * d = κ * t * r ^ 2

lemma sigma_pos {m : ℕ} {κ lam : ℝ} (hκ : 0 < κ) (hlam : 0 < lam) : 0 < sigma m κ lam := by
  unfold sigma; exact Real.rpow_pos_of_pos (by positivity) _

lemma sigma_pow {m : ℕ} (hm : 1 ≤ m) {κ lam : ℝ} (hκ : 0 < κ) (hlam : 0 < lam) :
    sigma m κ lam ^ (2 * m) = (2 * (m : ℝ) + 1) * κ / lam := by
  unfold sigma
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  have : 1 / (2 * (m : ℝ)) * ((2 * m : ℕ) : ℝ) = 1 := by
    push_cast; field_simp
  rw [this, Real.rpow_one]

lemma alpha_pos {m : ℕ} {κ lam : ℝ} (hκ : 0 < κ) (hlam : 0 < lam) : 0 < alpha m κ lam := by
  unfold alpha
  have := sigma_pos (m := m) hκ hlam
  positivity

/-- The scales of eq. (5) satisfy the algebraic scale relations. -/
lemma scales_of_pos {m : ℕ} (hm : 1 ≤ m) {κ lam t : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (ht : 0 < t) : Scales m κ lam t (rScale m κ lam t) (dScale m κ lam t) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hσ := sigma_pos (m := m) hκ hlam
  have hα := alpha_pos (m := m) hκ hlam
  set τ : ℝ := t ^ (1 / (2 * (m : ℝ))) with hτ
  have hτpos : 0 < τ := Real.rpow_pos_of_pos ht _
  have hτpow : τ ^ (2 * m) = t := by
    rw [hτ, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    have : 1 / (2 * (m : ℝ)) * ((2 * m : ℕ) : ℝ) = 1 := by
      push_cast; field_simp
    rw [this, Real.rpow_one]
  have hτ2 : t ^ (1 + 1 / (m : ℝ)) = t * τ ^ 2 := by
    rw [Real.rpow_add ht, Real.rpow_one]
    congr 1
    rw [hτ, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 1
    push_cast; field_simp
  refine ⟨ht, ?_, ?_, ?_, ?_⟩
  · unfold rScale; positivity
  · unfold dScale; exact mul_pos hα (Real.rpow_pos_of_pos ht _)
  · unfold rScale
    rw [mul_pow, sigma_pow hm hκ hlam, hτpow]
    field_simp
  · unfold dScale rScale
    rw [hτ2]
    unfold alpha
    rw [mul_pow]
    field_simp
    rw [hτ]

/-- In terms of the scales, the local model is the rescaled normalized polynomial psi_m. -/
lemma Mod_eq_scaled {m : ℕ} {κ lam t r d : ℝ} (S : Scales m κ lam t r d) (hκ : 0 < κ)
    (hlam : 0 < lam) (x : ℝ) : Mod m κ lam t x = d * psi m (x / r) := by
  have hr := S.hr
  have ht := S.ht
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hdeq : d = κ * t * r ^ 2 / (2 * ((m : ℝ) + 1)) := by
    rw [eq_div_iff (by positivity)]; linarith [S.h2]
  have hr2m : r ^ (2 * m) = (2 * (m : ℝ) + 1) * κ * t / lam := by
    rw [eq_div_iff hlam.ne']; linarith [S.h1]
  unfold Mod psi
  rw [div_pow, div_pow, pow_add r (2 * m) 2, hr2m, hdeq]
  field_simp

/-! ## Remainder bounds -/

/-- If `g'' = -κ t + λ x^(2m)` up to an error `B` on `[-X, X]`, then `g - g(0) - g'(0) x` and its
derivative are within `B X^2` resp. `B X` of the local model `Mod`. -/
lemma D_bounds {g g' g'' : ℝ → ℝ} {m : ℕ} {κ lam t X B : ℝ} (hX : 0 ≤ X)
    (hg : ∀ x ∈ Icc (-X) X, HasDerivWithinAt g (g' x) (Icc (-X) X) x)
    (hg' : ∀ x ∈ Icc (-X) X, HasDerivWithinAt g' (g'' x) (Icc (-X) X) x)
    (hB : ∀ x ∈ Icc (-X) X, |g'' x - (-κ * t + lam * x ^ (2 * m))| ≤ B) :
    ∀ x ∈ Icc (-X) X,
      |g' x - g' 0 - Mod' m κ lam t x| ≤ B * X ∧
      |g x - g 0 - g' 0 * x - Mod m κ lam t x| ≤ B * X * X := by
  have h0 : (0 : ℝ) ∈ Icc (-X) X := ⟨by linarith, hX⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 h0)
  set D1 : ℝ → ℝ := fun x => g' x - g' 0 - Mod' m κ lam t x with hD1
  set D0 : ℝ → ℝ := fun x => g x - g 0 - g' 0 * x - Mod m κ lam t x with hD0
  have hD1d : ∀ x ∈ Icc (-X) X, HasDerivWithinAt D1
      (g'' x - (-κ * t + lam * x ^ (2 * m))) (Icc (-X) X) x := fun x hx =>
    ((hg' x hx).sub_const (g' 0)).sub (hasDerivAt_Mod' m κ lam t x).hasDerivWithinAt
  have hD0d : ∀ x ∈ Icc (-X) X, HasDerivWithinAt D0 (D1 x) (Icc (-X) X) x := by
    intro x hx
    have h := (((hg x hx).sub_const (g 0)).sub
      ((hasDerivWithinAt_id x (Icc (-X) X)).const_mul (g' 0))).sub
      (hasDerivAt_Mod m κ lam t x).hasDerivWithinAt
    simp only [mul_one] at h
    exact h
  have hD1z : D1 0 = 0 := by simp only [hD1, Mod'_zero]; ring
  have hD0z : D0 0 = 0 := by simp only [hD0, Mod_zero]; ring
  have hD1b : ∀ x ∈ Icc (-X) X, |D1 x| ≤ B * X := by
    intro x hx
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD1d
      (fun y hy => by rw [Real.norm_eq_abs]; exact hB y hy) (convex_Icc _ _) h0 hx
    rw [hD1z, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hx) hB0)
  intro x hx
  refine ⟨hD1b x hx, ?_⟩
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD0d
    (fun y hy => by rw [Real.norm_eq_abs]; exact hD1b y hy) (convex_Icc _ _) h0 hx
  rw [hD0z, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hx) (mul_nonneg hB0 hX))

/-! ## Lemma 1 in rescaled coordinates (p = 2) -/

lemma continuousOn_scaled_psi (m : ℕ) (r d : ℝ) (s : Set ℝ) :
    ContinuousOn (fun x => d * psi m (x / r)) s :=
  (continuous_const.mul ((continuous_psi m).comp (continuous_id.div_const r))).continuousOn

/-- Rescaled lower bound of Lemma 1: every continuous convex `k` on `[-R r, R r]` is at squared
distance at least `r d^2 E_{m,2}` from `d psi_m(x / r)`. -/
lemma scaled_lower {m : ℕ} (hm : 1 ≤ m) {r d R : ℝ} (hr : 0 < r) (hd : 0 < d) (hR : b2 m < R)
    {k : ℝ → ℝ} (hkc : ContinuousOn k (Icc (-(R * r)) (R * r)))
    (hkx : ConvexOn ℝ (Icc (-(R * r)) (R * r)) k) :
    r * d ^ 2 * modelLoss m 2 (b2 m)
      ≤ ∫ x in (-(R * r))..(R * r), (k x - d * psi m (x / r)) ^ 2 := by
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
  have hL := modelLoss_le m hm 2 (by norm_num) (b2 m) (b2_mem m hm) (b2_balance m hm) R hR v hvc hvx
  set F : ℝ → ℝ := fun x => (k x - d * psi m (x / r)) ^ 2 / d ^ 2 with hF
  have hcongr : ∫ z in (-R)..R, |v z - psi m z| ^ (2 : ℝ) = ∫ z in (-R)..R, F (r * z) := by
    apply intervalIntegral.integral_congr
    intro z _
    simp only [hF, hv, abs_rpow_two]
    rw [mul_div_cancel_left₀ _ hr.ne']
    field_simp
  rw [hcongr, intervalIntegral.integral_comp_mul_left F hr.ne'] at hL
  have hF2 : ∫ x in (r * -R)..(r * R), F x
      = (∫ x in (-(R * r))..(R * r), (k x - d * psi m (x / r)) ^ 2) / d ^ 2 := by
    rw [show r * -R = -(R * r) by ring, show r * R = R * r by ring]
    simp only [hF]
    rw [intervalIntegral.integral_div]
  rw [hF2, smul_eq_mul] at hL
  have hrd : 0 < r * d ^ 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_left hL hrd.le
  calc r * d ^ 2 * modelLoss m 2 (b2 m)
      ≤ r * d ^ 2 * (r⁻¹ * ((∫ x in (-(R * r))..(R * r), (k x - d * psi m (x / r)) ^ 2) / d ^ 2)) := h3
    _ = ∫ x in (-(R * r))..(R * r), (k x - d * psi m (x / r)) ^ 2 := by
      field_simp

/-- Rescaled model loss: the flat level `d psi_m(b)` on `[-b r, b r]` has squared distance
`r d^2 E_{m,2}` from `d psi_m(x / r)`. -/
lemma scaled_model_loss (m : ℕ) {r : ℝ} (hr : 0 < r) (d b : ℝ) :
    ∫ x in (-(b * r))..(b * r), (d * psi m b - d * psi m (x / r)) ^ 2
      = r * d ^ 2 * modelLoss m 2 b := by
  set G : ℝ → ℝ := fun x => (d * psi m b - d * psi m (x / r)) ^ 2 with hG
  have h1 : modelLoss m 2 b * d ^ 2 = ∫ z in (-b)..b, G (r * z) := by
    unfold modelLoss
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro z _
    simp only [hG, abs_rpow_two]
    rw [mul_div_cancel_left₀ _ hr.ne']
    ring
  rw [intervalIntegral.integral_comp_mul_left G hr.ne', smul_eq_mul,
    show r * -b = -(b * r) by ring, show r * b = b * r by ring] at h1
  have : ∫ x in (-(b * r))..(b * r), G x = r * (modelLoss m 2 b * d ^ 2) := by
    rw [h1]; field_simp
  rw [this]; ring

/-! ## Fixed-t loss bounds -/

/-- Lower bound for the loss of any continuous convex `h` against a target `g` that is within `Δ`
of `c0 + c1 x + d psi_m(x / r)` on `[-R r, R r]`. -/
lemma loss_lower {m : ℕ} (hm : 1 ≤ m) {r d R ℓ rI c0 c1 Δ θ : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hR : b2 m < R) (hℓ : ℓ ≤ -(R * r)) (hrI : R * r ≤ rI)
    {g : ℝ → ℝ} (hgc : ContinuousOn g (Icc ℓ rI))
    (hΔ : ∀ x ∈ Icc (-(R * r)) (R * r), |g x - c0 - c1 * x - d * psi m (x / r)| ≤ Δ)
    (hθ : 0 < θ) (hθ1 : θ < 1)
    {h : ℝ → ℝ} (hhc : ContinuousOn h (Icc ℓ rI)) (hhx : ConvexOn ℝ (Icc ℓ rI) h) :
    (1 - θ) * (r * d ^ 2 * modelLoss m 2 (b2 m)) - 1 / θ * Δ ^ 2 * (2 * (R * r))
      ≤ ∫ x in ℓ..rI, (h x - g x) ^ 2 := by
  have hR0 : 0 < R := by linarith [(b2_mem m hm).1]
  have hRr : 0 < R * r := by positivity
  have hsub : Icc (-(R * r)) (R * r) ⊆ Icc ℓ rI := Icc_subset_Icc hℓ hrI
  have hFc : ContinuousOn (fun x => (h x - g x) ^ 2) (Icc ℓ rI) := (hhc.sub hgc).pow 2
  have stepa : ∫ x in (-(R * r))..(R * r), (h x - g x) ^ 2 ≤ ∫ x in ℓ..rI, (h x - g x) ^ 2 :=
    intervalIntegral.integral_mono_interval hℓ (by linarith) hrI
      (Eventually.of_forall fun x => sq_nonneg _) (hFc.intervalIntegrable_of_Icc (by linarith))
  set k : ℝ → ℝ := fun x => h x - c0 - c1 * x with hk
  have hkc : ContinuousOn k (Icc (-(R * r)) (R * r)) :=
    ((hhc.mono hsub).sub continuousOn_const).sub (continuous_const.mul continuous_id).continuousOn
  have hkx : ConvexOn ℝ (Icc (-(R * r)) (R * r)) k := by
    refine ⟨convex_Icc _ _, fun x hx y hy a c _ _ hac => ?_⟩
    have h1 := hhx.2 (hsub hx) (hsub hy) ‹0 ≤ a› ‹0 ≤ c› hac
    obtain rfl : c = 1 - a := by linarith
    simp only [smul_eq_mul, hk] at h1 ⊢
    linarith
  have hlow := scaled_lower hm hr hd hR hkc hkx
  have hui : IntervalIntegrable (fun x => (k x - d * psi m (x / r)) ^ 2) volume
      (-(R * r)) (R * r) :=
    ((hkc.sub (continuousOn_scaled_psi m r d _)).pow 2).intervalIntegrable_of_Icc (by linarith)
  have hpt : ∀ x ∈ Icc (-(R * r)) (R * r),
      (1 - θ) * (k x - d * psi m (x / r)) ^ 2 - 1 / θ * Δ ^ 2 ≤ (h x - g x) ^ 2 := by
    intro x hx
    set u := k x - d * psi m (x / r) with hu
    set D := g x - c0 - c1 * x - d * psi m (x / r) with hD
    have hDb : D ^ 2 ≤ Δ ^ 2 := sq_le_sq' (abs_le.mp (hΔ x hx)).1 (abs_le.mp (hΔ x hx)).2
    have e : h x - g x = u - D := by simp only [hu, hD, hk]; ring
    have key : (u - D) ^ 2 - ((1 - θ) * u ^ 2 - 1 / θ * D ^ 2)
        = (θ * u - D) ^ 2 / θ + D ^ 2 := by
      field_simp; ring
    have hnn : 0 ≤ (θ * u - D) ^ 2 / θ + D ^ 2 :=
      add_nonneg (div_nonneg (sq_nonneg _) hθ.le) (sq_nonneg _)
    have h1 : 1 / θ * D ^ 2 ≤ 1 / θ * Δ ^ 2 :=
      mul_le_mul_of_nonneg_left hDb (by positivity)
    rw [e]; linarith
  have hint : ∫ x in (-(R * r))..(R * r), ((1 - θ) * (k x - d * psi m (x / r)) ^ 2
      - 1 / θ * Δ ^ 2) ≤ ∫ x in (-(R * r))..(R * r), (h x - g x) ^ 2 :=
    intervalIntegral.integral_mono_on (by linarith) ((hui.const_mul _).sub intervalIntegrable_const)
      ((hFc.mono hsub).intervalIntegrable_of_Icc (by linarith)) hpt
  rw [intervalIntegral.integral_sub (hui.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hint
  have h2 : (1 - θ) * (r * d ^ 2 * modelLoss m 2 (b2 m))
      ≤ (1 - θ) * ∫ x in (-(R * r))..(R * r), (k x - d * psi m (x / r)) ^ 2 :=
    mul_le_mul_of_nonneg_left hlow (by linarith)
  have e2 : (R * r - -(R * r)) * (1 / θ * Δ ^ 2) = 1 / θ * Δ ^ 2 * (2 * (R * r)) := by ring
  rw [e2] at hint
  linarith

/-- Upper bound for the loss of the chord replacement of a target `g` that is within `Δ` of
`c0 + c1 x + d psi_m(x / r)` on `[-b r, b r]`. -/
lemma loss_upper {m : ℕ} {r d b ℓ rI c0 c1 Δ θ : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hℓ : ℓ ≤ -(b * r)) (hrI : b * r ≤ rI)
    {g : ℝ → ℝ} (hgc : ContinuousOn g (Icc ℓ rI))
    (hΔ : ∀ x ∈ Icc (-(b * r)) (b * r), |g x - c0 - c1 * x - d * psi m (x / r)| ≤ Δ)
    (hθ : 0 < θ) :
    ∫ x in ℓ..rI, (chordRepl g (b * r) x - g x) ^ 2
      ≤ (1 + θ) * (r * d ^ 2 * modelLoss m 2 b) + (1 + 1 / θ) * (2 * Δ) ^ 2 * (2 * (b * r)) := by
  set β : ℝ := b * r with hβdef
  have hβ : 0 < β := by positivity
  have hβmem : β ∈ Icc (-β) β := ⟨by linarith, le_rfl⟩
  have hβmem' : -β ∈ Icc (-β) β := ⟨le_rfl, by linarith⟩
  have hΔ0 : 0 ≤ Δ := (abs_nonneg _).trans (hΔ β hβmem)
  have hCc : ContinuousOn (chordRepl g β) (Icc ℓ rI) := chordRepl_continuousOn hβ hℓ hrI hgc
  have hGc : ContinuousOn (fun x => (chordRepl g β x - g x) ^ 2) (Icc ℓ rI) :=
    (hCc.sub hgc).pow 2
  have hi1 : IntervalIntegrable (fun x => (chordRepl g β x - g x) ^ 2) volume ℓ (-β) :=
    (hGc.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc hℓ
  have hi2 : IntervalIntegrable (fun x => (chordRepl g β x - g x) ^ 2) volume (-β) β :=
    (hGc.mono (Icc_subset_Icc hℓ hrI)).intervalIntegrable_of_Icc (by linarith)
  have hi3 : IntervalIntegrable (fun x => (chordRepl g β x - g x) ^ 2) volume β rI :=
    (hGc.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc hrI
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have z1 : ∫ x in ℓ..(-β), (chordRepl g β x - g x) ^ 2 = 0 := by
    have : ∫ x in ℓ..(-β), (chordRepl g β x - g x) ^ 2 = ∫ _x in ℓ..(-β), (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hℓ] at hx
      have : β ≤ |x| := by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2]
      simp only [chordRepl_of_le g hβ this, sub_self]; norm_num
    rw [this]; simp
  have z3 : ∫ x in β..rI, (chordRepl g β x - g x) ^ 2 = 0 := by
    have : ∫ x in β..rI, (chordRepl g β x - g x) ^ 2 = ∫ _x in β..rI, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hrI] at hx
      have : β ≤ |x| := by rw [abs_of_nonneg (by linarith [hx.1])]; exact hx.1
      simp only [chordRepl_of_le g hβ this, sub_self]; norm_num
    rw [this]; simp
  rw [z1, z3, zero_add, add_zero]
  -- the middle piece
  set Dfun : ℝ → ℝ := fun x => g x - c0 - c1 * x - d * psi m (x / r) with hDfun
  have hβr : β / r = b := by rw [hβdef]; field_simp
  have hDp : g β = c0 + c1 * β + d * psi m b + Dfun β := by
    simp only [hDfun, hβr]; ring
  have hDm : g (-β) = c0 - c1 * β + d * psi m b + Dfun (-β) := by
    simp only [hDfun]
    rw [neg_div, hβr, psi_neg]; ring
  have hui : IntervalIntegrable (fun x => (d * psi m b - d * psi m (x / r)) ^ 2) volume (-β) β :=
    Continuous.intervalIntegrable
      ((continuous_const.sub
        (continuous_const.mul ((continuous_psi m).comp (continuous_id.div_const r)))).pow 2) _ _
  have hpt : ∀ x ∈ Icc (-β) β, (chordRepl g β x - g x) ^ 2
      ≤ (1 + θ) * (d * psi m b - d * psi m (x / r)) ^ 2 + (1 + 1 / θ) * (2 * Δ) ^ 2 := by
    intro x hx
    rw [chordRepl_of_mem g hx]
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
    have hv2 : v ^ 2 ≤ (2 * Δ) ^ 2 := sq_le_sq' (abs_le.mp hvb).1 (abs_le.mp hvb).2
    have key : (1 + θ) * u ^ 2 + (1 + 1 / θ) * v ^ 2 - (u + v) ^ 2 = (θ * u - v) ^ 2 / θ := by
      field_simp; ring
    have hnn : 0 ≤ (θ * u - v) ^ 2 / θ := div_nonneg (sq_nonneg _) hθ.le
    have h1 : (1 + 1 / θ) * v ^ 2 ≤ (1 + 1 / θ) * (2 * Δ) ^ 2 :=
      mul_le_mul_of_nonneg_left hv2 (by positivity)
    rw [e]; linarith
  have hint : ∫ x in (-β)..β, (chordRepl g β x - g x) ^ 2
      ≤ ∫ x in (-β)..β, ((1 + θ) * (d * psi m b - d * psi m (x / r)) ^ 2
        + (1 + 1 / θ) * (2 * Δ) ^ 2) :=
    intervalIntegral.integral_mono_on (by linarith) hi2
      ((hui.const_mul _).add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_add (hui.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    scaled_model_loss m hr d b] at hint
  have e2 : (β - -β) * ((1 + 1 / θ) * (2 * Δ) ^ 2) = (1 + 1 / θ) * (2 * Δ) ^ 2 * (2 * β) := by
    ring
  rw [e2] at hint
  exact hint

end

end PredictConvexFitLoss
