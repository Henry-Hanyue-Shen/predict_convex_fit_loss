/-
Remark after Theorem 1: finitely many separated interior contacts.

Setting: `I = [ℓ, rI]`, contacts `c 0 < c 1 < ... < c (n-1)` in the open interval, each satisfying
hypothesis (4) locally with the same `m` and its own `κ j`, `lam j`; `q_0 > 0` away from the
contacts.  Then the leading coefficients of eq. (9) add.

Main results:
* `theorem1_multi` : `E2(t) / ((∑ j, α_j² σ_j E_{m,2}) t^(2+5/(2m))) → 1` as `t → 0+`; the
  simultaneous chord replacement on the disjoint intervals `[c j - b_{m,2} r_{t,j},
  c j + b_{m,2} r_{t,j}]` is feasible for small `t > 0` and attains the leading loss.
* `theorem1_multi_ninehalf` : for `m = 1`,
  `E2(t) / ((∑ j, (80√5/567) κ_j^(9/2)/λ_j^(5/2)) t^(9/2)) → 1`.

Proof: each contact, translated to the origin and restricted to a small window, satisfies the
hypotheses of Theorem 1.  Lower bound: restrict the loss integral to the disjoint windows.
Upper bound: disjoint chords.  Feasibility: convexity is local, and `q_t ≥ 0` away from the
contacts for small `t`.
-/
import PredictConvexFitLoss.Theorem1

open MeasureTheory Set Filter Topology

namespace PredictConvexFitLoss

noncomputable section

/-- chord replacement of `g` on `[c - β, c + β]` -/
def chordReplAt (g : ℝ → ℝ) (c β x : ℝ) : ℝ := chordRepl (fun y => g (y + c)) β (x - c)

/-- simultaneous chord replacement on the intervals `[c j - β j, c j + β j]` (disjoint in use) -/
def multiChordRepl (g : ℝ → ℝ) {n : ℕ} (c β : Fin n → ℝ) (x : ℝ) : ℝ :=
  g x + ∑ j, (chordReplAt g (c j) (β j) x - g x)

/-! ## Elementary helpers -/

lemma exists_pos_lt_of_finite {ι : Type*} [Finite ι] (F : ι → ℝ) (hF : ∀ i, 0 < F i) :
    ∃ ρ > 0, ∀ i, ρ < F i := by
  cases nonempty_fintype ι
  by_cases hne : Nonempty ι
  · have hU : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
    have h0 : 0 < Finset.univ.inf' hU F := (Finset.lt_inf'_iff hU).mpr fun i _ => hF i
    refine ⟨Finset.univ.inf' hU F / 2, by linarith, fun i => ?_⟩
    have := Finset.inf'_le F (Finset.mem_univ i)
    linarith
  · exact ⟨1, one_pos, fun i => absurd ⟨i⟩ hne⟩

lemma abs_sub_le_of {x a b r s : ℝ} (h1 : |x - a| ≤ r) (h2 : |x - b| ≤ s) : |a - b| ≤ r + s := by
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Separated windows: a common radius `ρ` such that the windows `[c j - ρ, c j + ρ]` lie in the
open interval and are pairwise disjoint. -/
lemma exists_sep {n : ℕ} {c : Fin n → ℝ} {ℓ rI : ℝ} (hc : StrictMono c)
    (hcI : ∀ j, c j ∈ Ioo ℓ rI) :
    ∃ ρ > 0, (∀ j, ℓ < c j - ρ ∧ c j + ρ < rI) ∧ ∀ j k, j ≠ k → 2 * ρ < |c j - c k| := by
  obtain ⟨ρ1, hρ1, h1⟩ := exists_pos_lt_of_finite (fun j : Fin n => min (c j - ℓ) (rI - c j))
    (fun j => lt_min (by linarith [(hcI j).1]) (by linarith [(hcI j).2]))
  obtain ⟨ρ2, hρ2, h2⟩ := exists_pos_lt_of_finite
    (fun p : Fin n × Fin n => if p.1 = p.2 then 1 else |c p.1 - c p.2|)
    (fun p => by
      dsimp only
      split_ifs with h
      · exact one_pos
      · exact abs_pos.mpr (sub_ne_zero.mpr (fun e => h (hc.injective e))))
  refine ⟨min ρ1 (ρ2 / 2), lt_min hρ1 (by linarith), fun j => ?_, fun j k hjk => ?_⟩
  · have h3 := lt_min_iff.mp (h1 j)
    have h4 := min_le_left ρ1 (ρ2 / 2)
    constructor <;> linarith [h3.1, h3.2]
  · have h3 := h2 (j, k)
    simp only [if_neg hjk] at h3
    have h4 := min_le_right ρ1 (ρ2 / 2)
    linarith

/-! ## Convexity is local -/

private lemma slope_chain_right {φ : ℝ → ℝ} {x y w z : ℝ} (_hxy : x < y) (hyw : y < w)
    (hwz : w < z)
    (h1 : (φ y - φ x) / (y - x) ≤ (φ w - φ y) / (w - y))
    (h2 : (φ w - φ y) / (w - y) ≤ (φ z - φ w) / (z - w)) :
    (φ y - φ x) / (y - x) ≤ (φ z - φ y) / (z - y) := by
  have e1 : (φ w - φ y) / (w - y) * (w - y) = φ w - φ y :=
    div_mul_cancel₀ _ (sub_pos.mpr hyw).ne'
  have e2 : (φ z - φ w) / (z - w) * (z - w) = φ z - φ w :=
    div_mul_cancel₀ _ (sub_pos.mpr hwz).ne'
  rw [le_div_iff₀ (sub_pos.mpr (hyw.trans hwz))]
  generalize (φ y - φ x) / (y - x) = A at *
  generalize (φ w - φ y) / (w - y) = B at *
  generalize (φ z - φ w) / (z - w) = C at *
  have p1 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ w - y)
  have p2 := mul_le_mul_of_nonneg_right (h1.trans h2) (by linarith : (0 : ℝ) ≤ z - w)
  linarith

private lemma slope_chain_left {φ : ℝ → ℝ} {x w y z : ℝ} (hxw : x < w) (hwy : w < y)
    (_hyz : y < z)
    (h1 : (φ w - φ x) / (w - x) ≤ (φ y - φ w) / (y - w))
    (h2 : (φ y - φ w) / (y - w) ≤ (φ z - φ y) / (z - y)) :
    (φ y - φ x) / (y - x) ≤ (φ z - φ y) / (z - y) := by
  have e1 : (φ w - φ x) / (w - x) * (w - x) = φ w - φ x :=
    div_mul_cancel₀ _ (sub_pos.mpr hxw).ne'
  have e2 : (φ y - φ w) / (y - w) * (y - w) = φ y - φ w :=
    div_mul_cancel₀ _ (sub_pos.mpr hwy).ne'
  rw [div_le_iff₀ (sub_pos.mpr (hxw.trans hwy))]
  generalize (φ w - φ x) / (w - x) = A at *
  generalize (φ y - φ w) / (y - w) = B at *
  generalize (φ z - φ y) / (z - y) = C at *
  have p1 := mul_le_mul_of_nonneg_right (h1.trans h2) (by linarith : (0 : ℝ) ≤ w - x)
  have p2 := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ y - w)
  linarith

/-- Gluing: a function convex on two intervals that overlap in an interval of positive length is
convex on their union. -/
lemma convexOn_glue {φ : ℝ → ℝ} {a c c' b : ℝ} (hcc : c < c')
    (h1 : ConvexOn ℝ (Icc a c') φ) (h2 : ConvexOn ℝ (Icc c b) φ) : ConvexOn ℝ (Icc a b) φ := by
  refine convexOn_of_slope_mono_adjacent (convex_Icc a b) ?_
  intro x y z hx hz hxy hyz
  rcases le_or_gt z c' with hzc | hzc
  · exact h1.slope_mono_adjacent ⟨hx.1, by linarith⟩ ⟨by linarith [hx.1], hzc⟩ hxy hyz
  rcases le_or_gt c x with hcx | hcx
  · exact h2.slope_mono_adjacent ⟨hcx, by linarith [hz.2]⟩ ⟨by linarith, hz.2⟩ hxy hyz
  have hcL : c ∈ Icc a c' := ⟨by linarith [hx.1], hcc.le⟩
  have hc'L : c' ∈ Icc a c' := ⟨by linarith [hx.1], le_rfl⟩
  have hcR : c ∈ Icc c b := ⟨le_rfl, by linarith [hz.2]⟩
  have hc'R : c' ∈ Icc c b := ⟨hcc.le, by linarith [hz.2]⟩
  have hxL : x ∈ Icc a c' := ⟨hx.1, by linarith⟩
  have hzR : z ∈ Icc c b := ⟨by linarith, hz.2⟩
  rcases lt_or_ge y c' with hy | hy
  · have hA := h1.slope_mono_adjacent hxL hc'L hxy hy
    have hB : (φ c' - φ y) / (c' - y) ≤ (φ z - φ c') / (z - c') := by
      rcases le_or_gt c y with hcy | hcy
      · exact h2.slope_mono_adjacent ⟨hcy, by linarith [hz.2]⟩ hzR hy hzc
      · exact slope_chain_left hcy hcc hzc
          (h1.slope_mono_adjacent ⟨by linarith [hx.1], by linarith⟩ hc'L hcy hcc)
          (h2.slope_mono_adjacent hcR hzR hcc hzc)
    exact slope_chain_right hxy hy hzc hA hB
  · have hcy : c < y := by linarith
    have hB := h2.slope_mono_adjacent hcR hzR hcy hyz
    have hA : (φ c - φ x) / (c - x) ≤ (φ y - φ c) / (y - c) := by
      rcases le_or_gt y c' with hy' | hy'
      · exact h1.slope_mono_adjacent hxL ⟨by linarith [hx.1], hy'⟩ hcx hcy
      · exact slope_chain_right hcx hcc hy'
          (h1.slope_mono_adjacent hxL hc'L hcx hcc)
          (h2.slope_mono_adjacent hcR ⟨hcy.le, by linarith [hz.2]⟩ hcc hy')
    exact slope_chain_left hcx hcy hyz hA hB

/-- A function that is convex on every sub-interval of radius `δ` of `[a, b]` is convex on
`[a, b]`. -/
lemma convexOn_of_local {φ : ℝ → ℝ} {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (h : ∀ x ∈ Icc a b, ConvexOn ℝ (Icc (max a (x - δ)) (min b (x + δ))) φ) :
    ConvexOn ℝ (Icc a b) φ := by
  have key : ∀ N : ℕ, ConvexOn ℝ (Icc a (min b (a + (N + 1) * δ))) φ := by
    intro N
    induction N with
    | zero =>
      have h0 := h a ⟨le_rfl, hab⟩
      rw [max_eq_left (by linarith)] at h0
      simpa using h0
    | succ N ih =>
      have hN : (0 : ℝ) ≤ (N : ℝ) * δ := by positivity
      rcases le_or_gt b (a + (N + 1) * δ) with hb | hb
      · rw [min_eq_left hb] at ih
        rw [min_eq_left (by push_cast; linarith)]
        exact ih
      · rw [min_eq_right hb.le] at ih
        have hx : a + (N + 1) * δ ∈ Icc a b := ⟨by linarith, hb.le⟩
        have h1 := h _ hx
        have hlt : max a (a + (N + 1) * δ - δ) < a + (N + 1) * δ :=
          max_lt (by linarith) (by linarith)
        have h2 := convexOn_glue hlt ih h1
        have e : a + ((N + 1 : ℕ) + 1 : ℝ) * δ = a + (N + 1) * δ + δ := by push_cast; ring
        rw [e]
        exact h2
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  have h1 := key N
  have h2 : b - a < N * δ := (div_lt_iff₀ hδ).mp hN
  rwa [min_eq_left (by linarith)] at h1

lemma convexOn_shift {φ : ℝ → ℝ} {a b : ℝ} (hφ : ConvexOn ℝ (Icc a b) φ) (c : ℝ) :
    ConvexOn ℝ (Icc (a - c) (b - c)) (fun x => φ (x + c)) :=
  (hφ.translate_left c).subset
    (fun x hx => show c + x ∈ Icc a b from ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (convex_Icc _ _)

/-! ## Integrals over disjoint windows -/

lemma window_shift (F : ℝ → ℝ) (c ρ : ℝ) :
    ∫ x in (c - ρ)..(c + ρ), F x = ∫ y in (-ρ)..ρ, F (y + c) := by
  rw [intervalIntegral.integral_comp_add_right]
  congr 1 <;> ring

/-- Restricting the integral of a nonnegative function to disjoint windows. -/
lemma sum_window_integral_le {n : ℕ} {c : Fin n → ℝ} {ℓ rI ρ : ℝ} (hρ : 0 < ρ)
    (hw : ∀ j, ℓ < c j - ρ ∧ c j + ρ < rI) (hsep : ∀ j k, j ≠ k → 2 * ρ < |c j - c k|)
    (hℓr : ℓ ≤ rI) {F : ℝ → ℝ} (hF : IntervalIntegrable F volume ℓ rI) (h0 : ∀ x, 0 ≤ F x) :
    ∑ j, ∫ x in (c j - ρ)..(c j + ρ), F x ≤ ∫ x in ℓ..rI, F x := by
  have hFi : IntegrableOn F (Ioc ℓ rI) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hℓr).mp hF
  have hsub : ∀ j, Ioc (c j - ρ) (c j + ρ) ⊆ Ioc ℓ rI := fun j x hx =>
    ⟨by linarith [hx.1, (hw j).1], by linarith [hx.2, (hw j).2]⟩
  have e : ∀ j, ∫ x in (c j - ρ)..(c j + ρ), F x = ∫ x in Ioc (c j - ρ) (c j + ρ), F x :=
    fun j => intervalIntegral.integral_of_le (by linarith)
  simp_rw [e]
  rw [intervalIntegral.integral_of_le hℓr,
    ← integral_biUnion_finset Finset.univ (fun j _ => measurableSet_Ioc) ?_
      (fun j _ => hFi.mono_set (hsub j))]
  · exact setIntegral_mono_set hFi (Eventually.of_forall h0)
      (HasSubset.Subset.eventuallyLE (Set.iUnion₂_subset fun j _ => hsub j))
  · intro j _ k _ hjk
    refine Set.disjoint_left.mpr fun x hxj hxk => ?_
    have h1 := hsep j k hjk
    have h2 : |c j - c k| ≤ 2 * ρ :=
      abs_le.mpr ⟨by linarith [hxj.1, hxj.2, hxk.1, hxk.2], by linarith [hxj.1, hxj.2, hxk.1, hxk.2]⟩
    linarith

/-- A function vanishing outside the window `(c - ρ, c + ρ)` has the same integral over `I`. -/
lemma integral_eq_window {A : ℝ → ℝ} {ℓ rI c ρ : ℝ} (hρ : 0 < ρ) (h1 : ℓ < c - ρ)
    (h2 : c + ρ < rI) (h0 : ∀ x, ρ ≤ |x - c| → A x = 0) :
    ∫ x in ℓ..rI, A x = ∫ x in (c - ρ)..(c + ρ), A x := by
  rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
  apply setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioc
  · intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · rintro x ⟨hx, hnx⟩
    apply h0
    by_contra hlt
    push Not at hlt
    rw [abs_lt] at hlt
    exact hnx ⟨by linarith [hlt.1], by linarith [hlt.2]⟩

/-! ## Positivity of the curvature on a compact set, for small t -/

lemma pos_on_compact {q : ℝ → ℝ → ℝ} {ℓ rI t0 : ℝ} (ht0 : 0 < t0)
    (hq : ContinuousOn (Function.uncurry q) (Ico 0 t0 ×ˢ Icc ℓ rI))
    {S : Set ℝ} (hScomp : IsCompact S) (hSI : S ⊆ Icc ℓ rI) (hpos : ∀ x ∈ S, 0 < q 0 x) :
    ∃ t2 > 0, ∀ t, 0 ≤ t → t < t2 → ∀ x ∈ S, 0 < q t x := by
  have hq0c : ContinuousOn (fun x => q 0 x) S := by
    have h1 : ContinuousOn (fun x : ℝ => ((0 : ℝ), x)) S :=
      (continuous_const.prodMk continuous_id).continuousOn
    exact hq.comp h1 (fun x hx => ⟨⟨le_rfl, ht0⟩, hSI hx⟩)
  have hμ : ∃ μ > 0, ∀ x ∈ S, μ ≤ q 0 x := by
    by_cases hne : S.Nonempty
    · obtain ⟨x0, hx0, hmin⟩ := hScomp.exists_isMinOn hne hq0c
      exact ⟨q 0 x0, hpos x0 hx0, fun x hx => hmin hx⟩
    · exact ⟨1, one_pos, fun x hx => absurd ⟨x, hx⟩ hne⟩
  obtain ⟨μ, hμpos, hμle⟩ := hμ
  have hKsub : Icc (0 : ℝ) (t0 / 2) ×ˢ Icc ℓ rI ⊆ Ico 0 t0 ×ˢ Icc ℓ rI :=
    prod_mono (fun t ht => ⟨ht.1, by linarith [ht.2]⟩) le_rfl
  have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
    (hq.mono hKsub)
  obtain ⟨δ', hδ', hδ'q⟩ := Metric.uniformContinuousOn_iff.mp huc μ hμpos
  refine ⟨min δ' (t0 / 2), lt_min hδ' (by linarith), fun t ht0' ht x hx => ?_⟩
  have htδ : t < δ' := lt_of_lt_of_le ht (min_le_left _ _)
  have htt : t ≤ t0 / 2 := (lt_of_lt_of_le ht (min_le_right _ _)).le
  have h1 : ((t, x) : ℝ × ℝ) ∈ Icc (0 : ℝ) (t0 / 2) ×ˢ Icc ℓ rI := ⟨⟨ht0', htt⟩, hSI hx⟩
  have h2 : (((0 : ℝ), x) : ℝ × ℝ) ∈ Icc (0 : ℝ) (t0 / 2) ×ˢ Icc ℓ rI :=
    ⟨⟨le_rfl, by linarith⟩, hSI hx⟩
  have hdist : dist ((t, x) : ℝ × ℝ) ((0 : ℝ), x) < δ' := by
    rw [Prod.dist_eq]
    simp only [dist_self, Real.dist_eq, sub_zero]
    rw [abs_of_nonneg ht0']
    exact max_lt htδ hδ'
  have h3 := hδ'q _ h1 _ h2 hdist
  rw [Real.dist_eq] at h3
  have h4 : μ ≤ q 0 x := hμle x hx
  have h5 := (abs_lt.mp h3).1
  simp only [Function.uncurry] at h5
  linarith

/-! ## One contact, translated to the origin, satisfies the hypotheses of Theorem 1 -/

lemma contactHyp_translate {f f' q : ℝ → ℝ → ℝ} {ℓ rI t0 κ lam c ρ : ℝ} {m : ℕ}
    (ht0 : 0 < t0) (hm : 1 ≤ m) (hκ : 0 < κ) (hlam : 0 < lam) (hρ : 0 < ρ)
    (h1 : ℓ ≤ c - ρ) (h2 : c + ρ ≤ rI)
    (hf : ContinuousOn (Function.uncurry f) (Ico 0 t0 ×ˢ Icc ℓ rI))
    (hf' : ContinuousOn (Function.uncurry f') (Ico 0 t0 ×ˢ Icc ℓ rI))
    (hq : ContinuousOn (Function.uncurry q) (Ico 0 t0 ×ˢ Icc ℓ rI))
    (hderiv : ∀ t ∈ Ico 0 t0, ∀ x ∈ Icc ℓ rI, HasDerivWithinAt (f t) (f' t x) (Icc ℓ rI) x)
    (hderiv2 : ∀ t ∈ Ico 0 t0, ∀ x ∈ Icc ℓ rI, HasDerivWithinAt (f' t) (q t x) (Icc ℓ rI) x)
    (hqpos : ∀ x ∈ Icc (c - ρ) (c + ρ), x ≠ c → 0 < q 0 x)
    (hrem : ∀ η > 0, ∃ δ ∈ Ioo 0 t0, ∀ t x : ℝ, 0 ≤ t → t < δ → |x| < δ → c + x ∈ Icc ℓ rI →
      |q t (c + x) - (-κ * t + lam * x ^ (2 * m))| ≤ η * (t + |x| ^ (2 * m))) :
    ContactHyp (fun t x => f t (x + c)) (fun t x => f' t (x + c)) (fun t x => q t (x + c))
      (-ρ) ρ t0 κ lam m := by
  have hmap : MapsTo (fun p : ℝ × ℝ => (p.1, p.2 + c)) (Ico 0 t0 ×ˢ Icc (-ρ) ρ)
      (Ico 0 t0 ×ˢ Icc ℓ rI) := fun p hp =>
    ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hcont : ContinuousOn (fun p : ℝ × ℝ => (p.1, p.2 + c)) (Ico 0 t0 ×ˢ Icc (-ρ) ρ) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, p.2 + c)).continuousOn
  have hmap1 : MapsTo (fun y : ℝ => y + c) (Icc (-ρ) ρ) (Icc ℓ rI) := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsh : ∀ x : ℝ, HasDerivWithinAt (fun y : ℝ => y + c) 1 (Icc (-ρ) ρ) x := fun x =>
    ((hasDerivAt_id' x).add_const c).hasDerivWithinAt
  refine
    { hℓ := by linarith
      hrI := hρ
      ht0 := ht0
      hκ := hκ
      hlam := hlam
      hm := hm
      hf := hf.comp hcont hmap
      hf' := hf'.comp hcont hmap
      hq := hq.comp hcont hmap
      hderiv := ?_
      hderiv2 := ?_
      hq00 := ?_
      hqpos := ?_
      hrem := ?_ }
  · intro t ht x hx
    have h := (hderiv t ht (x + c) (hmap1 hx)).scomp x (hsh x) hmap1
    simp only [one_smul] at h
    exact h
  · intro t ht x hx
    have h := (hderiv2 t ht (x + c) (hmap1 hx)).scomp x (hsh x) hmap1
    simp only [one_smul] at h
    exact h
  · obtain ⟨δ, hδ, h⟩ := hrem 1 one_pos
    have h' := h 0 0 le_rfl hδ.1 (by simpa using hδ.1)
      (by rw [add_zero]; exact ⟨by linarith, by linarith⟩)
    have hz : (0 : ℝ) ^ (2 * m) = 0 := zero_pow (by omega)
    rw [abs_zero, hz] at h'
    simp only [add_zero, mul_zero, sub_zero] at h'
    simpa using abs_nonpos_iff.mp h'
  · intro x hx hx0
    exact hqpos (x + c) ⟨by linarith [hx.1], by linarith [hx.2]⟩
      (fun e => hx0 (by linarith))
  · intro η hη
    obtain ⟨δ, hδ, h⟩ := hrem η hη
    refine ⟨δ, hδ, fun t x ht htδ hx hxI => ?_⟩
    have h3 := h t x ht htδ hx ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
    rw [add_comm c x] at h3
    exact h3

/-! ## The simultaneous chord replacement -/

lemma chordReplAt_of_le (g : ℝ → ℝ) {c β : ℝ} (hβ : 0 < β) {x : ℝ} (hx : β ≤ |x - c|) :
    chordReplAt g c β x = g x := by
  unfold chordReplAt
  rw [chordRepl_of_le _ hβ hx]
  simp

lemma chordReplAt_continuousOn {g : ℝ → ℝ} {ℓ rI c β : ℝ} (hβ : 0 < β) (h1 : ℓ ≤ c - β)
    (h2 : c + β ≤ rI) (hg : ContinuousOn g (Icc ℓ rI)) :
    ContinuousOn (chordReplAt g c β) (Icc ℓ rI) := by
  have hg' : ContinuousOn (fun y => g (y + c)) (Icc (ℓ - c) (rI - c)) :=
    hg.comp (continuous_id.add continuous_const).continuousOn
      (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have h3 := chordRepl_continuousOn hβ (by linarith) (by linarith) hg'
  exact h3.comp (continuous_id.sub continuous_const).continuousOn
    (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)

/-- On the window of contact `j` only the `j`-th chord acts. -/
lemma multiChordRepl_window {g : ℝ → ℝ} {n : ℕ} {c β : Fin n → ℝ} {ρ : ℝ}
    (hβ : ∀ j, 0 < β j) (hβρ : ∀ j, β j ≤ ρ) (hsep : ∀ j k, j ≠ k → 2 * ρ < |c j - c k|)
    (j : Fin n) {x : ℝ} (hx : |x - c j| ≤ ρ) :
    multiChordRepl g c β x = chordReplAt g (c j) (β j) x := by
  unfold multiChordRepl
  rw [Finset.sum_eq_single j]
  · ring
  · intro k _ hkj
    have hk : β k ≤ |x - c k| := by
      by_contra hlt
      push Not at hlt
      have h1 := abs_sub_le_of hx hlt.le
      linarith [hsep j k (Ne.symm hkj), hβρ k]
    rw [chordReplAt_of_le g (hβ k) hk, sub_self]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- Away from all chord intervals nothing changes. -/
lemma multiChordRepl_far {g : ℝ → ℝ} {n : ℕ} {c β : Fin n → ℝ} (hβ : ∀ j, 0 < β j) {x : ℝ}
    (hx : ∀ j, β j ≤ |x - c j|) : multiChordRepl g c β x = g x := by
  unfold multiChordRepl
  rw [Finset.sum_eq_zero, add_zero]
  intro j _
  rw [chordReplAt_of_le g (hβ j) (hx j), sub_self]

/-- Disjoint chords: the loss of the simultaneous chord replacement is the sum of the
single-chord losses on the windows. -/
lemma sqLoss_multiChordRepl {g : ℝ → ℝ} {ℓ rI ρ : ℝ} {n : ℕ} {c β : Fin n → ℝ} (hρ : 0 < ρ)
    (hw : ∀ j, ℓ < c j - ρ ∧ c j + ρ < rI) (hsep : ∀ j k, j ≠ k → 2 * ρ < |c j - c k|)
    (hℓr : ℓ ≤ rI) (hβ : ∀ j, 0 < β j) (hβρ : ∀ j, β j < ρ)
    (hg : ContinuousOn g (Icc ℓ rI)) :
    sqLoss g ℓ rI (multiChordRepl g c β)
      = ∑ j, sqLoss (fun x => g (x + c j)) (-ρ) ρ (chordRepl (fun x => g (x + c j)) (β j)) := by
  have hsupp : ∀ j x, chordReplAt g (c j) (β j) x - g x ≠ 0 → |x - c j| < β j := by
    intro j x h
    by_contra hh
    push Not at hh
    exact h (by rw [chordReplAt_of_le g (hβ j) hh, sub_self])
  have hpt : ∀ x, (multiChordRepl g c β x - g x) ^ 2
      = ∑ j, (chordReplAt g (c j) (β j) x - g x) ^ 2 := by
    intro x
    have e : multiChordRepl g c β x - g x = ∑ j, (chordReplAt g (c j) (β j) x - g x) := by
      unfold multiChordRepl; ring
    rw [e]
    by_cases hex : ∃ j, chordReplAt g (c j) (β j) x - g x ≠ 0
    · obtain ⟨j, hj⟩ := hex
      have hz : ∀ k, k ≠ j → chordReplAt g (c k) (β k) x - g x = 0 := by
        intro k hkj
        by_contra hk
        have h1 := abs_sub_le_of (hsupp j x hj).le (hsupp k x hk).le
        linarith [hsep j k (Ne.symm hkj), hβρ j, hβρ k]
      rw [Finset.sum_eq_single j (fun k _ hk => hz k hk)
          (fun h => absurd (Finset.mem_univ j) h),
        Finset.sum_eq_single j (fun k _ hk => by rw [hz k hk]; ring)
          (fun h => absurd (Finset.mem_univ j) h)]
    · push Not at hex
      simp [hex]
  have hcont : ∀ j, ContinuousOn (fun x => (chordReplAt g (c j) (β j) x - g x) ^ 2)
      (Icc ℓ rI) := fun j =>
    ((chordReplAt_continuousOn (hβ j) (by linarith [(hw j).1, hβρ j])
      (by linarith [(hw j).2, hβρ j]) hg).sub hg).pow 2
  unfold sqLoss
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum
    (fun j _ => (hcont j).intervalIntegrable_of_Icc hℓr)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_eq_window hρ (hw j).1 (hw j).2 (fun x hx => ?_), window_shift]
  · simp [chordReplAt]
  · rw [chordReplAt_of_le g (hβ j) ((hβρ j).le.trans hx), sub_self]
    simp

/-- Lower bound: restrict the loss integral to the disjoint windows. -/
lemma sum_window_sqLoss_le {g h : ℝ → ℝ} {ℓ rI ρ : ℝ} {n : ℕ} {c : Fin n → ℝ} (hρ : 0 < ρ)
    (hw : ∀ j, ℓ < c j - ρ ∧ c j + ρ < rI) (hsep : ∀ j k, j ≠ k → 2 * ρ < |c j - c k|)
    (hℓr : ℓ ≤ rI) (hg : ContinuousOn g (Icc ℓ rI)) (hh : ContinuousOn h (Icc ℓ rI)) :
    ∑ j, sqLoss (fun x => g (x + c j)) (-ρ) ρ (fun x => h (x + c j)) ≤ sqLoss g ℓ rI h := by
  unfold sqLoss
  have h1 := sum_window_integral_le hρ hw hsep hℓr (F := fun x => (h x - g x) ^ 2)
    (((hh.sub hg).pow 2).intervalIntegrable_of_Icc hℓr) (fun x => sq_nonneg _)
  simp_rw [window_shift] at h1
  exact h1

/-! ## Two-sided bounds for small t -/

set_option maxHeartbeats 1600000 in
/-- For every `ε ∈ (0,1)`, for all sufficiently small `t > 0`: the simultaneous chord replacement
is feasible, and `(1-ε) L_t ≤ E_2(t) ≤ loss(chords) ≤ (1+ε) L_t` with
`L_t = (∑ j, α_j² σ_j E_{m,2}) t^(2+5/(2m))`. -/
lemma multi_bounds_eps {f f' q : ℝ → ℝ → ℝ} {ℓ rI t0 : ℝ} {m n : ℕ} (hn : 0 < n)
    {c κ lam : Fin n → ℝ} (hc : StrictMono c) (hcI : ∀ j, c j ∈ Ioo ℓ rI)
    (ht0 : 0 < t0) (hm : 1 ≤ m) (hκ : ∀ j, 0 < κ j) (hlam : ∀ j, 0 < lam j)
    (hf : ContinuousOn (Function.uncurry f) (Ico 0 t0 ×ˢ Icc ℓ rI))
    (hf' : ContinuousOn (Function.uncurry f') (Ico 0 t0 ×ˢ Icc ℓ rI))
    (hq : ContinuousOn (Function.uncurry q) (Ico 0 t0 ×ˢ Icc ℓ rI))
    (hderiv : ∀ t ∈ Ico 0 t0, ∀ x ∈ Icc ℓ rI, HasDerivWithinAt (f t) (f' t x) (Icc ℓ rI) x)
    (hderiv2 : ∀ t ∈ Ico 0 t0, ∀ x ∈ Icc ℓ rI, HasDerivWithinAt (f' t) (q t x) (Icc ℓ rI) x)
    (hqpos : ∀ x ∈ Icc ℓ rI, (∀ j, x ≠ c j) → 0 < q 0 x)
    (hrem : ∀ j, ∀ η > 0, ∃ δ ∈ Ioo 0 t0, ∀ t x : ℝ, 0 ≤ t → t < δ → |x| < δ →
      c j + x ∈ Icc ℓ rI →
      |q t (c j + x) - (-(κ j) * t + lam j * x ^ (2 * m))| ≤ η * (t + |x| ^ (2 * m)))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ t1 > 0, ∀ t, 0 < t → t < t1 →
      multiChordRepl (f t) c (fun j => b2 m * rScale m (κ j) (lam j) t) ∈ convexClass ℓ rI ∧
      (1 - ε) * ((∑ j, lawCoeff m (κ j) (lam j)) * t ^ (2 + 5 / (2 * (m : ℝ))))
        ≤ E2 f ℓ rI t ∧
      E2 f ℓ rI t
        ≤ sqLoss (f t) ℓ rI (multiChordRepl (f t) c (fun j => b2 m * rScale m (κ j) (lam j) t)) ∧
      sqLoss (f t) ℓ rI (multiChordRepl (f t) c (fun j => b2 m * rScale m (κ j) (lam j) t))
        ≤ (1 + ε) * ((∑ j, lawCoeff m (κ j) (lam j)) * t ^ (2 + 5 / (2 * (m : ℝ)))) := by
  obtain ⟨ρ, hρ, hw, hsep⟩ := exists_sep hc hcI
  have j0 : Fin n := ⟨0, hn⟩
  have hℓr : ℓ ≤ rI := by linarith [(hcI j0).1, (hcI j0).2]
  -- each contact, translated, on a window of radius `ρ' ≤ ρ`
  have Hgen : ∀ ρ', 0 < ρ' → ρ' ≤ ρ → ∀ j,
      ContactHyp (fun t x => f t (x + c j)) (fun t x => f' t (x + c j))
        (fun t x => q t (x + c j)) (-ρ') ρ' t0 (κ j) (lam j) m := by
    intro ρ' hρ' hle j
    refine contactHyp_translate ht0 hm (hκ j) (hlam j) hρ' (by linarith [(hw j).1])
      (by linarith [(hw j).2]) hf hf' hq hderiv hderiv2 ?_ (hrem j)
    intro x hx hxc
    apply hqpos x ⟨by linarith [hx.1, (hw j).1], by linarith [hx.2, (hw j).2]⟩
    intro k hxk
    by_cases hjk : j = k
    · subst hjk; exact hxc hxk
    · have h1 := hsep j k hjk
      rw [← hxk] at h1
      have h2 : |c j - x| ≤ ρ := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
      linarith
  have H := Hgen ρ hρ le_rfl
  have H2 := Hgen (ρ / 2) (by linarith) (by linarith)
  choose ta hta hba using fun j => bounds_eps (H j) hε hε1
  choose tb htb hbb using fun j => eventually_control (H2 j) one_pos
  obtain ⟨t1a, ht1a, hlta⟩ := exists_pos_lt_of_finite ta hta
  obtain ⟨t1b, ht1b, hltb⟩ := exists_pos_lt_of_finite tb htb
  -- positivity of `q_t` away from the contacts
  set Sfar : Set ℝ := Icc ℓ rI ∩ ⋂ j, {x | ρ / 2 ≤ |x - c j|} with hSfar
  have hScomp : IsCompact Sfar :=
    isCompact_Icc.inter_right
      (isClosed_iInter fun j => isClosed_le continuous_const (by fun_prop))
  obtain ⟨t2, ht2, hfar⟩ := pos_on_compact ht0 hq hScomp inter_subset_left
    (fun x hx => hqpos x hx.1 (fun j hxj => by
      have h1 : ρ / 2 ≤ |x - c j| := mem_iInter.mp hx.2 j
      rw [hxj, sub_self, abs_zero] at h1
      linarith))
  refine ⟨min (min t1a t1b) t2, lt_min (lt_min ht1a ht1b) ht2, fun t ht htt => ?_⟩
  have hta' : ∀ j, t < ta j := fun j =>
    (htt.trans_le ((min_le_left _ _).trans (min_le_left _ _))).trans (hlta j)
  have htb' : ∀ j, t < tb j := fun j =>
    (htt.trans_le ((min_le_left _ _).trans (min_le_right _ _))).trans (hltb j)
  have htt2 : t < t2 := htt.trans_le (min_le_right _ _)
  have hb := b2_mem m hm
  have hβ : ∀ j, 0 < b2 m * rScale m (κ j) (lam j) t := fun j =>
    mul_pos (by linarith [hb.1]) (scales_of_pos hm (hκ j) (hlam j) ht).hr
  have hβρ2 : ∀ j, b2 m * rScale m (κ j) (lam j) t < ρ / 2 := by
    intro j
    obtain ⟨-, h2, -, -⟩ := hbb j t ht (htb' j)
    have hr := (scales_of_pos hm (hκ j) (hlam j) ht).hr
    have h3 : (b2 m + 1) * rScale m (κ j) (lam j) t ≤ ρ / 2 := h2.trans (min_le_right _ _)
    have e : (b2 m + 1) * rScale m (κ j) (lam j) t
        = b2 m * rScale m (κ j) (lam j) t + rScale m (κ j) (lam j) t := by ring
    linarith
  have htmem : t ∈ Ico 0 t0 := ⟨ht.le, (hbb j0 t ht (htb' j0)).1⟩
  have hB := fun j => hba j t ht (hta' j)
  generalize hβdef : (fun j => b2 m * rScale m (κ j) (lam j) t) = β at *
  have hβ' : ∀ j, 0 < β j := fun j => by rw [← hβdef]; exact hβ j
  have hβρ' : ∀ j, β j < ρ / 2 := fun j => by rw [← hβdef]; exact hβρ2 j
  have hBc : ∀ j, ConvexOn ℝ (Icc (-ρ) ρ) (chordRepl (fun x => f t (x + c j)) (β j)) :=
    fun j => by rw [← hβdef]; exact (hB j).1.2
  have hBup : ∀ j, sqLoss (fun x => f t (x + c j)) (-ρ) ρ
      (chordRepl (fun x => f t (x + c j)) (β j))
        ≤ (1 + ε) * (lawCoeff m (κ j) (lam j) * t ^ (2 + 5 / (2 * (m : ℝ)))) := fun j => by
    have h3 := (hB j).2.2.2
    rw [scale_eq_law hm _ _ t ht] at h3
    rw [← hβdef]; exact h3
  have hBlow : ∀ j, (1 - ε) * (lawCoeff m (κ j) (lam j) * t ^ (2 + 5 / (2 * (m : ℝ))))
      ≤ E2 (fun t x => f t (x + c j)) (-ρ) ρ t := fun j => by
    have h3 := (hB j).2.1
    rw [scale_eq_law hm _ _ t ht] at h3
    exact h3
  have hgc : ContinuousOn (f t) (Icc ℓ rI) := fun x hx =>
    (hderiv t htmem x hx).continuousWithinAt
  -- feasibility
  have hfeas : multiChordRepl (f t) c β ∈ convexClass ℓ rI := by
    constructor
    · exact hgc.add (continuousOn_finsetSum _ fun j _ =>
        (chordReplAt_continuousOn (hβ' j) (by linarith [(hw j).1, hβρ' j])
          (by linarith [(hw j).2, hβρ' j]) hgc).sub hgc)
    · apply convexOn_of_local hℓr (δ := ρ / 4) (by linarith)
      intro x hx
      by_cases hnear : ∃ j, |x - c j| ≤ 3 * ρ / 4
      · obtain ⟨j, hj⟩ := hnear
        have h1 := convexOn_shift (hBc j) (-c j)
        obtain ⟨a1, a2⟩ := abs_le.mp hj
        refine (h1.subset ?_ (convex_Icc _ _)).congr ?_
        · intro y hy
          have hy1 := (max_le_iff.mp hy.1).2
          have hy2 := (le_min_iff.mp hy.2).2
          exact ⟨by linarith, by linarith⟩
        · intro y hy
          have hy1 := (max_le_iff.mp hy.1).2
          have hy2 := (le_min_iff.mp hy.2).2
          have hyj : |y - c j| ≤ ρ := abs_le.mpr ⟨by linarith, by linarith⟩
          rw [multiChordRepl_window hβ' (fun k => by linarith [hβρ' k]) hsep j hyj]
          simp [chordReplAt, sub_eq_add_neg]
      · push Not at hnear
        have hJ : ∀ y ∈ Icc (max ℓ (x - ρ / 4)) (min rI (x + ρ / 4)),
            y ∈ Icc ℓ rI ∧ ∀ j, ρ / 2 ≤ |y - c j| := by
          intro y hy
          refine ⟨⟨(max_le_iff.mp hy.1).1, (le_min_iff.mp hy.2).1⟩, fun j => ?_⟩
          by_contra hlt
          push Not at hlt
          have h5 : |y - x| ≤ ρ / 4 :=
            abs_le.mpr ⟨by linarith [(max_le_iff.mp hy.1).2], by linarith [(le_min_iff.mp hy.2).2]⟩
          have h6 := abs_sub_le_of h5 hlt.le
          linarith [hnear j]
        have hsubJ : Icc (max ℓ (x - ρ / 4)) (min rI (x + ρ / 4)) ⊆ Icc ℓ rI :=
          fun y hy => (hJ y hy).1
        have hconv : ConvexOn ℝ (Icc (max ℓ (x - ρ / 4)) (min rI (x + ρ / 4))) (f t) :=
          convexOn_of_hasDerivWithinAt2_Icc
            (fun y hy => (hderiv t htmem y (hsubJ hy)).mono hsubJ)
            (fun y hy => (hderiv2 t htmem y (hsubJ hy)).mono hsubJ)
            (fun y hy => (hfar t ht.le htt2 y
              ⟨(hJ y (Ioo_subset_Icc_self hy)).1,
                mem_iInter.mpr (hJ y (Ioo_subset_Icc_self hy)).2⟩).le)
        exact hconv.congr fun y hy =>
          (multiChordRepl_far hβ' fun j => by linarith [hβρ' j, (hJ y hy).2 j]).symm
  have hbdd : BddBelow (sqLoss (f t) ℓ rI '' convexClass ℓ rI) :=
    ⟨0, by
      rintro _ ⟨h, -, rfl⟩
      exact intervalIntegral.integral_nonneg hℓr fun x _ => sq_nonneg _⟩
  -- lower bound
  have hlow : ∀ h ∈ convexClass ℓ rI,
      (1 - ε) * ((∑ j, lawCoeff m (κ j) (lam j)) * t ^ (2 + 5 / (2 * (m : ℝ))))
        ≤ sqLoss (f t) ℓ rI h := by
    intro h hh
    refine le_trans ?_ (sum_window_sqLoss_le hρ hw hsep hℓr hgc hh.1)
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hmem : (fun x => h (x + c j)) ∈ convexClass (-ρ) ρ :=
      ⟨hh.1.comp (continuous_id.add continuous_const).continuousOn
          (fun y hy => ⟨by linarith [hy.1, (hw j).1], by linarith [hy.2, (hw j).2]⟩),
        (convexOn_shift hh.2 (c j)).subset
          (fun y hy => ⟨by linarith [hy.1, (hw j).1], by linarith [hy.2, (hw j).2]⟩)
          (convex_Icc _ _)⟩
    have hbddj : BddBelow (sqLoss (fun x => f t (x + c j)) (-ρ) ρ '' convexClass (-ρ) ρ) :=
      ⟨0, by
        rintro _ ⟨k, -, rfl⟩
        exact intervalIntegral.integral_nonneg (by linarith) fun x _ => sq_nonneg _⟩
    have h2 : E2 (fun t x => f t (x + c j)) (-ρ) ρ t
        ≤ sqLoss (fun x => f t (x + c j)) (-ρ) ρ (fun x => h (x + c j)) :=
      csInf_le hbddj (mem_image_of_mem _ hmem)
    exact (hBlow j).trans h2
  -- upper bound
  have hup : sqLoss (f t) ℓ rI (multiChordRepl (f t) c β)
      ≤ (1 + ε) * ((∑ j, lawCoeff m (κ j) (lam j)) * t ^ (2 + 5 / (2 * (m : ℝ)))) := by
    rw [sqLoss_multiChordRepl hρ hw hsep hℓr hβ' (fun j => by linarith [hβρ' j]) hgc,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hBup j
  exact ⟨hfeas,
    le_csInf ⟨_, mem_image_of_mem _ hfeas⟩ (by rintro _ ⟨h, hh, rfl⟩; exact hlow h hh),
    csInf_le hbdd (mem_image_of_mem _ hfeas), hup⟩

/-! ## The remark after Theorem 1 -/

/-- **Remark after Theorem 1.** For finitely many separated interior contacts satisfying
hypothesis (4) locally with the same `m`, the leading coefficients of eq. (9) add:
`E_2(t) ~ (∑ j, α_j² σ_j E_{m,2}) t^(2 + 5/(2m))` as `t → 0+`.  Moreover the simultaneous chord
replacement on the disjoint intervals `[c j - b_{m,2} r_{t,j}, c j + b_{m,2} r_{t,j}]` is feasible
for all sufficiently small `t > 0` and attains the leading loss. -/
theorem theorem1_multi {f f' q : ℝ → ℝ → ℝ} {ℓ rI t0 : ℝ} {m n : ℕ} (hn : 0 < n)
    {c κ lam : Fin n → ℝ} (hc : StrictMono c) (hcI : ∀ j, c j ∈ Ioo ℓ rI)
    (ht0 : 0 < t0) (hm : 1 ≤ m) (hκ : ∀ j, 0 < κ j) (hlam : ∀ j, 0 < lam j)
    (hf : ContinuousOn (Function.uncurry f) (Ico 0 t0 ×ˢ Icc ℓ rI))
    (hf' : ContinuousOn (Function.uncurry f') (Ico 0 t0 ×ˢ Icc ℓ rI))
    (hq : ContinuousOn (Function.uncurry q) (Ico 0 t0 ×ˢ Icc ℓ rI))
    (hderiv : ∀ t ∈ Ico 0 t0, ∀ x ∈ Icc ℓ rI, HasDerivWithinAt (f t) (f' t x) (Icc ℓ rI) x)
    (hderiv2 : ∀ t ∈ Ico 0 t0, ∀ x ∈ Icc ℓ rI, HasDerivWithinAt (f' t) (q t x) (Icc ℓ rI) x)
    (hqpos : ∀ x ∈ Icc ℓ rI, (∀ j, x ≠ c j) → 0 < q 0 x)
    (hrem : ∀ j, ∀ η > 0, ∃ δ ∈ Ioo 0 t0, ∀ t x : ℝ, 0 ≤ t → t < δ → |x| < δ →
      c j + x ∈ Icc ℓ rI →
      |q t (c j + x) - (-(κ j) * t + lam j * x ^ (2 * m))| ≤ η * (t + |x| ^ (2 * m))) :
    Tendsto (fun t => E2 f ℓ rI t
        / ((∑ j, lawCoeff m (κ j) (lam j)) * t ^ (2 + 5 / (2 * (m : ℝ))))) (𝓝[>] 0) (𝓝 1) ∧
    (∀ᶠ t in 𝓝[>] 0,
      multiChordRepl (f t) c (fun j => b2 m * rScale m (κ j) (lam j) t) ∈ convexClass ℓ rI) ∧
    Tendsto (fun t =>
        sqLoss (f t) ℓ rI (multiChordRepl (f t) c (fun j => b2 m * rScale m (κ j) (lam j) t))
        / ((∑ j, lawCoeff m (κ j) (lam j)) * t ^ (2 + 5 / (2 * (m : ℝ))))) (𝓝[>] 0) (𝓝 1) := by
  have hbnd := fun ε (hε : 0 < ε) (hε1 : ε < 1) =>
    multi_bounds_eps hn hc hcI ht0 hm hκ hlam hf hf' hq hderiv hderiv2 hqpos hrem hε hε1
  haveI : NeZero n := ⟨hn.ne'⟩
  have hsum : 0 < ∑ j, lawCoeff m (κ j) (lam j) :=
    Finset.sum_pos (fun j _ => lawCoeff_pos hm (hκ j) (hlam j)) Finset.univ_nonempty
  have hL : ∀ t : ℝ, 0 < t →
      0 < (∑ j, lawCoeff m (κ j) (lam j)) * t ^ (2 + 5 / (2 * (m : ℝ))) :=
    fun t ht => mul_pos hsum (Real.rpow_pos_of_pos ht _)
  refine ⟨?_, ?_, ?_⟩
  · apply tendsto_ratio_of_bounds hL
    intro ε hε hε1
    obtain ⟨t1, ht1, hb⟩ := hbnd ε hε hε1
    refine ⟨t1, ht1, fun t ht htt1 => ?_⟩
    obtain ⟨-, h1, h2, h3⟩ := hb t ht htt1
    exact ⟨h1, h2.trans h3⟩
  · obtain ⟨t1, ht1, hb⟩ := hbnd (1 / 2) (by norm_num) (by norm_num)
    filter_upwards [Ioo_mem_nhdsGT ht1] with t ht
    exact (hb t ht.1 ht.2).1
  · apply tendsto_ratio_of_bounds hL
    intro ε hε hε1
    obtain ⟨t1, ht1, hb⟩ := hbnd ε hε hε1
    refine ⟨t1, ht1, fun t ht htt1 => ?_⟩
    obtain ⟨-, h1, h2, h3⟩ := hb t ht htt1
    exact ⟨h1.trans h2, h3⟩

/-- **Remark after Theorem 1, quadratic contacts (`m = 1`).** The coefficients of eq. (10) add:
`E_2(t) ~ (∑ j, (80 √5 / 567) κ_j^(9/2) / λ_j^(5/2)) t^(9/2)`. -/
theorem theorem1_multi_ninehalf {f f' q : ℝ → ℝ → ℝ} {ℓ rI t0 : ℝ} {n : ℕ} (hn : 0 < n)
    {c κ lam : Fin n → ℝ} (hc : StrictMono c) (hcI : ∀ j, c j ∈ Ioo ℓ rI)
    (ht0 : 0 < t0) (hκ : ∀ j, 0 < κ j) (hlam : ∀ j, 0 < lam j)
    (hf : ContinuousOn (Function.uncurry f) (Ico 0 t0 ×ˢ Icc ℓ rI))
    (hf' : ContinuousOn (Function.uncurry f') (Ico 0 t0 ×ˢ Icc ℓ rI))
    (hq : ContinuousOn (Function.uncurry q) (Ico 0 t0 ×ˢ Icc ℓ rI))
    (hderiv : ∀ t ∈ Ico 0 t0, ∀ x ∈ Icc ℓ rI, HasDerivWithinAt (f t) (f' t x) (Icc ℓ rI) x)
    (hderiv2 : ∀ t ∈ Ico 0 t0, ∀ x ∈ Icc ℓ rI, HasDerivWithinAt (f' t) (q t x) (Icc ℓ rI) x)
    (hqpos : ∀ x ∈ Icc ℓ rI, (∀ j, x ≠ c j) → 0 < q 0 x)
    (hrem : ∀ j, ∀ η > 0, ∃ δ ∈ Ioo 0 t0, ∀ t x : ℝ, 0 ≤ t → t < δ → |x| < δ →
      c j + x ∈ Icc ℓ rI →
      |q t (c j + x) - (-(κ j) * t + lam j * x ^ (2 * 1))| ≤ η * (t + |x| ^ (2 * 1))) :
    Tendsto (fun t => E2 f ℓ rI t
      / ((∑ j, 80 * Real.sqrt 5 / 567 * (κ j ^ (9 / 2 : ℝ) / lam j ^ (5 / 2 : ℝ)))
          * t ^ (9 / 2 : ℝ))) (𝓝[>] 0) (𝓝 1) := by
  have h := (theorem1_multi (m := 1) hn hc hcI ht0 le_rfl hκ hlam hf hf' hq hderiv hderiv2
    hqpos hrem).1
  have e1 : ∀ j, lawCoeff 1 (κ j) (lam j)
      = 80 * Real.sqrt 5 / 567 * (κ j ^ (9 / 2 : ℝ) / lam j ^ (5 / 2 : ℝ)) :=
    fun j => coeff_ninehalf (κ j) (lam j) (hκ j) (hlam j)
  have e2 : (2 + 5 / (2 * ((1 : ℕ) : ℝ))) = (9 / 2 : ℝ) := by norm_num
  simp only [e1] at h
  rw [e2] at h
  exact h

end

end PredictConvexFitLoss

#print axioms PredictConvexFitLoss.theorem1_multi
#print axioms PredictConvexFitLoss.theorem1_multi_ninehalf
