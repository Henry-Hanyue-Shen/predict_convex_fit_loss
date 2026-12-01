/-
The "sine replacement" of a positive periodic function with `g'' + g ≥ 0`
off the arc and upward derivative jumps at `±β` is a support function
(`sineRepl_mem_supportClass`).  Everything in this file is proved.
-/
import PredictConvexFitLoss.SupportFunctions

open Set
open scoped Real

namespace PredictConvexFitLoss

/-! ## Trigonometric identities for sinusoids -/

/-- Three-point identity for the sinusoid `T φ = a cos (φ - θ) + b sin (φ - θ)`. -/
lemma sinusoid_id (a b θ c e φ : ℝ) :
    (a * Real.cos (φ - θ) + b * Real.sin (φ - θ)) * Real.sin (e - c)
      = (a * Real.cos (c - θ) + b * Real.sin (c - θ)) * Real.sin (e - φ)
        + (a * Real.cos (e - θ) + b * Real.sin (e - θ)) * Real.sin (φ - c) := by
  have key : ∀ x y z : ℝ, (a * Real.cos x + b * Real.sin x) * Real.sin (y - z)
      = (a * Real.cos z + b * Real.sin z) * Real.sin (y - x)
        + (a * Real.cos y + b * Real.sin y) * Real.sin (x - z) := by
    intro x y z
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]
    ring
  have h := key (φ - θ) (e - θ) (c - θ)
  have h1 : (e - θ) - (c - θ) = e - c := by ring
  have h2 : (e - θ) - (φ - θ) = e - φ := by ring
  have h3 : (φ - θ) - (c - θ) = φ - c := by ring
  rw [h1, h2, h3] at h
  exact h

/-- A sinusoid that is `≤ 0` at `c` and `e` with `e - c < π` is `≤ 0` on `[c, e]`. -/
lemma sinusoid_nonpos {a b θ c e φ : ℝ}
    (hc : a * Real.cos (c - θ) + b * Real.sin (c - θ) ≤ 0)
    (he : a * Real.cos (e - θ) + b * Real.sin (e - θ) ≤ 0)
    (hcφ : c ≤ φ) (hφe : φ ≤ e) (hec : e - c < π) :
    a * Real.cos (φ - θ) + b * Real.sin (φ - θ) ≤ 0 := by
  rcases eq_or_lt_of_le (hcφ.trans hφe) with h | h
  · have h' : φ = c := le_antisymm (h ▸ hφe) hcφ
    rw [h']; exact hc
  · have h1 : 0 < Real.sin (e - c) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hec
    have h2 : 0 ≤ Real.sin (e - φ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have h3 : 0 ≤ Real.sin (φ - c) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hid := sinusoid_id a b θ c e φ
    by_contra hne
    rw [not_le] at hne
    have p1 := mul_pos hne h1
    have p2 := mul_nonneg (neg_nonneg.mpr hc) h2
    have p3 := mul_nonneg (neg_nonneg.mpr he) h3
    linarith

/-- The tangent sinusoid of a sinusoid is the sinusoid itself. -/
lemma sinusoid_tangent (A B θ φ : ℝ) :
    (A * Real.cos θ + B * Real.sin θ) * Real.cos (φ - θ)
        + (-A * Real.sin θ + B * Real.cos θ) * Real.sin (φ - θ)
      = A * Real.cos φ + B * Real.sin φ := by
  rw [Real.cos_sub, Real.sin_sub]
  linear_combination (A * Real.cos φ + B * Real.sin φ) * Real.cos_sq_add_sin_sq θ

/-! ## Sturm comparison -/

/-- Sturm comparison: if `w'' + w ≥ 0` between `c` and `ψ`, `|ψ - c| ≤ π`, then `w` lies above
its tangent sinusoid at `c`. -/
lemma sturm_tangent {w w' w'' : ℝ → ℝ} (hd : ∀ τ, HasDerivAt w (w' τ) τ)
    (hd2 : ∀ τ, HasDerivAt w' (w'' τ) τ) {c ψ : ℝ} (hπ : |ψ - c| ≤ π)
    (hq : ∀ τ ∈ Set.uIcc c ψ, 0 ≤ w'' τ + w τ) :
    w c * Real.cos (ψ - c) + w' c * Real.sin (ψ - c) ≤ w ψ := by
  have hYd : ∀ τ, HasDerivAt (fun τ => w τ * Real.cos (ψ - τ) + w' τ * Real.sin (ψ - τ))
      ((w'' τ + w τ) * Real.sin (ψ - τ)) τ := by
    intro τ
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
  have hab := abs_le.mp hπ
  rcases le_total c ψ with h | h
  · have hm : MonotoneOn (fun τ => w τ * Real.cos (ψ - τ) + w' τ * Real.sin (ψ - τ))
        (Set.Icc c ψ) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc c ψ)
      · exact fun x _ => (hYd x).continuousAt.continuousWithinAt
      · exact fun x _ => (hYd x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hYd x).deriv]
        apply mul_nonneg (hq x (by rw [Set.uIcc_of_le h]; exact ⟨hx.1.le, hx.2.le⟩))
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.2]) (by linarith [hx.1])
    have key := hm (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
    simpa using key
  · have hm : AntitoneOn (fun τ => w τ * Real.cos (ψ - τ) + w' τ * Real.sin (ψ - τ))
        (Set.Icc ψ c) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc ψ c)
      · exact fun x _ => (hYd x).continuousAt.continuousWithinAt
      · exact fun x _ => (hYd x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hYd x).deriv]
        apply mul_nonpos_of_nonneg_of_nonpos
          (hq x (by rw [Set.uIcc_of_ge h]; exact ⟨hx.1.le, hx.2.le⟩))
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hx.1]) (by linarith [hx.2])
    have key := hm (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
    simpa using key

/-! ## From the tangent inequality to the support class -/

/-- The intersection of the half-planes `z · (cos φ, sin φ) ≤ s φ`. -/
def tanSet (s : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {z | ∀ φ, z.1 * Real.cos φ + z.2 * Real.sin φ ≤ s φ}

lemma mem_tanSet {s : ℝ → ℝ} {z : ℝ × ℝ} :
    z ∈ tanSet s ↔ ∀ φ, z.1 * Real.cos φ + z.2 * Real.sin φ ≤ s φ := Iff.rfl

/-- A nonnegative function satisfying the tangent inequality at every point is a support
function of a compact convex set containing the origin. -/
lemma mem_supportClass_of_tangent {s : ℝ → ℝ} (hs0 : ∀ θ, 0 ≤ s θ)
    (hT : ∀ θ, ∃ σ, ∀ φ, s θ * Real.cos (φ - θ) + σ * Real.sin (φ - θ) ≤ s φ) :
    s ∈ supportClass := by
  have hclosed : IsClosed (tanSet s) := by
    have : tanSet s = ⋂ φ, {z : ℝ × ℝ | z.1 * Real.cos φ + z.2 * Real.sin φ ≤ s φ} := by
      ext z; simp [tanSet]
    rw [this]
    exact isClosed_iInter fun φ => isClosed_le (continuous_proj _ _) continuous_const
  have hsub : tanSet s ⊆ Set.Icc (-s π) (s 0) ×ˢ Set.Icc (-s (-(π / 2))) (s (π / 2)) := by
    intro z hz
    have h0 := hz 0
    have h1 := hz π
    have h2 := hz (π / 2)
    have h3 := hz (-(π / 2))
    rw [Real.cos_zero, Real.sin_zero] at h0
    rw [Real.cos_pi, Real.sin_pi] at h1
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two] at h2
    rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two] at h3
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hcompact : IsCompact (tanSet s) :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub
  have hconv : Convex ℝ (tanSet s) := by
    intro x hx y hy a b ha hb hab
    rw [mem_tanSet]
    intro φ
    have h1 := mul_le_mul_of_nonneg_left (hx φ) ha
    have h2 := mul_le_mul_of_nonneg_left (hy φ) hb
    have h3 : a * s φ + b * s φ = s φ := by rw [← add_mul, hab, one_mul]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linarith
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ tanSet s := by
    rw [mem_tanSet]
    intro φ
    simpa using hs0 φ
  refine ⟨tanSet s, hcompact, hconv, h00, ?_⟩
  funext θ
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := hT θ
    have hmem : (s θ * Real.cos θ - σ * Real.sin θ, s θ * Real.sin θ + σ * Real.cos θ)
        ∈ tanSet s := by
      rw [mem_tanSet]
      intro φ
      have := hσ φ
      rw [Real.cos_sub, Real.sin_sub] at this
      simp only
      linarith
    have hle := le_csSup (bddAbove_proj hcompact (Real.cos θ) (Real.sin θ))
      ⟨_, hmem, rfl⟩
    have e : (s θ * Real.cos θ - σ * Real.sin θ) * Real.cos θ
        + (s θ * Real.sin θ + σ * Real.cos θ) * Real.sin θ = s θ := by
      linear_combination (s θ) * Real.cos_sq_add_sin_sq θ
    simp only at hle
    rw [e] at hle
    exact hle
  · apply csSup_le (Set.Nonempty.image _ ⟨_, h00⟩)
    rintro _ ⟨z, hz, rfl⟩
    exact hz θ

/-! ## Representatives modulo `2π` -/

lemma exists_rep (a φ : ℝ) : ∃ k : ℤ, φ + k * (2 * π) ∈ Set.Ico a (a + 2 * π) := by
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos φ a
  exact ⟨k, by simpa using hk⟩

/-! ## The core comparison for `w = g - L` on `[β, 2π - β]` -/

/-- `w ≥ 0` on `[β, 2π - β]` when `w'' + w ≥ 0` there, `w` vanishes at the endpoints with
`w' β ≥ 0` and `w' (2π - β) ≤ 0`. -/
lemma core_nonneg {w w' w'' : ℝ → ℝ} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2)
    (hd : ∀ τ, HasDerivAt w (w' τ) τ) (hd2 : ∀ τ, HasDerivAt w' (w'' τ) τ)
    (hq : ∀ τ ∈ Set.Icc β (2 * π - β), 0 ≤ w'' τ + w τ)
    (h0 : w β = 0) (h1 : w (2 * π - β) = 0) (h0' : 0 ≤ w' β) (h1' : w' (2 * π - β) ≤ 0)
    {φ : ℝ} (hφ1 : β ≤ φ) (hφ2 : φ ≤ 2 * π - β) : 0 ≤ w φ := by
  have hpi := Real.pi_pos
  rcases le_total φ (β + π) with h | h
  · have hst := sturm_tangent hd hd2 (c := β) (ψ := φ)
      (by rw [abs_le]; constructor <;> linarith)
      (fun τ hτ => hq τ (by
        rw [Set.uIcc_of_le hφ1] at hτ; exact ⟨hτ.1, by linarith [hτ.2]⟩))
    have hs : 0 ≤ Real.sin (φ - β) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hp := mul_nonneg h0' hs
    rw [h0] at hst
    linarith
  · have hst := sturm_tangent hd hd2 (c := 2 * π - β) (ψ := φ)
      (by rw [abs_le]; constructor <;> linarith)
      (fun τ hτ => hq τ (by
        rw [Set.uIcc_of_ge hφ2] at hτ; exact ⟨by linarith [hτ.1], hτ.2⟩))
    have hs : Real.sin (φ - (2 * π - β)) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    have hp := mul_nonneg (neg_nonneg.mpr h1') (neg_nonneg.mpr hs)
    rw [h1] at hst
    linarith

/-- For a base point `θ ∈ (β, 2π - β)`, the tangent sinusoid `T` of `w` at `θ` is, at every
`φ ∈ [-β, 2π - β]`, either `≤ 0` or (`φ ≥ β` and) `≤ w φ`. -/
lemma core {w w' w'' : ℝ → ℝ} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2)
    (hd : ∀ τ, HasDerivAt w (w' τ) τ) (hd2 : ∀ τ, HasDerivAt w' (w'' τ) τ)
    (hq : ∀ τ ∈ Set.Icc β (2 * π - β), 0 ≤ w'' τ + w τ)
    (h0 : w β = 0) (h1 : w (2 * π - β) = 0)
    {θ : ℝ} (hθ1 : β < θ) (hθ2 : θ < 2 * π - β) (hwθ : 0 ≤ w θ)
    {φ : ℝ} (hφ1 : -β ≤ φ) (hφ2 : φ ≤ 2 * π - β) :
    w θ * Real.cos (φ - θ) + w' θ * Real.sin (φ - θ) ≤ 0 ∨
      (β ≤ φ ∧ w θ * Real.cos (φ - θ) + w' θ * Real.sin (φ - θ) ≤ w φ) := by
  have hpi := Real.pi_pos
  have sp : ∀ ψ, β ≤ ψ → ψ ≤ 2 * π - β → |ψ - θ| ≤ π →
      w θ * Real.cos (ψ - θ) + w' θ * Real.sin (ψ - θ) ≤ w ψ := by
    intro ψ a1 a2 a3
    apply sturm_tangent hd hd2 a3
    intro τ hτ
    apply hq
    rcases Set.mem_uIcc.mp hτ with h | h
    · exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hTp : w θ * Real.cos (θ + π - θ) + w' θ * Real.sin (θ + π - θ) ≤ 0 := by
    have e : θ + π - θ = π := by ring
    rw [e, Real.cos_pi, Real.sin_pi]; linarith
  have hTm : w θ * Real.cos (θ - π - θ) + w' θ * Real.sin (θ - π - θ) ≤ 0 := by
    have e : θ - π - θ = -π := by ring
    rw [e, Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi]; linarith
  have hper : ∀ ψ, w θ * Real.cos (ψ + 2 * π - θ) + w' θ * Real.sin (ψ + 2 * π - θ)
      = w θ * Real.cos (ψ - θ) + w' θ * Real.sin (ψ - θ) := by
    intro ψ
    have e : ψ + 2 * π - θ = (ψ - θ) + 2 * π := by ring
    rw [e, Real.cos_add_two_pi, Real.sin_add_two_pi]
  -- `T (-β) ≤ 0` when `θ ≥ π - β`
  have hTmβ : π - β ≤ θ →
      w θ * Real.cos (-β - θ) + w' θ * Real.sin (-β - θ) ≤ 0 := by
    intro hA
    have h := sp (2 * π - β) (by linarith) le_rfl (by rw [abs_le]; constructor <;> linarith)
    rw [h1] at h
    have e : 2 * π - β = -β + 2 * π := by ring
    rw [e, hper] at h
    exact h
  -- `T β ≤ 0` when `θ ≤ π + β`
  have hTβ : θ ≤ π + β →
      w θ * Real.cos (β - θ) + w' θ * Real.sin (β - θ) ≤ 0 := by
    intro hA
    have h := sp β le_rfl (by linarith) (by rw [abs_le]; constructor <;> linarith)
    rw [h0] at h
    exact h
  rcases lt_or_ge θ (π - β) with hA | hA
  · have hTβ' : w θ * Real.cos (β + 2 * π - θ) + w' θ * Real.sin (β + 2 * π - θ) ≤ 0 := by
      rw [hper]; exact hTβ (by linarith)
    rcases le_or_gt φ β with hB | hB
    · left
      rw [← hper φ]
      exact sinusoid_nonpos hTp hTβ' (by linarith) (by linarith) (by linarith)
    · rcases le_or_gt φ (θ + π) with hC | hC
      · right
        exact ⟨hB.le, sp φ hB.le hφ2 (by rw [abs_le]; constructor <;> linarith)⟩
      · left
        exact sinusoid_nonpos hTp hTβ' hC.le (by linarith) (by linarith)
  · rcases le_or_gt θ (π + β) with hD | hD
    · rcases le_or_gt φ β with hB | hB
      · left
        exact sinusoid_nonpos (hTmβ hA) (hTβ hD) hφ1 hB (by linarith)
      · right
        exact ⟨hB.le, sp φ hB.le hφ2 (by rw [abs_le]; constructor <;> linarith)⟩
    · rcases le_or_gt φ (θ - π) with hB | hB
      · left
        exact sinusoid_nonpos (hTmβ hA) hTm hφ1 hB (by linarith)
      · right
        exact ⟨by linarith, sp φ (by linarith) hφ2 (by rw [abs_le]; constructor <;> linarith)⟩

/-! ## The sine replacement is a support function -/

theorem sineRepl_aux {g g' g'' : ℝ → ℝ} {β A B : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2)
    (hper : Function.Periodic g (2 * π)) (hpos : ∀ θ, 0 < g θ)
    (hd : ∀ θ, HasDerivAt g (g' θ) θ) (hd2 : ∀ θ, HasDerivAt g' (g'' θ) θ)
    (hq : ∀ θ, Real.cos θ ≤ Real.cos β → 0 ≤ g'' θ + g θ)
    (hLp : A * Real.cos β + B * Real.sin β = g β)
    (hLm : A * Real.cos β - B * Real.sin β = g (-β))
    (hR : -A * Real.sin β + B * Real.cos β ≤ g' β)
    (hL : g' (-β) ≤ A * Real.sin β + B * Real.cos β) :
    (fun θ => if Real.cos β ≤ Real.cos θ then A * Real.cos θ + B * Real.sin θ else g θ)
      ∈ supportClass := by
  have hpi := Real.pi_pos
  -- periodicity of `g'`
  have hper' : ∀ θ, g' (θ + 2 * π) = g' θ := by
    intro θ
    have h1 : HasDerivAt (fun x => g (x + 2 * π)) (g' (θ + 2 * π)) θ :=
      (hd (θ + 2 * π)).comp_add_const θ (2 * π)
    have h2 : (fun x => g (x + 2 * π)) = g := funext hper
    rw [h2] at h1
    exact h1.unique (hd θ)
  have e2π : -β + 2 * π = 2 * π - β := by ring
  have hg1 : g (2 * π - β) = g (-β) := by rw [← e2π]; exact hper (-β)
  have hg1' : g' (2 * π - β) = g' (-β) := by rw [← e2π]; exact hper' (-β)
  -- cosine on the fundamental interval
  have hcosC : ∀ τ, β ≤ τ → τ ≤ 2 * π - β → Real.cos τ ≤ Real.cos β := by
    intro τ a1 a2
    rcases le_total τ π with h | h
    · exact Real.cos_le_cos_of_nonneg_of_le_pi hβ0.le h a1
    · rw [← Real.cos_two_pi_sub τ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hβ0.le (by linarith) (by linarith)
  have hcosCs : ∀ τ, β < τ → τ < 2 * π - β → Real.cos τ < Real.cos β := by
    intro τ a1 a2
    rcases le_total τ π with h | h
    · exact Real.cos_lt_cos_of_nonneg_of_le_pi hβ0.le h a1
    · rw [← Real.cos_two_pi_sub τ]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi hβ0.le (by linarith) (by linarith)
  have hcosA : ∀ τ, -β ≤ τ → τ ≤ β → Real.cos β ≤ Real.cos τ := by
    intro τ a1 a2
    rw [← Real.cos_abs τ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg τ) (by linarith)
      (abs_le.mpr ⟨a1, a2⟩)
  -- `w = g - L`
  have hwd : ∀ τ, HasDerivAt (fun τ => g τ - (A * Real.cos τ + B * Real.sin τ))
      (g' τ - (-A * Real.sin τ + B * Real.cos τ)) τ := by
    intro τ
    have h : HasDerivAt (fun τ => g τ - (A * Real.cos τ + B * Real.sin τ))
        (g' τ - (A * (-Real.sin τ) + B * Real.cos τ)) τ :=
      (hd τ).sub (((Real.hasDerivAt_cos τ).const_mul A).add
        ((Real.hasDerivAt_sin τ).const_mul B))
    convert h using 1
    ring
  have hwd2 : ∀ τ, HasDerivAt (fun τ => g' τ - (-A * Real.sin τ + B * Real.cos τ))
      (g'' τ + (A * Real.cos τ + B * Real.sin τ)) τ := by
    intro τ
    have h : HasDerivAt (fun τ => g' τ - (-A * Real.sin τ + B * Real.cos τ))
        (g'' τ - (-A * Real.cos τ + B * (-Real.sin τ))) τ :=
      (hd2 τ).sub (((Real.hasDerivAt_sin τ).const_mul (-A)).add
        ((Real.hasDerivAt_cos τ).const_mul B))
    convert h using 1
    ring
  have hwq : ∀ τ ∈ Set.Icc β (2 * π - β),
      0 ≤ (g'' τ + (A * Real.cos τ + B * Real.sin τ))
        + (g τ - (A * Real.cos τ + B * Real.sin τ)) := by
    intro τ hτ
    have := hq τ (hcosC τ hτ.1 hτ.2)
    linarith
  have hw0 : g β - (A * Real.cos β + B * Real.sin β) = 0 := by linarith
  have hw1 : g (2 * π - β) - (A * Real.cos (2 * π - β) + B * Real.sin (2 * π - β)) = 0 := by
    rw [Real.cos_two_pi_sub, Real.sin_two_pi_sub, hg1]; linarith
  have hw0' : 0 ≤ g' β - (-A * Real.sin β + B * Real.cos β) := by linarith
  have hw1' : g' (2 * π - β)
      - (-A * Real.sin (2 * π - β) + B * Real.cos (2 * π - β)) ≤ 0 := by
    rw [Real.cos_two_pi_sub, Real.sin_two_pi_sub, hg1']; linarith
  have K1 : ∀ φ, β ≤ φ → φ ≤ 2 * π - β →
      0 ≤ g φ - (A * Real.cos φ + B * Real.sin φ) := fun φ a1 a2 =>
    core_nonneg hβ0 hβ1 hwd hwd2 hwq hw0 hw1 hw0' hw1' a1 a2
  -- the piecewise function `s`
  obtain ⟨s, hs⟩ : ∃ s : ℝ → ℝ, s = fun θ =>
      if Real.cos β ≤ Real.cos θ then A * Real.cos θ + B * Real.sin θ else g θ := ⟨_, rfl⟩
  rw [← hs]
  have hsL : ∀ θ, Real.cos β ≤ Real.cos θ → s θ = A * Real.cos θ + B * Real.sin θ := by
    intro θ h; rw [hs]; exact if_pos h
  have hsg : ∀ θ, ¬ Real.cos β ≤ Real.cos θ → s θ = g θ := by
    intro θ h; rw [hs]; exact if_neg h
  have hsp : Function.Periodic s (2 * π) := by
    intro θ
    rw [hs]
    simp only [Real.cos_add_two_pi, Real.sin_add_two_pi, hper θ]
  have hsper : ∀ (θ : ℝ) (k : ℤ), s (θ + k * (2 * π)) = s θ := fun θ k => hsp.int_mul k θ
  have F1 : ∀ φ, -β ≤ φ → φ ≤ β → s φ = A * Real.cos φ + B * Real.sin φ :=
    fun φ a1 a2 => hsL φ (hcosA φ a1 a2)
  have F2 : ∀ φ, β ≤ φ → φ ≤ 2 * π - β → s φ = g φ := by
    intro φ a1 a2
    by_cases h : Real.cos β ≤ Real.cos φ
    · rw [hsL φ h]
      rcases eq_or_lt_of_le a1 with e | e
      · rw [← e]; exact hLp
      · rcases eq_or_lt_of_le a2 with e' | e'
        · rw [e']; linarith
        · exact absurd h (not_le.mpr (hcosCs φ e e'))
    · exact hsg φ h
  have hLs : ∀ φ, -β ≤ φ → φ ≤ 2 * π - β → A * Real.cos φ + B * Real.sin φ ≤ s φ := by
    intro φ a1 a2
    rcases le_total φ β with h | h
    · rw [F1 φ a1 h]
    · rw [F2 φ h a2]; linarith [K1 φ h a2]
  apply mem_supportClass_of_tangent
  · -- nonnegativity
    intro θ
    obtain ⟨k, hk⟩ := exists_rep (-β) θ
    rw [← hsper θ k]
    rcases le_total (θ + k * (2 * π)) β with h | h
    · rw [F1 _ hk.1 h]
      have hneg := sinusoid_nonpos (a := -A) (b := -B) (θ := 0) (c := -β) (e := β)
        (φ := θ + k * (2 * π))
        (by rw [sub_zero, Real.cos_neg, Real.sin_neg]; linarith [hpos (-β)])
        (by rw [sub_zero]; linarith [hpos β]) hk.1 h (by linarith)
      rw [sub_zero] at hneg
      linarith
    · rw [F2 _ h (by linarith [hk.2])]
      exact (hpos _).le
  · -- tangent inequality
    have key : ∀ θ0, -β ≤ θ0 → θ0 < 2 * π - β → ∃ σ, ∀ φ0, -β ≤ φ0 → φ0 ≤ 2 * π - β →
        s θ0 * Real.cos (φ0 - θ0) + σ * Real.sin (φ0 - θ0) ≤ s φ0 := by
      intro θ0 b1 b2
      rcases le_or_gt θ0 β with h | h
      · refine ⟨-A * Real.sin θ0 + B * Real.cos θ0, fun φ0 c1 c2 => ?_⟩
        rw [F1 θ0 b1 h, sinusoid_tangent]
        exact hLs φ0 c1 c2
      · refine ⟨g' θ0, fun φ0 c1 c2 => ?_⟩
        rw [F2 θ0 h.le b2.le]
        have hc := core hβ0 hβ1 hwd hwd2 hwq hw0 hw1 h b2 (K1 θ0 h.le b2.le) c1 c2
        have e := sinusoid_tangent A B θ0 φ0
        rcases hc with hc | ⟨hb, hc⟩
        · have := hLs φ0 c1 c2
          linarith
        · rw [F2 φ0 hb c2]
          linarith
    intro θ
    obtain ⟨k, hk⟩ := exists_rep (-β) θ
    obtain ⟨σ, hσ⟩ := key (θ + k * (2 * π)) hk.1 (by linarith [hk.2])
    refine ⟨σ, fun φ => ?_⟩
    obtain ⟨m, hm⟩ := exists_rep (-β) φ
    have h := hσ (φ + m * (2 * π)) hm.1 (by linarith [hm.2])
    have e : φ + (m : ℝ) * (2 * π) - (θ + (k : ℝ) * (2 * π))
        = (φ - θ) + ((m - k : ℤ) : ℝ) * (2 * π) := by push_cast; ring
    rw [hsper, hsper, e, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi] at h
    exact h

/-- **The sine replacement is a support function.**  A positive `2π`-periodic `C²` function `g`
with `g'' + g ≥ 0` off the open arc `(-β, β)`, replaced on the arc by the sinusoid interpolating
it at `±β`, with upward derivative jumps at `±β`, belongs to the class `H`. -/
theorem sineRepl_mem_supportClass {g g' g'' : ℝ → ℝ} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2)
    (hper : Function.Periodic g (2 * π)) (hpos : ∀ θ, 0 < g θ)
    (hd : ∀ θ, HasDerivAt g (g' θ) θ) (hd2 : ∀ θ, HasDerivAt g' (g'' θ) θ)
    (hq : ∀ θ, Real.cos θ ≤ Real.cos β → 0 ≤ g'' θ + g θ)
    (hR : -((g β + g (-β)) / (2 * Real.cos β)) * Real.sin β + (g β - g (-β)) / (2 * Real.sin β) * Real.cos β ≤ g' β)
    (hL : g' (-β) ≤ (g β + g (-β)) / (2 * Real.cos β) * Real.sin β + (g β - g (-β)) / (2 * Real.sin β) * Real.cos β) :
    (fun θ => if Real.cos β ≤ Real.cos θ then (g β + g (-β)) / (2 * Real.cos β) * Real.cos θ + (g β - g (-β)) / (2 * Real.sin β) * Real.sin θ else g θ) ∈ supportClass := by
  obtain ⟨e1, e2⟩ := replacement_interp g hβ0 hβ1
  rw [Real.cos_neg, Real.sin_neg] at e2
  exact sineRepl_aux hβ0 hβ1 hper hpos hd hd2 hq e1 (by linarith) hR hL

end PredictConvexFitLoss

#print axioms PredictConvexFitLoss.sineRepl_mem_supportClass
