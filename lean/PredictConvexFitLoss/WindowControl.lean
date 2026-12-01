/-
Generalizations of two steps of the proof of Theorem 1, needed for Theorem 2
(general loss power p, where the balance root b = b_{m,p} is not the explicit b_{m,2}).

* `control_gen`      : `eventually_control` with an arbitrary replacement constant `b > 1` and an
                       arbitrary window constant `R >= b`.
* `chord_slopes_gen` : the two derivative-jump inequalities of the chord replacement, for any
                       `b > 1`, from closeness to the rescaled model at `± b r`.
-/
import PredictConvexFitLoss.Theorem1

open MeasureTheory Set Filter Topology

namespace PredictConvexFitLoss

noncomputable section

set_option maxHeartbeats 1600000 in
/-- General form of `eventually_control`: any `b > 1` and any window constant `R >= b`. -/
lemma control_gen {f f' q : ℝ → ℝ → ℝ} {ℓ rI t0 κ lam : ℝ} {m : ℕ}
    (H : ContactHyp f f' q ℓ rI t0 κ lam m) {b R : ℝ} (hb1 : 1 < b) (hbR : b ≤ R)
    {η : ℝ} (hη : 0 < η) :
    ∃ t1 > 0, ∀ t, 0 < t → t < t1 →
      t < t0 ∧
      R * rScale m κ lam t ≤ min (-ℓ) rI ∧
      (∀ x ∈ Icc (-(R * rScale m κ lam t)) (R * rScale m κ lam t),
        |f t x - f t 0 - f' t 0 * x - dScale m κ lam t * psi m (x / rScale m κ lam t)|
            ≤ η * dScale m κ lam t ∧
        rScale m κ lam t * |f' t x - f' t 0 - Mod' m κ lam t x| ≤ η * dScale m κ lam t) ∧
      (∀ x ∈ Icc ℓ rI, b * rScale m κ lam t ≤ |x| → 0 ≤ q t x) := by
  have hm := H.hm
  have hκ := H.hκ
  have hlam := H.hlam
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hR1 : 1 ≤ R := hb1.le.trans hbR
  have hR0 : 0 < R := by linarith
  have hσ := sigma_pos (m := m) hκ hlam
  set σ := sigma m κ lam with hσdef
  have hσpow : σ ^ (2 * m) = (2 * (m : ℝ) + 1) * κ / lam := sigma_pow hm hκ hlam
  set K1 : ℝ := 1 + R ^ (2 * m) * σ ^ (2 * m) with hK1
  have hK1pos : 0 < K1 := by positivity
  set cc : ℝ := 2 * ((m : ℝ) + 1) / κ with hcc
  have hccpos : 0 < cc := by positivity
  set η1 : ℝ := η / (K1 * R ^ 2 * cc) with hη1
  have hη1pos : 0 < η1 := by positivity
  set η2 : ℝ := min (κ / 2) (lam / 4) with hη2
  have hη2pos : 0 < η2 := lt_min (by positivity) (by positivity)
  obtain ⟨δ1, hδ1, hrem1⟩ := H.hrem η1 hη1pos
  obtain ⟨δ2, hδ2, hrem2⟩ := H.hrem η2 hη2pos
  obtain ⟨t2, ht2, hfar⟩ := far_pos H hδ2.1
  set δm : ℝ := min (min δ1 δ2) (min (-ℓ) rI) with hδm
  have hδmpos : 0 < δm := lt_min (lt_min hδ1.1 hδ2.1) (lt_min (by linarith [H.hℓ]) H.hrI)
  set ρ : ℝ := δm / R with hρ
  have hρpos : 0 < ρ := by positivity
  refine ⟨min (min (min δ1 δ2) t2) (ρ ^ (2 * m) / σ ^ (2 * m)),
    lt_min (lt_min (lt_min hδ1.1 hδ2.1) ht2) (by positivity), fun t ht htt1 => ?_⟩
  have htδ1 : t < δ1 := lt_of_lt_of_le htt1
    ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have htδ2 : t < δ2 := lt_of_lt_of_le htt1
    ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have htt2 : t < t2 := lt_of_lt_of_le htt1 ((min_le_left _ _).trans (min_le_right _ _))
  have htρ : t < ρ ^ (2 * m) / σ ^ (2 * m) := lt_of_lt_of_le htt1 (min_le_right _ _)
  have htt0 : t < t0 := htδ1.trans hδ1.2
  have htmem : t ∈ Ico 0 t0 := ⟨ht.le, htt0⟩
  have S := scales_of_pos hm hκ hlam ht
  set r := rScale m κ lam t with hrdef
  set d := dScale m κ lam t with hddef
  have hr := S.hr
  have hd := S.hd
  have hrpow : r ^ (2 * m) = σ ^ (2 * m) * t := by
    have h1 := S.h1
    rw [hσpow]
    field_simp
    linarith
  have hrρ : r < ρ := by
    have h1 : r ^ (2 * m) < ρ ^ (2 * m) := by
      rw [hrpow]
      have := (lt_div_iff₀ (by positivity)).mp htρ
      linarith
    exact lt_of_pow_lt_pow_left₀ (2 * m) hρpos.le h1
  have hXδ : R * r < δm := by
    have := mul_lt_mul_of_pos_left hrρ hR0
    rwa [hρ, mul_div_cancel₀ _ hR0.ne'] at this
  have hXI : R * r ≤ min (-ℓ) rI := (hXδ.trans_le (min_le_right _ _)).le
  have hXδ1 : R * r < δ1 := hXδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hX0 : 0 ≤ R * r := by positivity
  have hsubX : Icc (-(R * r)) (R * r) ⊆ Icc ℓ rI :=
    Icc_subset_Icc (by linarith [hXI.trans (min_le_left _ _)]) (hXI.trans (min_le_right _ _))
  have htr2 : t * r ^ 2 = cc * d := by
    have h2 := S.h2
    rw [hcc]; field_simp; linarith
  refine ⟨htt0, hXI, ?_, ?_⟩
  · set B : ℝ := η1 * K1 * t with hB
    have hBb : ∀ x ∈ Icc (-(R * r)) (R * r), |q t x - (-κ * t + lam * x ^ (2 * m))| ≤ B := by
      intro x hx
      have hxabs : |x| ≤ R * r := abs_le.mpr hx
      have h1 := hrem1 t x ht.le htδ1 (lt_of_le_of_lt hxabs hXδ1) (hsubX hx)
      have h2 : |x| ^ (2 * m) ≤ (R * r) ^ (2 * m) := pow_le_pow_left₀ (abs_nonneg x) hxabs _
      have h3 : (R * r) ^ (2 * m) = R ^ (2 * m) * σ ^ (2 * m) * t := by
        rw [mul_pow, hrpow]; ring
      have h4 : η1 * (t + |x| ^ (2 * m)) ≤ η1 * (t + R ^ (2 * m) * σ ^ (2 * m) * t) :=
        mul_le_mul_of_nonneg_left (by linarith) hη1pos.le
      calc |q t x - (-κ * t + lam * x ^ (2 * m))| ≤ η1 * (t + |x| ^ (2 * m)) := h1
        _ ≤ η1 * (t + R ^ (2 * m) * σ ^ (2 * m) * t) := h4
        _ = B := by simp only [hB, hK1]; ring
    have hDb := D_bounds (m := m) (κ := κ) (lam := lam) (t := t) hX0
      (fun x hx => (H.hderiv t htmem x (hsubX hx)).mono hsubX)
      (fun x hx => (H.hderiv2 t htmem x (hsubX hx)).mono hsubX) hBb
    have hBXX : B * (R * r) * (R * r) = η * d := by
      have : B * (R * r) * (R * r) = η1 * K1 * R ^ 2 * (t * r ^ 2) := by
        simp only [hB]; ring
      rw [this, htr2, hη1]
      field_simp
    have hrBX : r * (B * (R * r)) ≤ η * d := by
      have h1 : r * (B * (R * r)) = η1 * K1 * R * (t * r ^ 2) := by simp only [hB]; ring
      have h2 : η1 * K1 * R * (t * r ^ 2) ≤ η1 * K1 * R ^ 2 * (t * r ^ 2) := by
        have hnn : 0 ≤ η1 * K1 * (t * r ^ 2) := by positivity
        have hRR : R ≤ R ^ 2 := by nlinarith only [hR1]
        calc η1 * K1 * R * (t * r ^ 2) = η1 * K1 * (t * r ^ 2) * R := by ring
          _ ≤ η1 * K1 * (t * r ^ 2) * R ^ 2 := mul_le_mul_of_nonneg_left hRR hnn
          _ = η1 * K1 * R ^ 2 * (t * r ^ 2) := by ring
      have h3 : η1 * K1 * R ^ 2 * (t * r ^ 2) = η * d := by
        rw [htr2, hη1]; field_simp
      rw [h1]; exact h2.trans h3.le
    intro x hx
    obtain ⟨hD1, hD0⟩ := hDb x hx
    constructor
    · rw [← Mod_eq_scaled S hκ hlam x, ← hBXX]; exact hD0
    · exact (mul_le_mul_of_nonneg_left hD1 hr.le).trans hrBX
  · intro x hx hxb
    rcases lt_or_ge |x| δ2 with hlt | hge
    · have h1 := hrem2 t x ht.le htδ2 hlt hx
      have hy : |x| ^ (2 * m) = x ^ (2 * m) := Even.pow_abs (even_two_mul m) x
      rw [hy] at h1
      set y := x ^ (2 * m) with hydef
      have hy0 : 0 ≤ y := by rw [← hy]; positivity
      have hyb : (b * r) ^ (2 * m) ≤ y := by
        rw [← hy]
        exact pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hb1.le) hr.le) hxb _
      have hb2m : (1 : ℝ) ≤ b ^ (2 * m) := one_le_pow₀ hb1.le
      have hkt : 0 ≤ κ * t := by positivity
      have h5 : 3 * (κ * t) ≤ lam * y := by
        have e : lam * (b * r) ^ (2 * m) = b ^ (2 * m) * ((2 * (m : ℝ) + 1) * (κ * t)) := by
          rw [mul_pow]
          have := S.h1
          linear_combination b ^ (2 * m) * this
        have h6 : lam * (b * r) ^ (2 * m) ≤ lam * y := mul_le_mul_of_nonneg_left hyb hlam.le
        have h7 : 3 * (κ * t) ≤ (2 * (m : ℝ) + 1) * (κ * t) :=
          mul_le_mul_of_nonneg_right (by linarith only [hm1]) hkt
        have h7' : (2 * (m : ℝ) + 1) * (κ * t) ≤ b ^ (2 * m) * ((2 * (m : ℝ) + 1) * (κ * t)) :=
          le_mul_of_one_le_left (by positivity) hb2m
        linarith only [e, h6, h7, h7']
      have h8 : η2 * y ≤ lam / 4 * y := mul_le_mul_of_nonneg_right (min_le_right _ _) hy0
      have h9 : η2 * t ≤ κ / 2 * t := mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le
      have h10 := (abs_le.mp h1).1
      linarith only [h5, h8, h9, h10, hkt]
    · exact (hfar t ht.le htt2 x hx hge).le

/-- The derivative-jump inequalities of the chord replacement on `[-b r, b r]`, for any `b > 1`,
from closeness (within `η d`, `η` small) of `g` and `g'` to the rescaled model at `± b r`. -/
lemma chord_slopes_gen {m : ℕ} {κ lam t r d b η : ℝ} (S : Scales m κ lam t r d)
    (hb1 : 1 < b) (hη : 0 ≤ η) (hηb : η ≤ ((m : ℝ) + 1) * b * (b ^ (2 * m) - 1))
    {g g' : ℝ → ℝ}
    (hAp : |g (b * r) - g 0 - g' 0 * (b * r) - d * psi m (b * r / r)| ≤ η * d)
    (hAm : |g (-(b * r)) - g 0 - g' 0 * (-(b * r)) - d * psi m (-(b * r) / r)| ≤ η * d)
    (hA1p : r * |g' (b * r) - g' 0 - Mod' m κ lam t (b * r)| ≤ η * d)
    (hA1m : r * |g' (-(b * r)) - g' 0 - Mod' m κ lam t (-(b * r))| ≤ η * d) :
    (g (b * r) - g (-(b * r))) / (2 * (b * r)) ≤ g' (b * r) ∧
    g' (-(b * r)) ≤ (g (b * r) - g (-(b * r))) / (2 * (b * r)) := by
  have hr := S.hr
  have hd := S.hd
  have hb0 : 0 < b := by linarith
  set β : ℝ := b * r with hβdef
  have hβ : 0 < β := by positivity
  have hψm : psi m (-β / r) = psi m (β / r) := by rw [neg_div, psi_neg]
  have hModβ : r * Mod' m κ lam t β = b * (2 * ((m : ℝ) + 1) * d) * (b ^ (2 * m) - 1) := by
    have e : lam * (b * r) ^ (2 * m + 1) = b ^ (2 * m) * b * r * ((2 * m + 1) * κ * t) := by
      rw [← S.h1]; ring
    unfold Mod'
    rw [hβdef, e, S.h2]
    have hm21 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  have hModβm : Mod' m κ lam t (-β) = -Mod' m κ lam t β := by
    unfold Mod'
    rw [Odd.neg_pow (by exact ⟨m, by ring⟩)]
    ring
  have hMod2 : 2 * (η * d) ≤ r * Mod' m κ lam t β := by
    rw [hModβ]
    have h1 := mul_le_mul_of_nonneg_right hηb hd.le
    linarith only [h1]
  set A : ℝ → ℝ := fun x => g x - g 0 - g' 0 * x - d * psi m (x / r) with hA
  set A1 : ℝ → ℝ := fun x => g' x - g' 0 - Mod' m κ lam t x with hA1
  have hAp' := abs_le.mp hAp
  have hAm' := abs_le.mp hAm
  set s : ℝ := (g β - g (-β)) / (2 * β) with hs
  have hs_eq : r * s = r * g' 0 + (A β - A (-β)) / (2 * b) := by
    simp only [hs, hA]
    rw [hψm, hβdef]
    field_simp
    ring
  have hηd : 0 ≤ η * d := mul_nonneg hη hd.le
  have hAdiff : |(A β - A (-β)) / (2 * b)| ≤ η * d := by
    rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < 2 * b), div_le_iff₀ (by linarith)]
    have : |A β - A (-β)| ≤ 2 * (η * d) := by
      rw [abs_le]; constructor <;> linarith only [hAp'.1, hAp'.2, hAm'.1, hAm'.2]
    calc |A β - A (-β)| ≤ 2 * (η * d) := this
      _ ≤ η * d * (2 * b) := by nlinarith only [hηd, hb1]
  have h3 := abs_le.mp hAdiff
  constructor
  · have h1 : r * g' β = r * g' 0 + r * Mod' m κ lam t β + r * A1 β := by
      simp only [hA1]; ring
    have h2 := abs_le.mp (by rw [abs_mul, abs_of_pos hr]; exact hA1p : |r * A1 β| ≤ η * d)
    have h4 : r * s ≤ r * g' β := by rw [hs_eq, h1]; linarith only [h2.1, h3.2, hMod2]
    exact le_of_mul_le_mul_left h4 hr
  · have h1 : r * g' (-β) = r * g' 0 - r * Mod' m κ lam t β + r * A1 (-β) := by
      simp only [hA1]; rw [hModβm]; ring
    have h2 := abs_le.mp (by rw [abs_mul, abs_of_pos hr]; exact hA1m : |r * A1 (-β)| ≤ η * d)
    have h4 : r * g' (-β) ≤ r * s := by rw [hs_eq, h1]; linarith only [h2.2, h3.1, hMod2]
    exact le_of_mul_le_mul_left h4 hr

end

end PredictConvexFitLoss
