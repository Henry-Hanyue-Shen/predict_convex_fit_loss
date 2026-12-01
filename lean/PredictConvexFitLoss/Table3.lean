/-
Table 3, third column: the squared-loss laws of the three listed interval targets,
obtained by applying the formalized Theorem 1 (`PredictConvexFitLoss.theorem1`) to each target.

* `table3_row1_law` : E_2(t) ~ (80√5/567) t^(9/2)              for e^x(x²-4x+6)-6-2x-t x²/2 on [-2,2]
* `table3_row2_law` : E_2(t) ~ (7^(5/6)/64) E_{3,2} t^(17/6)    for x^8/56 - t x²/2 on [-1,1]
* `table3_row3_law` : E_2(t) ~ (10/3) 120^(1/4) E_{2,2} t^(13/4) for cosh x-1-(1+t)x²/2-x⁴/24 on [-1,1]

Here E_{m,2} = `modelLoss m 2 (b2 m)` and `~` means the ratio tends to 1 as t → 0+.
These instances also show that the hypotheses of `theorem1` (`ContactHyp`) are satisfiable.
-/
import PredictConvexFitLoss.Theorem1
import PredictConvexFitLoss.ExampleTargets

open MeasureTheory Set Filter Topology

namespace PredictConvexFitLoss

noncomputable section

/-- Build the hypotheses of Theorem 1 for a family that is globally smooth, with the uniform
remainder condition in the form `ContactExpansion`. -/
lemma contactHyp_of_global {f f' q : ℝ → ℝ → ℝ} {ℓ rI κ lam : ℝ} {m : ℕ}
    (hℓ : ℓ < 0) (hrI : 0 < rI) (hκ : 0 < κ) (hlam : 0 < lam) (hm : 1 ≤ m)
    (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2)
    (hf' : Continuous fun p : ℝ × ℝ => f' p.1 p.2)
    (hq : Continuous fun p : ℝ × ℝ => q p.1 p.2)
    (hd : ∀ t x, HasDerivAt (f t) (f' t x) x) (hd2 : ∀ t x, HasDerivAt (f' t) (q t x) x)
    (hq00 : q 0 0 = 0) (hqpos : ∀ x ∈ Icc ℓ rI, x ≠ 0 → 0 < q 0 x)
    (hexp : ContactExpansion q m κ lam) : ContactHyp f f' q ℓ rI 1 κ lam m where
  hℓ := hℓ
  hrI := hrI
  ht0 := one_pos
  hκ := hκ
  hlam := hlam
  hm := hm
  hf := hf.continuousOn
  hf' := hf'.continuousOn
  hq := hq.continuousOn
  hderiv := fun t _ x _ => (hd t x).hasDerivWithinAt
  hderiv2 := fun t _ x _ => (hd2 t x).hasDerivWithinAt
  hq00 := hq00
  hqpos := hqpos
  hrem := by
    intro η hη
    obtain ⟨δ, hδ, h⟩ := hexp η hη
    refine ⟨min δ (1 / 2), ⟨lt_min hδ (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩,
      fun t x ht htδ hxδ _ => ?_⟩
    exact h t x ht (htδ.trans_le (min_le_left _ _)) (hxδ.trans_le (min_le_left _ _))

/-! ## Row 1 -/

/-- Table 3, row 1 target. -/
def fRow1 (t x : ℝ) : ℝ := Real.exp x * (x ^ 2 - 4 * x + 6) - 6 - 2 * x - t * x ^ 2 / 2

lemma contactHyp_row1 :
    ContactHyp fRow1 (fun t x => Real.exp x * (x ^ 2 - 2 * x + 2) - 2 - t * x)
      (fun t x => x ^ 2 * Real.exp x - t) (-2) 2 1 1 1 1 := by
  apply contactHyp_of_global (by norm_num) (by norm_num) one_pos one_pos le_rfl
  · unfold fRow1; fun_prop
  · fun_prop
  · fun_prop
  · intro t x
    have h := ((((Real.hasDerivAt_exp x).mul
      (((hasDerivAt_pow 2 x).sub ((hasDerivAt_id' x).const_mul 4)).add_const 6)).sub_const 6).sub
      ((hasDerivAt_id' x).const_mul 2)).sub (((hasDerivAt_pow 2 x).const_mul t).div_const 2)
    convert h using 1
    simp
    ring
  · intro t x
    have h := (((Real.hasDerivAt_exp x).mul
      (((hasDerivAt_pow 2 x).sub ((hasDerivAt_id' x).const_mul 2)).add_const 2)).sub_const 2).sub
      ((hasDerivAt_id' x).const_mul t)
    convert h using 1
    simp
    ring
  · simp
  · intro x _ hx
    have := table3_row1_pos x hx
    simpa using this
  · exact table3_row1_contact

/-- **Table 3, row 1.** `E_2(t) ~ (80√5/567) t^(9/2)`. -/
theorem table3_row1_law :
    Tendsto (fun t => E2 fRow1 (-2) 2 t / (80 * Real.sqrt 5 / 567 * t ^ (9 / 2 : ℝ)))
      (𝓝[>] 0) (𝓝 1) := by
  have h := theorem1_ninehalf contactHyp_row1
  simpa using h

/-! ## Row 2 -/

/-- Table 3, row 2 target. -/
def fRow2 (t x : ℝ) : ℝ := x ^ 8 / 56 - t * x ^ 2 / 2

lemma contactHyp_row2 :
    ContactHyp fRow2 (fun t x => x ^ 7 / 7 - t * x) (fun t x => x ^ 6 - t) (-1) 1 1 1 1 3 := by
  apply contactHyp_of_global (by norm_num) (by norm_num) one_pos one_pos (by norm_num)
  · unfold fRow2; fun_prop
  · fun_prop
  · fun_prop
  · intro t x
    have h := ((hasDerivAt_pow 8 x).div_const 56).sub
      (((hasDerivAt_pow 2 x).const_mul t).div_const 2)
    convert h using 1
    simp
    ring
  · intro t x
    have h := ((hasDerivAt_pow 7 x).div_const 7).sub ((hasDerivAt_id' x).const_mul t)
    convert h using 1
    simp
  · simp
  · intro x _ hx
    have := table3_row2_pos x hx
    simpa using this
  · exact table3_row2_contact

/-- **Table 3, row 2.** `E_2(t) ~ (7^(5/6)/64) E_{3,2} t^(17/6)`. -/
theorem table3_row2_law :
    Tendsto (fun t => E2 fRow2 (-1) 1 t
      / ((7 : ℝ) ^ (5 / 6 : ℝ) / 64 * modelLoss 3 2 (b2 3) * t ^ (17 / 6 : ℝ)))
      (𝓝[>] 0) (𝓝 1) := by
  have h := theorem1 contactHyp_row2
  have e1 : lawCoeff 3 1 1 = (7 : ℝ) ^ (5 / 6 : ℝ) / 64 * modelLoss 3 2 (b2 3) := by
    unfold lawCoeff; rw [table3_row2_coeff]
  have e2 : (2 + 5 / (2 * ((3 : ℕ) : ℝ))) = (17 / 6 : ℝ) := by norm_num
  rw [e1, e2] at h
  exact h

/-! ## Row 3 -/

/-- Table 3, row 3 target. -/
def fRow3 (t x : ℝ) : ℝ := Real.cosh x - 1 - (1 + t) * x ^ 2 / 2 - x ^ 4 / 24

lemma contactHyp_row3 :
    ContactHyp fRow3 (fun t x => Real.sinh x - (1 + t) * x - x ^ 3 / 6)
      (fun t x => Real.cosh x - 1 - x ^ 2 / 2 - t) (-1) 1 1 1 (1 / 24) 2 := by
  apply contactHyp_of_global (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num)
  · unfold fRow3
    have := Real.continuous_cosh
    fun_prop
  · have := Real.continuous_sinh
    fun_prop
  · have := Real.continuous_cosh
    fun_prop
  · intro t x
    have h := (((Real.hasDerivAt_cosh x).sub_const 1).sub
      (((hasDerivAt_pow 2 x).const_mul (1 + t)).div_const 2)).sub
      ((hasDerivAt_pow 4 x).div_const 24)
    convert h using 1
    simp
    ring
  · intro t x
    have h := ((Real.hasDerivAt_sinh x).sub ((hasDerivAt_id' x).const_mul (1 + t))).sub
      ((hasDerivAt_pow 3 x).div_const 6)
    convert h using 1
    simp
    ring
  · simp
  · intro x _ hx
    have := table3_row3_pos x hx
    simpa using this
  · exact table3_row3_contact

/-- **Table 3, row 3.** `E_2(t) ~ (10/3) 120^(1/4) E_{2,2} t^(13/4)`. -/
theorem table3_row3_law :
    Tendsto (fun t => E2 fRow3 (-1) 1 t
      / (10 / 3 * (120 : ℝ) ^ (1 / 4 : ℝ) * modelLoss 2 2 (b2 2) * t ^ (13 / 4 : ℝ)))
      (𝓝[>] 0) (𝓝 1) := by
  have h := theorem1 contactHyp_row3
  have e1 : lawCoeff 2 1 (1 / 24)
      = 10 / 3 * (120 : ℝ) ^ (1 / 4 : ℝ) * modelLoss 2 2 (b2 2) := by
    unfold lawCoeff; rw [table3_row3_coeff]
  have e2 : (2 + 5 / (2 * ((2 : ℕ) : ℝ))) = (13 / 4 : ℝ) := by norm_num
  rw [e1, e2] at h
  exact h

end

end PredictConvexFitLoss

#print axioms PredictConvexFitLoss.table3_row1_law
#print axioms PredictConvexFitLoss.table3_row2_law
#print axioms PredictConvexFitLoss.table3_row3_law
