/-
Section 4.5: the multi-contact examples.

* The remark after Theorem 2 (eq. (12)) for `n` quadratic contacts and `p = 2`, in the closed form
  of Theorem 1: `E_2(t) ~ Σ_j (80√5/567) κ_j^{9/2}/λ_j^{5/2} t^{9/2}`.
* The fourfold and two-harmonic families of eq. (21), with data `(n, κ, λ) = (4, 15, 8)` and
  `(6, 143, 531/10)`, and the two-contact target `1 + (1+t) cos(2θ)/3` with `(2, 1, 2)`.
* The disk laws `E_D(t) ~ C_D t^{9/2}`, `C_D = (n/4)(80√5/567) κ^{9/2}/λ^{5/2}`, eq. (22), for
  the four families of eq. (21).
* The change of exponent in the representation counterexample.
-/
import PredictConvexFitLoss.Theorem2MultiContact
import PredictConvexFitLoss.AngularExamples
import PredictConvexFitLoss.ValidationDeductions

open MeasureTheory Set Filter Topology
open Real

namespace PredictConvexFitLoss

noncomputable section

/-! ## Several quadratic contacts, `p = 2` -/

/-- **Remark after Theorem 2, quadratic contacts, `p = 2`.** For `n` separated quadratic contacts
with data `(κ j, λ j)`,
`E_2(t) / (Σ_j (80√5/567) κ_j^{9/2}/λ_j^{5/2} · t^{9/2}) → 1`. -/
theorem theorem2_multi_ninehalf_sum
    {n : ℕ} {c : Fin n → ℝ} {κ lam : Fin n → ℝ} {f f' f'' : ℝ → ℝ → ℝ} {t0 : ℝ}
    (hn : 0 < n) (hc : StrictMono c) (hspan : ∀ i j, c j < c i + 2 * π)
    (ht0 : 0 < t0)
    (hpos : ∀ t ∈ Ico 0 t0, ∀ θ, 0 < f t θ)
    (hper : ∀ t ∈ Ico 0 t0, Function.Periodic (f t) (2 * π))
    (hf : ContinuousOn (Function.uncurry f) (Ico 0 t0 ×ˢ (univ : Set ℝ)))
    (hf' : ContinuousOn (Function.uncurry f') (Ico 0 t0 ×ˢ (univ : Set ℝ)))
    (hf'' : ContinuousOn (Function.uncurry f'') (Ico 0 t0 ×ˢ (univ : Set ℝ)))
    (hderiv : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f t) (f' t θ) θ)
    (hderiv2 : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f' t) (f'' t θ) θ)
    (hκ : ∀ j, 0 < κ j) (hlam : ∀ j, 0 < lam j)
    (hqpos : ∀ θ, (∀ j, cos (θ - c j) ≠ 1) → 0 < f'' 0 θ + f 0 θ)
    (hrem : ∀ j, ∀ η > 0, ∃ δ ∈ Ioo 0 t0, ∀ t x : ℝ, 0 ≤ t → t < δ → |x| < δ →
      |f'' t (c j + x) + f t (c j + x) - (-(κ j) * t + lam j * x ^ (2 * 1))|
        ≤ η * (t + |x| ^ (2 * 1))) :
    Tendsto
      (fun t => angLoss f 2 t
        / ((∑ j, 80 * √5 / 567 * (κ j ^ (9 / 2 : ℝ) / lam j ^ (5 / 2 : ℝ))) * t ^ (9 / 2 : ℝ)))
      (𝓝[>] 0) (𝓝 1) := by
  have h := (theorem2_multi (m := fun _ => 1) (b := fun _ => b2 1) (p := 2) hn hc hspan ht0 hpos
    hper hf hf' hf'' hderiv hderiv2 hκ hlam (fun _ => le_rfl) hqpos hrem (by norm_num)
    (fun _ => b2_mem 1 le_rfl) (fun _ => b2_balance 1 le_rfl)).2.1
  have e : ∀ j, alpha 1 (κ j) (lam j) ^ 2 * sigma 1 (κ j) (lam j) * modelLoss 1 2 (b2 1)
      = 80 * √5 / 567 * (κ j ^ (9 / 2 : ℝ) / lam j ^ (5 / 2 : ℝ)) :=
    fun j => coeff_ninehalf _ _ (hκ j) (hlam j)
  simp only [Real.rpow_two, e, nest_exponent_p2, ← Finset.sum_mul] at h
  simpa only [angLoss, Real.rpow_two] using h

/-- **Remark after Theorem 2, `n` quadratic contacts with common data `(κ, λ)`, `p = 2`:**
`E_2(t) / (n (80√5/567) κ^{9/2}/λ^{5/2} · t^{9/2}) → 1`. -/
theorem theorem2_multi_ninehalf
    {n : ℕ} {c : Fin n → ℝ} {κ lam : ℝ} {f f' f'' : ℝ → ℝ → ℝ} {t0 : ℝ}
    (hn : 0 < n) (hc : StrictMono c) (hspan : ∀ i j, c j < c i + 2 * π)
    (ht0 : 0 < t0)
    (hpos : ∀ t ∈ Ico 0 t0, ∀ θ, 0 < f t θ)
    (hper : ∀ t ∈ Ico 0 t0, Function.Periodic (f t) (2 * π))
    (hf : ContinuousOn (Function.uncurry f) (Ico 0 t0 ×ˢ (univ : Set ℝ)))
    (hf' : ContinuousOn (Function.uncurry f') (Ico 0 t0 ×ˢ (univ : Set ℝ)))
    (hf'' : ContinuousOn (Function.uncurry f'') (Ico 0 t0 ×ˢ (univ : Set ℝ)))
    (hderiv : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f t) (f' t θ) θ)
    (hderiv2 : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f' t) (f'' t θ) θ)
    (hκ : 0 < κ) (hlam : 0 < lam)
    (hqpos : ∀ θ, (∀ j, cos (θ - c j) ≠ 1) → 0 < f'' 0 θ + f 0 θ)
    (hrem : ∀ j, ∀ η > 0, ∃ δ ∈ Ioo 0 t0, ∀ t x : ℝ, 0 ≤ t → t < δ → |x| < δ →
      |f'' t (c j + x) + f t (c j + x) - (-κ * t + lam * x ^ (2 * 1))|
        ≤ η * (t + |x| ^ (2 * 1))) :
    Tendsto
      (fun t => angLoss f 2 t
        / ((n : ℝ) * (80 * √5 / 567 * (κ ^ (9 / 2 : ℝ) / lam ^ (5 / 2 : ℝ))) * t ^ (9 / 2 : ℝ)))
      (𝓝[>] 0) (𝓝 1) := by
  have h := theorem2_multi_ninehalf_sum (κ := fun _ => κ) (lam := fun _ => lam) hn hc hspan ht0
    hpos hper hf hf' hf'' hderiv hderiv2 (fun _ => hκ) (fun _ => hlam) hqpos hrem
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h

/-! ## The families of eq. (21) and the two-contact target -/

/-- Fourfold family, `(n, κ, λ) = (4, 15, 8)`:
`E_2(t) ~ 4 (80√5/567) 15^{9/2}/8^{5/2} t^{9/2}`. -/
theorem four_law :
    Tendsto
      (fun t => angLoss fFour 2 t
        / (4 * (80 * √5 / 567 * ((15 : ℝ) ^ (9 / 2 : ℝ) / (8 : ℝ) ^ (5 / 2 : ℝ)))
          * t ^ (9 / 2 : ℝ)))
      (𝓝[>] 0) (𝓝 1) := by
  have h := theorem2_multi_ninehalf (κ := 15) (lam := 8) (by norm_num) four_hc four_hspan
    (by norm_num) four_hpos four_hper four_cont four_cont' four_cont'' four_hderiv four_hderiv2
    (by norm_num) (by norm_num) four_hqpos four_hrem
  simpa only [Nat.cast_ofNat] using h

/-- Two-harmonic family, `(n, κ, λ) = (6, 143, 531/10)`:
`E_2(t) ~ 6 (80√5/567) 143^{9/2}/(531/10)^{5/2} t^{9/2}`. -/
theorem two_law :
    Tendsto
      (fun t => angLoss fTwo 2 t
        / (6 * (80 * √5 / 567 * ((143 : ℝ) ^ (9 / 2 : ℝ) / (531 / 10 : ℝ) ^ (5 / 2 : ℝ)))
          * t ^ (9 / 2 : ℝ)))
      (𝓝[>] 0) (𝓝 1) := by
  have h := theorem2_multi_ninehalf (κ := 143) (lam := 531 / 10) (by norm_num) two_hc two_hspan
    (by norm_num) two_hpos two_hper two_cont two_cont' two_cont'' two_hderiv two_hderiv2
    (by norm_num) (by norm_num) two_hqpos two_hrem
  simpa only [Nat.cast_ofNat] using h

/-- Section 4.5: for `f_t(θ) = 1 + (1+t) cos(2θ)/3` the full support class has two contacts with
`(κ, λ) = (1, 2)`, so `E_2(t) ~ (20√10/567) t^{9/2}`. -/
theorem cex2_law :
    Tendsto (fun t => angLoss fCex 2 t / (20 * √10 / 567 * t ^ (9 / 2 : ℝ)))
      (𝓝[>] 0) (𝓝 1) := by
  have h := theorem2_multi_ninehalf (κ := 1) (lam := 2) (by norm_num) cex2_hc cex2_hspan
    one_pos cex2_hpos cex2_hper cex2_cont cex2_cont' cex2_cont'' cex2_hderiv cex2_hderiv2
    one_pos (by norm_num) cex2_hqpos cex2_hrem
  have e : ((2 : ℕ) : ℝ) * (80 * √5 / 567 * ((1 : ℝ) ^ (9 / 2 : ℝ) / (2 : ℝ) ^ (5 / 2 : ℝ)))
      = 20 * √10 / 567 := by
    rw [← cex_leading_constant]
    push_cast
    ring
  rwa [e] at h

/-! ## The disk loss, eq. (22) -/

/-- `E_D(t) = inf_{h ∈ H} ∫_D (F_h - F_{f_t})²`, the disk loss of the homogeneous extensions. -/
def ED (F : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  sInf ((fun h : ℝ → ℝ => ∫ x in unitDisk, (Fext h x - Fext (F t) x) ^ 2) '' supportClass)

/-- Section 4.5: `E_D(t) = E_2(t)/4`. -/
theorem ED_eq (F : ℝ → ℝ → ℝ) (t : ℝ) : ED F t = 1 / 4 * angLoss F 2 t := by
  unfold ED angLoss
  rw [disk_loss_supportClass]
  simp only [Real.rpow_two, sq_abs]

/-- A `t^{9/2}` law for `E_2` with coefficient `A` gives one for `E_D` with coefficient `A/4`. -/
theorem disk_law_of_ang {F : ℝ → ℝ → ℝ} {A B : ℝ} (hAB : B = 1 / 4 * A)
    (h : Tendsto (fun t => angLoss F 2 t / (A * t ^ (9 / 2 : ℝ))) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun t => ED F t / (B * t ^ (9 / 2 : ℝ))) (𝓝[>] 0) (𝓝 1) := by
  subst hAB
  have e : (fun t => ED F t / (1 / 4 * A * t ^ (9 / 2 : ℝ)))
      = fun t => angLoss F 2 t / (A * t ^ (9 / 2 : ℝ)) := by
    funext t
    rw [ED_eq, mul_assoc, mul_div_mul_left _ _ (by norm_num : (1 / 4 : ℝ) ≠ 0)]
  rw [e]
  exact h

/-- Eq. (22), exponential-cosine family, `(n, κ, λ) = (1, e, 3e/2)`. -/
theorem exp_disk_law :
    Tendsto
      (fun t => ED fExp t
        / ((1 : ℝ) / 4 * (80 * √5 / 567)
          * (exp 1 ^ (9 / 2 : ℝ) / (3 * exp 1 / 2) ^ (5 / 2 : ℝ)) * t ^ (9 / 2 : ℝ)))
      (𝓝[>] 0) (𝓝 1) :=
  disk_law_of_ang (by ring) exp_law_ninehalf

/-- Eq. (22), composite family, `(n, κ, λ) = (1, e, 3e)`. -/
theorem nest_disk_law :
    Tendsto
      (fun t => ED fNest t
        / ((1 : ℝ) / 4 * (80 * √5 / 567)
          * (exp 1 ^ (9 / 2 : ℝ) / (3 * exp 1) ^ (5 / 2 : ℝ)) * t ^ (9 / 2 : ℝ)))
      (𝓝[>] 0) (𝓝 1) :=
  disk_law_of_ang (by ring) nest_law_ninehalf

/-- Eq. (22), fourfold family, `(n, κ, λ) = (4, 15, 8)`. -/
theorem four_disk_law :
    Tendsto
      (fun t => ED fFour t
        / ((4 : ℝ) / 4 * (80 * √5 / 567)
          * ((15 : ℝ) ^ (9 / 2 : ℝ) / (8 : ℝ) ^ (5 / 2 : ℝ)) * t ^ (9 / 2 : ℝ)))
      (𝓝[>] 0) (𝓝 1) :=
  disk_law_of_ang (by ring) four_law

/-- Eq. (22), two-harmonic family, `(n, κ, λ) = (6, 143, 531/10)`. -/
theorem two_disk_law :
    Tendsto
      (fun t => ED fTwo t
        / ((6 : ℝ) / 4 * (80 * √5 / 567)
          * ((143 : ℝ) ^ (9 / 2 : ℝ) / (531 / 10 : ℝ) ^ (5 / 2 : ℝ)) * t ^ (9 / 2 : ℝ)))
      (𝓝[>] 0) (𝓝 1) :=
  disk_law_of_ang (by ring) two_law

/-! ## The representation counterexample -/

/-- Section 4.5: for `f_t(θ) = 1 + (1+t) cos(2θ)/3` the full support class has
`E_2(t) ~ (20√10/567) t^{9/2}`, while the loss restricted to the span of `1, cos 2θ` is exactly
`2π t²/19` and is not asymptotic to `C t^{9/2}` for any `C > 0`: the exponent changes from `9/2`
to `2`. -/
theorem cex_exponent_change :
    Tendsto (fun t => angLoss fCex 2 t / (20 * √10 / 567 * t ^ (9 / 2 : ℝ))) (𝓝[>] 0) (𝓝 1) ∧
    (∀ t : ℝ, 0 ≤ t → EWcex t = 2 * π * t ^ 2 / 19) ∧
    ∀ C : ℝ, 0 < C →
      ¬ Tendsto (fun t : ℝ => EWcex t / (C * t ^ (9 / 2 : ℝ))) (𝓝[>] 0) (𝓝 1) :=
  ⟨cex2_law, EWcex_eq, fun _ hC => cex_not_ninehalf hC⟩

end

/-! ## Axiom audit -/

#print axioms theorem2_multi_ninehalf_sum
#print axioms theorem2_multi_ninehalf
#print axioms four_law
#print axioms two_law
#print axioms cex2_law
#print axioms ED_eq
#print axioms exp_disk_law
#print axioms nest_disk_law
#print axioms four_disk_law
#print axioms two_disk_law
#print axioms cex_exponent_change

end PredictConvexFitLoss
