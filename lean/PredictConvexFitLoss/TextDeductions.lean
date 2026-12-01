/-
Deductions stated in the running text of Sections 2, 2.1, 3, 3.1 and 3.2.

* Eq. (2), `E_{W,2} ≥ E_2`: `restricted_loss_ge`, `E2_le_restricted`, `restricted_ge_ennreal`,
  `restricted_loss_ge_lintegral`.
* Section 2, `κ = -∂_t q_t(0)|_{t=0}`, `λ = q_0^{(2m)}(0)/(2m)!`, lower derivatives zero:
  `kappa_eq_neg_deriv`, `lam_eq_limit`, `spatial_derivs_at_contact`,
  `ContactHyp.contact_coefficients`.
* Section 2.1, width of the curvature deficit: `deficit_width`.
* Eq. (6), `g_t → ψ_m` in `C²_loc`: `normalized_tendsto_C2` (with `normalized_C2_bound`,
  `normalized_hasDeriv`, `normalized_zero`, `hasDerivAt_psi`, `hasDerivAt_psiD1`).
* Lemma 1, uniqueness of the minimizer: `lemma1_unique`.
* Section 3, budget boundary `t_pred = (ε/C)^{1/ν}`: `budget_boundary`, `budget_le_iff` and the
  case `ν = 9/2`.
* Section 3.1, the homogeneous extension `H(x) = ‖x‖ h(θ)` is convex:
  `support_homogeneous_convex`.
* Section 3.2, squared error is quadratic in `c`: `sqError_quadratic`.
* Section 3.2, Proposition 1 for the law (10), rate `o(t^{9/4})`: `transfer_ninehalf`.
* Section 3.2, `W_1 ⊂ W_2 ⟹ E_{W_2,2} ≤ E_{W_1,2}` with infimum `+∞` over an empty feasible set
  is `span_mono_ennreal` / `span_mono_lintegral` (real-valued: `span_mono`, `span_mono_sq`).
-/
import PredictConvexFitLoss.SupportFunctions
import PredictConvexFitLoss.Representations
import PredictConvexFitLoss.Proposition1

open MeasureTheory Set Filter Topology
open scoped Real Pointwise

namespace PredictConvexFitLoss

noncomputable section

/-! ## Eq. (2): the restricted loss dominates the full-class loss -/

lemma sqLoss_nonneg (g : ℝ → ℝ) {ℓ rI : ℝ} (hI : ℓ ≤ rI) (h : ℝ → ℝ) : 0 ≤ sqLoss g ℓ rI h :=
  intervalIntegral.integral_nonneg hI fun _ _ => sq_nonneg _

/-- Eq. (2), `E_{W,2}(a) ≥ E_2(a)`: the infimum of the squared loss over `W ∩ C(I)` is at least the
infimum over `C(I)`. Real-valued form; nonemptiness of `W ∩ C(I)` is needed because `sInf ∅ = 0`
in `ℝ`. -/
theorem restricted_loss_ge (g : ℝ → ℝ) {ℓ rI : ℝ} (hI : ℓ ≤ rI) (W : Set (ℝ → ℝ))
    (hne : (W ∩ convexClass ℓ rI).Nonempty) :
    sInf (sqLoss g ℓ rI '' convexClass ℓ rI) ≤ sInf (sqLoss g ℓ rI '' (W ∩ convexClass ℓ rI)) :=
  csInf_le_csInf ⟨0, by rintro _ ⟨h, -, rfl⟩; exact sqLoss_nonneg g hI h⟩ (hne.image _)
    (image_mono inter_subset_right)

/-- Eq. (2) for the family: `E_2(t) ≤ E_{W,2}(t)`. -/
theorem E2_le_restricted (f : ℝ → ℝ → ℝ) {ℓ rI : ℝ} (hI : ℓ ≤ rI) (t : ℝ) (W : Set (ℝ → ℝ))
    (hne : (W ∩ convexClass ℓ rI).Nonempty) :
    E2 f ℓ rI t ≤ sInf (sqLoss (f t) ℓ rI '' (W ∩ convexClass ℓ rI)) :=
  restricted_loss_ge (f t) hI W hne

/-- Eq. (2), extended-valued form: for any loss `L` with values in `[0, ∞]` and any feasible class
`A`, the infimum over `W ∩ A` is at least the infimum over `A`; no nonemptiness hypothesis, the
infimum over the empty set being `+∞`. -/
theorem restricted_ge_ennreal {X : Type*} (L : (X → ℝ) → ENNReal) (A W : Set (X → ℝ)) :
    ⨅ h ∈ A, L h ≤ ⨅ h ∈ W ∩ A, L h :=
  biInf_mono inter_subset_right

/-- Eq. (2), extended-valued form for the squared loss on `I = [ℓ, rI]` and the class `C(I)`. -/
theorem restricted_loss_ge_lintegral (g : ℝ → ℝ) (ℓ rI : ℝ) (W : Set (ℝ → ℝ)) :
    ⨅ h ∈ convexClass ℓ rI, ∫⁻ x in Icc ℓ rI, ENNReal.ofReal ((h x - g x) ^ 2)
      ≤ ⨅ h ∈ W ∩ convexClass ℓ rI, ∫⁻ x in Icc ℓ rI, ENNReal.ofReal ((h x - g x) ^ 2) :=
  biInf_mono inter_subset_right

/-! ## Section 2.1: width of the curvature deficit -/

/-- Section 2.1, "The curvature deficit has width of order `t^{1/(2m)}`": the model curvature
`-κ t + λ x^{2m}` is negative exactly on `|x| < (κ t / λ)^{1/(2m)}`. -/
theorem deficit_width {m : ℕ} (hm : 1 ≤ m) {κ lam t : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (ht : 0 < t) (x : ℝ) :
    -κ * t + lam * x ^ (2 * m) < 0 ↔ |x| < (κ * t / lam) ^ (1 / (2 * (m : ℝ))) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hq : 0 < κ * t / lam := by positivity
  set c : ℝ := (κ * t / lam) ^ (1 / (2 * (m : ℝ))) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hq _
  have hcpow : c ^ (2 * m) = κ * t / lam := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    have : 1 / (2 * (m : ℝ)) * ((2 * m : ℕ) : ℝ) = 1 := by
      push_cast; field_simp
    rw [this, Real.rpow_one]
  have hx : x ^ (2 * m) = |x| ^ (2 * m) := (Even.pow_abs (even_two_mul m) x).symm
  rw [← pow_lt_pow_iff_left₀ (abs_nonneg x) hc0.le (by omega : 2 * m ≠ 0), hcpow, ← hx,
    lt_div_iff₀ hlam]
  constructor <;> intro h <;> linarith

/-! ## Section 3, workflow: the budget boundary -/

lemma rpow_inv_rpow_self {s ν : ℝ} (hs : 0 ≤ s) (hν : 0 < ν) : (s ^ (1 / ν)) ^ ν = s := by
  rw [← Real.rpow_mul hs, one_div_mul_cancel hν.ne', Real.rpow_one]

/-- Section 3, workflow: the predicted loss `C t^ν` is within the budget `ε` exactly for
`t ≤ t_pred = (ε / C)^{1/ν}`. -/
theorem budget_le_iff {C ν ε t : ℝ} (hC : 0 < C) (hν : 0 < ν) (hε : 0 < ε) (ht : 0 < t) :
    C * t ^ ν ≤ ε ↔ t ≤ (ε / C) ^ (1 / ν) := by
  have hs : 0 ≤ ε / C := by positivity
  rw [← Real.rpow_le_rpow_iff ht.le (Real.rpow_nonneg hs _) hν, rpow_inv_rpow_self hs hν,
    le_div_iff₀ hC, mul_comm]

/-- Section 3, workflow, "The inverse `t_pred = (ε / C)^{1/ν}` estimates the budget boundary":
the predicted loss `C t^ν` equals the budget `ε` exactly at `t = (ε / C)^{1/ν}`. -/
theorem budget_boundary {C ν ε t : ℝ} (hC : 0 < C) (hν : 0 < ν) (hε : 0 < ε) (ht : 0 < t) :
    C * t ^ ν = ε ↔ t = (ε / C) ^ (1 / ν) := by
  have hs : 0 ≤ ε / C := by positivity
  constructor
  · intro h
    have h1 : t ^ ν = ε / C := by rw [eq_div_iff hC.ne']; linarith
    rw [← h1, ← Real.rpow_mul ht.le, mul_one_div_cancel hν.ne', Real.rpow_one]
  · intro h
    rw [h, rpow_inv_rpow_self hs hν]
    field_simp

/-- The budget boundary for the quadratic-contact law (10), `ν = 9/2`:
`t_pred = (ε / C)^{2/9}`. -/
theorem budget_boundary_ninehalf {C ε t : ℝ} (hC : 0 < C) (hε : 0 < ε) (ht : 0 < t) :
    C * t ^ (9 / 2 : ℝ) = ε ↔ t = (ε / C) ^ (2 / 9 : ℝ) := by
  have h := budget_boundary (ν := 9 / 2) hC (by norm_num) hε ht
  have e : (1 / (9 / 2) : ℝ) = 2 / 9 := by norm_num
  rwa [e] at h

/-- The budget region for `ν = 9/2`: `C t^{9/2} ≤ ε ↔ t ≤ (ε / C)^{2/9}`. -/
theorem budget_le_iff_ninehalf {C ε t : ℝ} (hC : 0 < C) (hε : 0 < ε) (ht : 0 < t) :
    C * t ^ (9 / 2 : ℝ) ≤ ε ↔ t ≤ (ε / C) ^ (2 / 9 : ℝ) := by
  have h := budget_le_iff (ν := 9 / 2) hC (by norm_num) hε ht
  have e : (1 / (9 / 2) : ℝ) = 2 / 9 := by norm_num
  rwa [e] at h

/-! ## Section 3.2: Proposition 1 for the law (10) -/

/-- Section 3.2, "For (10), the required feasible approximation error is `o(t^{9/4})` in the
square-integral norm": Proposition 1 with `p = 2`, `ν = 9/2`, where condition (13) reads
`‖h_{W,t} - h_t^app‖_{L²} = o(t^{9/4})`. -/
theorem transfer_ninehalf {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (A : Set (X → ℝ)) (W : ℝ → Set (X → ℝ)) (f happ hW : ℝ → X → ℝ) (C : ℝ) (hC : 0 < C)
    (hE : Tendsto (fun t => sInf ((fun h : X → ℝ => ∫ x, (h x - f t x) ^ 2 ∂μ) '' A)
      / (C * t ^ (9 / 2 : ℝ))) (𝓝[>] 0) (𝓝 1))
    (happA : ∀ᶠ t in 𝓝[>] 0, happ t ∈ A)
    (happL : ∀ᶠ t in 𝓝[>] 0, MemLp (fun x => happ t x - f t x) 2 μ)
    (happE : Tendsto (fun t => (∫ x, (happ t x - f t x) ^ 2 ∂μ) / (C * t ^ (9 / 2 : ℝ)))
      (𝓝[>] 0) (𝓝 1))
    (hWmem : ∀ᶠ t in 𝓝[>] 0, hW t ∈ W t ∩ A)
    (hWL : ∀ᶠ t in 𝓝[>] 0, MemLp (fun x => hW t x - happ t x) 2 μ)
    (hclose : Tendsto (fun t => Real.sqrt (∫ x, (hW t x - happ t x) ^ 2 ∂μ) / t ^ (9 / 4 : ℝ))
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => sInf ((fun h : X → ℝ => ∫ x, (h x - f t x) ^ 2 ∂μ) '' (W t ∩ A))
      / (C * t ^ (9 / 2 : ℝ))) (𝓝[>] 0) (𝓝 1) := by
  have e : ((9 / 2 : ℝ) / 2) = 9 / 4 := by norm_num
  have e2 : ENNReal.ofReal 2 = 2 := by simp
  have h := transfer μ 2 (by norm_num) A W f happ hW C (9 / 2) hC
    (by simpa only [abs_rpow_two] using hE) happA (by simpa only [e2] using happL)
    (by simpa only [abs_rpow_two] using happE) hWmem (by simpa only [e2] using hWL)
    (by simpa only [abs_rpow_two, e, ← Real.sqrt_eq_rpow] using hclose)
  simpa only [abs_rpow_two] using h

/-! ## Section 3.2: the squared error is quadratic in the coefficients -/

/-- Section 3.2, "Integrated squared error is quadratic in `c`": for `h_c = Σ_i c_i φ_i`,
`∫ (h_c - f)² = Σ_{i,j} c_i c_j ∫ φ_i φ_j - 2 Σ_i c_i ∫ φ_i f + ∫ f²`. -/
theorem sqError_quadratic {X : Type*} [MeasurableSpace X] (μ : Measure X) {ι : Type*} [Fintype ι]
    (φ : ι → X → ℝ) (f : X → ℝ) (c : ι → ℝ)
    (hφφ : ∀ i j, Integrable (fun x => φ i x * φ j x) μ)
    (hφf : ∀ i, Integrable (fun x => φ i x * f x) μ)
    (hff : Integrable (fun x => f x ^ 2) μ) :
    ∫ x, (∑ i, c i * φ i x - f x) ^ 2 ∂μ
      = ∑ i, ∑ j, c i * c j * ∫ x, φ i x * φ j x ∂μ - 2 * ∑ i, c i * ∫ x, φ i x * f x ∂μ
        + ∫ x, f x ^ 2 ∂μ := by
  have hpt : ∀ x, (∑ i, c i * φ i x - f x) ^ 2
      = (∑ i, ∑ j, c i * c j * (φ i x * φ j x)) - 2 * ∑ i, c i * (φ i x * f x) + f x ^ 2 := by
    intro x
    have h1 : (∑ i, c i * φ i x) ^ 2 = ∑ i, ∑ j, c i * c j * (φ i x * φ j x) := by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h2 : (∑ i, c i * φ i x) * f x = ∑ i, c i * (φ i x * f x) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    calc (∑ i, c i * φ i x - f x) ^ 2
        = (∑ i, c i * φ i x) ^ 2 - 2 * ((∑ i, c i * φ i x) * f x) + f x ^ 2 := by ring
      _ = _ := by rw [h1, h2]
  simp_rw [hpt]
  have J1 : ∀ i, Integrable (fun x => ∑ j, c i * c j * (φ i x * φ j x)) μ := fun i =>
    integrable_finsetSum _ fun j _ => (hφφ i j).const_mul _
  have I1 : Integrable (fun x => ∑ i, ∑ j, c i * c j * (φ i x * φ j x)) μ :=
    integrable_finsetSum _ fun i _ => J1 i
  have I2' : Integrable (fun x => ∑ i, c i * (φ i x * f x)) μ :=
    integrable_finsetSum _ fun i _ => (hφf i).const_mul _
  have I2 : Integrable (fun x => 2 * ∑ i, c i * (φ i x * f x)) μ := I2'.const_mul 2
  have I12 : Integrable (fun x => (∑ i, ∑ j, c i * c j * (φ i x * φ j x)) - 2 * ∑ i, c i * (φ i x * f x)) μ := I1.sub I2
  rw [integral_add I12 hff, integral_sub I1 I2, integral_const_mul,
    integral_finsetSum _ (fun i _ => J1 i),
    integral_finsetSum _ (fun i _ => (hφf i).const_mul _)]
  congr 2
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => (hφφ i j).const_mul _)]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  · congr 1
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

/-! ## Section 3.1: the homogeneous extension of a support function -/

/-- The positively homogeneous extension `H(x) = sup_{z ∈ Z} ⟨z, x⟩` of the support function of
`Z`; in polar coordinates `H(x) = ‖x‖ h_Z(θ)`. -/
def homExt (Z : Set (ℝ × ℝ)) (x : ℝ × ℝ) : ℝ :=
  sSup ((fun z : ℝ × ℝ => z.1 * x.1 + z.2 * x.2) '' Z)

lemma homExt_cos_sin (Z : Set (ℝ × ℝ)) (θ : ℝ) :
    homExt Z (Real.cos θ, Real.sin θ) = supportFn Z θ := rfl

/-- `H` is positively homogeneous of degree one. -/
theorem homExt_smul (Z : Set (ℝ × ℝ)) {s : ℝ} (hs : 0 ≤ s) (x : ℝ × ℝ) :
    homExt Z (s • x) = s * homExt Z x := by
  unfold homExt
  have himg : (fun z : ℝ × ℝ => z.1 * (s • x).1 + z.2 * (s • x).2) '' Z
      = s • ((fun z : ℝ × ℝ => z.1 * x.1 + z.2 * x.2) '' Z) := by
    rw [← Set.image_smul, Set.image_image]
    refine Set.image_congr fun z _ => ?_
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [himg, Real.sSup_smul_of_nonneg hs, smul_eq_mul]

theorem homExt_zero (Z : Set (ℝ × ℝ)) : homExt Z (0, 0) = 0 := by
  have h := homExt_smul Z (le_refl (0 : ℝ)) (0, 0)
  simpa using h

/-- `H(r cos θ, r sin θ) = r h_Z(θ)` for `r ≥ 0`. -/
theorem homExt_polar (Z : Set (ℝ × ℝ)) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    homExt Z (r * Real.cos θ, r * Real.sin θ) = r * supportFn Z θ := by
  have h := homExt_smul Z hr (Real.cos θ, Real.sin θ)
  rw [homExt_cos_sin] at h
  rw [← h]
  rfl

/-- `H` is convex on the plane, for compact nonempty `Z`. -/
theorem homExt_convexOn {Z : Set (ℝ × ℝ)} (hZ : IsCompact Z) (hne : Z.Nonempty) :
    ConvexOn ℝ univ (homExt Z) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  unfold homExt
  apply csSup_le (hne.image _)
  rintro _ ⟨z, hz, rfl⟩
  have h1 : z.1 * x.1 + z.2 * x.2 ≤ sSup ((fun z : ℝ × ℝ => z.1 * x.1 + z.2 * x.2) '' Z) :=
    le_csSup (bddAbove_proj hZ x.1 x.2) ⟨z, hz, rfl⟩
  have h2 : z.1 * y.1 + z.2 * y.2 ≤ sSup ((fun z : ℝ × ℝ => z.1 * y.1 + z.2 * y.2) '' Z) :=
    le_csSup (bddAbove_proj hZ y.1 y.2) ⟨z, hz, rfl⟩
  have e : z.1 * (a • x + b • y).1 + z.2 * (a • x + b • y).2
      = a * (z.1 * x.1 + z.2 * x.2) + b * (z.1 * y.1 + z.2 * y.2) := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  simp only [smul_eq_mul]
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- Section 3.1, "the homogeneous function `H(x) = ‖x‖ h(θ)` is convex in the two Cartesian
inputs": every `h ∈ H` extends to a convex, positively homogeneous function on the plane with
`H(r cos θ, r sin θ) = r h(θ)` for `r ≥ 0`. -/
theorem support_homogeneous_convex {h : ℝ → ℝ} (hh : h ∈ supportClass) :
    ∃ Hf : ℝ × ℝ → ℝ, ConvexOn ℝ univ Hf ∧
      (∀ r : ℝ, 0 ≤ r → ∀ θ : ℝ, Hf (r * Real.cos θ, r * Real.sin θ) = r * h θ) ∧
      Hf (0, 0) = 0 ∧ ∀ s : ℝ, 0 ≤ s → ∀ x : ℝ × ℝ, Hf (s • x) = s * Hf x := by
  obtain ⟨Z, hZ, -, h0, rfl⟩ := hh
  exact ⟨homExt Z, homExt_convexOn hZ ⟨_, h0⟩, fun r hr θ => homExt_polar Z hr θ, homExt_zero Z,
    fun s hs x => homExt_smul Z hs x⟩


/-! ## Eq. (6): the normalized limit in C²_loc -/

/-- `ψ_m'(z) = 2(m+1)(z^{2m+1} - z)`. -/
def psiD1 (m : ℕ) (z : ℝ) : ℝ := 2 * ((m : ℝ) + 1) * (z ^ (2 * m + 1) - z)

/-- `ψ_m''(z) = 2(m+1)[(2m+1) z^{2m} - 1]`, the limit of `g_t''` in eq. (6). -/
def psiD2 (m : ℕ) (z : ℝ) : ℝ := 2 * ((m : ℝ) + 1) * ((2 * (m : ℝ) + 1) * z ^ (2 * m) - 1)

theorem hasDerivAt_psi (m : ℕ) (z : ℝ) : HasDerivAt (psi m) (psiD1 m z) z := by
  have h := (hasDerivAt_pow (2 * m + 2) z).sub ((hasDerivAt_pow 2 z).const_mul ((m : ℝ) + 1))
  have e : 2 * m + 2 - 1 = 2 * m + 1 := by omega
  rw [e] at h
  convert h using 1
  unfold psiD1
  push_cast
  ring

/-- Eq. (6): `2(m+1)[(2m+1) z^{2m} - 1] = ψ_m''`. -/
theorem hasDerivAt_psiD1 (m : ℕ) (z : ℝ) : HasDerivAt (psiD1 m) (psiD2 m z) z := by
  have h := ((hasDerivAt_pow (2 * m + 1) z).sub (hasDerivAt_id z)).const_mul (2 * ((m : ℝ) + 1))
  have e : 2 * m + 1 - 1 = 2 * m := by omega
  rw [e] at h
  convert h using 1
  unfold psiD2
  push_cast
  ring

theorem psiD1_zero (m : ℕ) : psiD1 m 0 = 0 := by
  unfold psiD1; simp

/-- Eq. (6), "the values and first derivatives at zero vanish": `g_t(0) = 0` and `g_t'(0) = 0`
(any scales `r`, `d`). -/
theorem normalized_zero (f f' : ℝ → ℝ → ℝ) (t r d : ℝ) :
    (f t (r * 0) - f t 0 - f' t 0 * (r * 0)) / d = 0 ∧ r * (f' t (r * 0) - f' t 0) / d = 0 := by
  simp

/-- Eq. (6): the first and second derivatives of `g_t(z) = (f_t(r z) - f_t(0) - f_t'(0) r z)/d`
on `[-R, R]` are `r (f_t'(r z) - f_t'(0))/d` and `r² q_t(r z)/d`, whenever the window
`[-R r, R r]` lies in `I`. -/
theorem normalized_hasDeriv {f f' q : ℝ → ℝ → ℝ} {ℓ rI t0 κ lam : ℝ} {m : ℕ}
    (H : ContactHyp f f' q ℓ rI t0 κ lam m) {t : ℝ} (ht : t ∈ Ico 0 t0) {R r : ℝ} (hr : 0 ≤ r)
    (d : ℝ) (hsub : Icc (-(R * r)) (R * r) ⊆ Icc ℓ rI) {z : ℝ} (hz : z ∈ Icc (-R) R) :
    HasDerivWithinAt (fun z => (f t (r * z) - f t 0 - f' t 0 * (r * z)) / d)
        (r * (f' t (r * z) - f' t 0) / d) (Icc (-R) R) z ∧
      HasDerivWithinAt (fun z => r * (f' t (r * z) - f' t 0) / d)
        (r ^ 2 * q t (r * z) / d) (Icc (-R) R) z := by
  have hmaps : MapsTo (fun z : ℝ => r * z) (Icc (-R) R) (Icc ℓ rI) := fun y hy =>
    hsub ⟨by nlinarith [mul_nonneg hr (sub_nonneg.mpr hy.1)],
      by nlinarith [mul_nonneg hr (sub_nonneg.mpr hy.2)]⟩
  have hin : HasDerivWithinAt (fun z : ℝ => r * z) r (Icc (-R) R) z := by
    simpa using ((hasDerivAt_id z).const_mul r).hasDerivWithinAt
  have h1 := (H.hderiv t ht (r * z) (hmaps hz)).comp z hin hmaps
  have h2 := (H.hderiv2 t ht (r * z) (hmaps hz)).comp z hin hmaps
  constructor
  · have h3 := ((h1.sub_const (f t 0)).sub (hin.const_mul (f' t 0))).div_const d
    convert h3 using 1
    ring
  · have h3 := ((h2.sub_const (f' t 0)).const_mul r).div_const d
    convert h3 using 1
    ring

set_option maxHeartbeats 1600000 in
/-- Eq. (6), quantitative form: for every `R > 0` and `ε > 0`, for all sufficiently small `t > 0`
the window `[-R r_t, R r_t]` lies in `I`, and `g_t`, `g_t'`, `g_t''` are within `ε` of `ψ_m`,
`ψ_m'`, `ψ_m''` uniformly on `[-R, R]`. -/
theorem normalized_C2_bound {f f' q : ℝ → ℝ → ℝ} {ℓ rI t0 κ lam : ℝ} {m : ℕ}
    (H : ContactHyp f f' q ℓ rI t0 κ lam m) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ t1 > 0, ∀ t, 0 < t → t < t1 →
      t < t0 ∧
      Icc (-(R * rScale m κ lam t)) (R * rScale m κ lam t) ⊆ Icc ℓ rI ∧
      ∀ z ∈ Icc (-R) R,
        |(f t (rScale m κ lam t * z) - f t 0 - f' t 0 * (rScale m κ lam t * z))
            / dScale m κ lam t - psi m z| ≤ ε ∧
        |rScale m κ lam t * (f' t (rScale m κ lam t * z) - f' t 0) / dScale m κ lam t
            - psiD1 m z| ≤ ε ∧
        |rScale m κ lam t ^ 2 * q t (rScale m κ lam t * z) / dScale m κ lam t
            - psiD2 m z| ≤ ε := by
  have hm := H.hm
  have hκ := H.hκ
  have hlam := H.hlam
  set s2 : ℝ := (2 * (m : ℝ) + 1) * κ / lam with hs2
  have hs2pos : 0 < s2 := by positivity
  set K1 : ℝ := 1 + R ^ (2 * m) * s2 with hK1
  have hK1pos : 0 < K1 := by positivity
  set cc : ℝ := 2 * ((m : ℝ) + 1) / κ with hcc
  have hccpos : 0 < cc := by positivity
  set η1 : ℝ := ε / (cc * K1 * (1 + R) ^ 2) with hη1
  have hη1pos : 0 < η1 := by positivity
  set P : ℝ := η1 * K1 * cc with hP
  have hPpos : 0 < P := by positivity
  have hPε : P * (1 + R) ^ 2 = ε := by
    rw [hP, hη1]; field_simp
  have hPR : 0 < P * R := by positivity
  have hPR2 : 0 < P * R ^ 2 := by positivity
  have hPexp : P * (1 + R) ^ 2 = P + 2 * (P * R) + P * R ^ 2 := by ring
  have hP0 : P ≤ ε := by linarith
  have hP1 : P * R ≤ ε := by linarith
  have hP2 : P * R ^ 2 ≤ ε := by linarith
  obtain ⟨δ1, hδ1, hrem1⟩ := H.hrem η1 hη1pos
  set δm : ℝ := min δ1 (min (-ℓ) rI) with hδm
  have hδmpos : 0 < δm := lt_min hδ1.1 (lt_min (by linarith [H.hℓ]) H.hrI)
  set ρ : ℝ := δm / R with hρ
  have hρpos : 0 < ρ := by positivity
  refine ⟨min δ1 (ρ ^ (2 * m) / s2), lt_min hδ1.1 (by positivity), fun t ht htt1 => ?_⟩
  have htδ1 : t < δ1 := lt_of_lt_of_le htt1 (min_le_left _ _)
  have htρ : t < ρ ^ (2 * m) / s2 := lt_of_lt_of_le htt1 (min_le_right _ _)
  have htt0 : t < t0 := htδ1.trans hδ1.2
  have htmem : t ∈ Ico 0 t0 := ⟨ht.le, htt0⟩
  have S := scales_of_pos hm hκ hlam ht
  set r := rScale m κ lam t with hrdef
  set d := dScale m κ lam t with hddef
  have hr := S.hr
  have hd := S.hd
  have hrpow : r ^ (2 * m) = s2 * t := by
    have h1 := S.h1
    rw [hs2]
    field_simp
    linarith
  have hrρ : r < ρ := by
    have h1 : r ^ (2 * m) < ρ ^ (2 * m) := by
      rw [hrpow]
      have := (lt_div_iff₀ hs2pos).mp htρ
      linarith
    exact lt_of_pow_lt_pow_left₀ (2 * m) hρpos.le h1
  have hXδ : R * r < δm := by
    have := mul_lt_mul_of_pos_left hrρ hR
    rwa [hρ, mul_div_cancel₀ _ hR.ne'] at this
  have hXI : R * r ≤ min (-ℓ) rI := (hXδ.trans_le (min_le_right _ _)).le
  have hXδ1 : R * r < δ1 := hXδ.trans_le (min_le_left _ _)
  have hX0 : 0 ≤ R * r := by positivity
  have hsubX : Icc (-(R * r)) (R * r) ⊆ Icc ℓ rI :=
    Icc_subset_Icc (by linarith [hXI.trans (min_le_left _ _)]) (hXI.trans (min_le_right _ _))
  have htr2 : t * r ^ 2 = cc * d := by
    have h2 := S.h2
    rw [hcc]; field_simp; linarith
  set B : ℝ := η1 * K1 * t with hB
  have hBb : ∀ x ∈ Icc (-(R * r)) (R * r), |q t x - (-κ * t + lam * x ^ (2 * m))| ≤ B := by
    intro x hx
    have hxabs : |x| ≤ R * r := abs_le.mpr hx
    have h1 := hrem1 t x ht.le htδ1 (lt_of_le_of_lt hxabs hXδ1) (hsubX hx)
    have h2 : |x| ^ (2 * m) ≤ (R * r) ^ (2 * m) := pow_le_pow_left₀ (abs_nonneg x) hxabs _
    have h3 : (R * r) ^ (2 * m) = R ^ (2 * m) * s2 * t := by
      rw [mul_pow, hrpow]; ring
    have h4 : η1 * (t + |x| ^ (2 * m)) ≤ η1 * (t + R ^ (2 * m) * s2 * t) :=
      mul_le_mul_of_nonneg_left (by linarith) hη1pos.le
    calc |q t x - (-κ * t + lam * x ^ (2 * m))| ≤ η1 * (t + |x| ^ (2 * m)) := h1
      _ ≤ η1 * (t + R ^ (2 * m) * s2 * t) := h4
      _ = B := by simp only [hB, hK1]; ring
  have hDb := D_bounds (m := m) (κ := κ) (lam := lam) (t := t) hX0
    (fun x hx => (H.hderiv t htmem x (hsubX hx)).mono hsubX)
    (fun x hx => (H.hderiv2 t htmem x (hsubX hx)).mono hsubX) hBb
  refine ⟨htt0, hsubX, fun z hz => ?_⟩
  have hx : r * z ∈ Icc (-(R * r)) (R * r) :=
    ⟨by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hz.1)],
      by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hz.2)]⟩
  obtain ⟨hD1, hD0⟩ := hDb (r * z) hx
  have hD2 := hBb (r * z) hx
  have hm21 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  have hMod : Mod m κ lam t (r * z) = d * psi m z := by
    rw [Mod_eq_scaled S hκ hlam, mul_div_cancel_left₀ _ hr.ne']
  have hMod' : r * Mod' m κ lam t (r * z) = d * psiD1 m z := by
    unfold Mod' psiD1
    have e : lam * (r * z) ^ (2 * m + 1) = (lam * r ^ (2 * m)) * r * z ^ (2 * m + 1) := by ring
    rw [e, S.h1]
    have e2 : r * ((2 * (m : ℝ) + 1) * κ * t * r * z ^ (2 * m + 1) / (2 * (m : ℝ) + 1)
        - κ * t * (r * z)) = κ * t * r ^ 2 * (z ^ (2 * m + 1) - z) := by
      field_simp
    rw [e2, ← S.h2]; ring
  have hMod'' : r ^ 2 * (-κ * t + lam * (r * z) ^ (2 * m)) = d * psiD2 m z := by
    unfold psiD2
    have e : lam * (r * z) ^ (2 * m) = (lam * r ^ (2 * m)) * z ^ (2 * m) := by ring
    rw [e, S.h1]
    have e2 : r ^ 2 * (-κ * t + (2 * (m : ℝ) + 1) * κ * t * z ^ (2 * m))
        = κ * t * r ^ 2 * ((2 * (m : ℝ) + 1) * z ^ (2 * m) - 1) := by ring
    rw [e2, ← S.h2]; ring
  refine ⟨?_, ?_, ?_⟩
  · have e0 : (f t (r * z) - f t 0 - f' t 0 * (r * z)) / d - psi m z
        = (f t (r * z) - f t 0 - f' t 0 * (r * z) - Mod m κ lam t (r * z)) / d := by
      rw [hMod]; field_simp
    rw [e0, abs_div, abs_of_pos hd, div_le_iff₀ hd]
    have e1 : B * (R * r) * (R * r) = P * R ^ 2 * d := by
      have : B * (R * r) * (R * r) = η1 * K1 * R ^ 2 * (t * r ^ 2) := by
        simp only [hB]; ring
      rw [this, htr2, hP]; ring
    calc |f t (r * z) - f t 0 - f' t 0 * (r * z) - Mod m κ lam t (r * z)|
        ≤ B * (R * r) * (R * r) := hD0
      _ = P * R ^ 2 * d := e1
      _ ≤ ε * d := mul_le_mul_of_nonneg_right hP2 hd.le
  · have e0 : r * (f' t (r * z) - f' t 0) / d - psiD1 m z
        = r * (f' t (r * z) - f' t 0 - Mod' m κ lam t (r * z)) / d := by
      have : psiD1 m z = r * Mod' m κ lam t (r * z) / d := by
        rw [hMod']; field_simp
      rw [this]; ring
    rw [e0, abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_mul, abs_of_pos hr]
    have e1 : r * (B * (R * r)) = P * R * d := by
      have : r * (B * (R * r)) = η1 * K1 * R * (t * r ^ 2) := by
        simp only [hB]; ring
      rw [this, htr2, hP]; ring
    calc r * |f' t (r * z) - f' t 0 - Mod' m κ lam t (r * z)|
        ≤ r * (B * (R * r)) := mul_le_mul_of_nonneg_left hD1 hr.le
      _ = P * R * d := e1
      _ ≤ ε * d := mul_le_mul_of_nonneg_right hP1 hd.le
  · have e0 : r ^ 2 * q t (r * z) / d - psiD2 m z
        = r ^ 2 * (q t (r * z) - (-κ * t + lam * (r * z) ^ (2 * m))) / d := by
      have : psiD2 m z = r ^ 2 * (-κ * t + lam * (r * z) ^ (2 * m)) / d := by
        rw [hMod'']; field_simp
      rw [this]; ring
    have hr2 : 0 < r ^ 2 := by positivity
    rw [e0, abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_mul, abs_of_pos hr2]
    have e1 : r ^ 2 * B = P * d := by
      have : r ^ 2 * B = η1 * K1 * (t * r ^ 2) := by
        simp only [hB]; ring
      rw [this, htr2, hP]; ring
    calc r ^ 2 * |q t (r * z) - (-κ * t + lam * (r * z) ^ (2 * m))|
        ≤ r ^ 2 * B := mul_le_mul_of_nonneg_left hD2 hr2.le
      _ = P * d := e1
      _ ≤ ε * d := mul_le_mul_of_nonneg_right hP0 hd.le

/-- **Eq. (6)**, `g_t → ψ_m` in `C²_loc`, where
`g_t(z) = (f_t(r_t z) - f_t(0) - f_t'(0) r_t z)/d_t`: for every `R > 0` and `ε > 0`, eventually as
`t → 0+` the window `[-R r_t, R r_t]` lies in `I`, and on `[-R, R]` the function `g_t` has first
derivative `r_t (f_t'(r_t z) - f_t'(0))/d_t` and second derivative `r_t² q_t(r_t z)/d_t`, which
are within `ε` of `ψ_m`, `ψ_m'`, `ψ_m''` respectively. -/
theorem normalized_tendsto_C2 {f f' q : ℝ → ℝ → ℝ} {ℓ rI t0 κ lam : ℝ} {m : ℕ}
    (H : ContactHyp f f' q ℓ rI t0 κ lam m) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Icc (-(R * rScale m κ lam t)) (R * rScale m κ lam t) ⊆ Icc ℓ rI ∧
      ∀ z ∈ Icc (-R) R,
        (HasDerivWithinAt
          (fun z => (f t (rScale m κ lam t * z) - f t 0 - f' t 0 * (rScale m κ lam t * z))
            / dScale m κ lam t)
          (rScale m κ lam t * (f' t (rScale m κ lam t * z) - f' t 0) / dScale m κ lam t)
          (Icc (-R) R) z ∧
        HasDerivWithinAt
          (fun z => rScale m κ lam t * (f' t (rScale m κ lam t * z) - f' t 0) / dScale m κ lam t)
          (rScale m κ lam t ^ 2 * q t (rScale m κ lam t * z) / dScale m κ lam t)
          (Icc (-R) R) z) ∧
        |(f t (rScale m κ lam t * z) - f t 0 - f' t 0 * (rScale m κ lam t * z))
            / dScale m κ lam t - psi m z| ≤ ε ∧
        |rScale m κ lam t * (f' t (rScale m κ lam t * z) - f' t 0) / dScale m κ lam t
            - psiD1 m z| ≤ ε ∧
        |rScale m κ lam t ^ 2 * q t (rScale m κ lam t * z) / dScale m κ lam t
            - psiD2 m z| ≤ ε := by
  obtain ⟨t1, ht1, h⟩ := normalized_C2_bound H hR hε
  filter_upwards [Ioo_mem_nhdsGT ht1] with t ht
  obtain ⟨htt0, hsub, hb⟩ := h t ht.1 ht.2
  have S := scales_of_pos H.hm H.hκ H.hlam ht.1
  exact ⟨hsub, fun z hz =>
    ⟨normalized_hasDeriv H ⟨ht.1.le, htt0⟩ S.hr.le _ hsub hz, hb z hz⟩⟩

/-! ## Lemma 1: uniqueness of the minimizer -/

/-- Strict midpoint convexity of `|·|^p`, `p > 1`. -/
lemma abs_rpow_midpoint_lt {p : ℝ} (hp : 1 < p) {A B : ℝ} (h : A ≠ B) :
    |(A + B) / 2| ^ p < (|A| ^ p + |B| ^ p) / 2 := by
  rcases eq_or_ne |A| |B| with he | hne
  · have hB : B = -A := by
      rcases abs_eq_abs.mp he with h1 | h1
      · exact absurd h1 h
      · rw [h1, neg_neg]
    have hA : A ≠ 0 := by
      rintro rfl
      exact h (by rw [hB, neg_zero])
    have hpos : 0 < |A| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hA) p
    rw [hB, add_neg_cancel, zero_div, abs_zero, Real.zero_rpow (by linarith), abs_neg]
    linarith
  · have hs := (strictConvexOn_rpow hp).2 (abs_nonneg A) (abs_nonneg B) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hs
    have h1 : |(A + B) / 2| ≤ 1 / 2 * |A| + 1 / 2 * |B| := by
      rw [abs_div, abs_two]
      linarith [abs_add_le A B]
    calc |(A + B) / 2| ^ p ≤ (1 / 2 * |A| + 1 / 2 * |B|) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
      _ < 1 / 2 * |A| ^ p + 1 / 2 * |B| ^ p := hs
      _ = (|A| ^ p + |B| ^ p) / 2 := by ring

/-- **Lemma 1, proof, last sentence**, "Strict convexity of this loss gives uniqueness": a
continuous convex `v` on `[-R, R]` attaining the minimum loss `E_{m,p}` coincides with `ψ*_m` on
`[-R, R]`. -/
theorem lemma1_unique (m : ℕ) (hm : 1 ≤ m) (p : ℝ) (hp : 1 < p) (b : ℝ)
    (hb : b ∈ Ioo 1 (bMax m)) (hbal : balance m p b = 0) (R : ℝ) (hR : b < R)
    (v : ℝ → ℝ) (hvc : ContinuousOn v (Icc (-R) R)) (hvx : ConvexOn ℝ (Icc (-R) R) v)
    (hloss : ∫ z in (-R)..R, |v z - psi m z| ^ p = modelLoss m p b) :
    ∀ z ∈ Icc (-R) R, v z = psiStar m b z := by
  have hR0 : -R < R := by linarith [hb.1]
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨⟨hsc, hsx⟩, hsloss, -⟩ := lemma1_minimizer m hm p hp b hb hbal R hR
  set w : ℝ → ℝ := fun z => (v z + psiStar m b z) / 2 with hw
  have hwc : ContinuousOn w (Icc (-R) R) := (hvc.add hsc).div_const 2
  have hwx : ConvexOn ℝ (Icc (-R) R) w := by
    have h := (hvx.add hsx).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have e : w = fun z => (1 / 2 : ℝ) • (v + psiStar m b) z := by
      funext z
      simp only [hw, Pi.add_apply, smul_eq_mul]
      ring
    rw [e]; exact h
  have hwloss := modelLoss_le m hm p hp b hb hbal R hR w hwc hwx
  have hcF : ∀ u : ℝ → ℝ, ContinuousOn u (Icc (-R) R) →
      ContinuousOn (fun z => |u z - psi m z| ^ p) (Icc (-R) R) := fun u hu =>
    (Real.continuous_rpow_const hp0).comp_continuousOn
      ((hu.sub (continuous_psi m).continuousOn).abs)
  have hiF : ∀ u : ℝ → ℝ, ContinuousOn u (Icc (-R) R) →
      IntervalIntegrable (fun z => |u z - psi m z| ^ p) volume (-R) R := fun u hu =>
    (hcF u hu).intervalIntegrable_of_Icc hR0.le
  have hmid : ∀ z, w z - psi m z = ((v z - psi m z) + (psiStar m b z - psi m z)) / 2 := by
    intro z; simp only [hw]; ring
  set F : ℝ → ℝ := fun z =>
    (|v z - psi m z| ^ p + |psiStar m b z - psi m z| ^ p) / 2 - |w z - psi m z| ^ p with hF
  have hFnn : ∀ z, 0 ≤ F z := by
    intro z
    simp only [hF]
    rw [hmid z]
    rcases eq_or_ne (v z - psi m z) (psiStar m b z - psi m z) with h | h
    · rw [h]
      have : (psiStar m b z - psi m z + (psiStar m b z - psi m z)) / 2
          = psiStar m b z - psi m z := by ring
      rw [this]
      exact le_of_eq (by ring)
    · exact sub_nonneg.mpr (abs_rpow_midpoint_lt hp h).le
  have hFc : ContinuousOn F (Icc (-R) R) :=
    (((hcF v hvc).add (hcF _ hsc)).div_const 2).sub (hcF w hwc)
  have hFint : ∫ z in (-R)..R, F z
      = (modelLoss m p b + modelLoss m p b) / 2 - ∫ z in (-R)..R, |w z - psi m z| ^ p := by
    simp only [hF]
    rw [intervalIntegral.integral_sub (((hiF v hvc).add (hiF _ hsc)).div_const 2) (hiF w hwc),
      intervalIntegral.integral_div, intervalIntegral.integral_add (hiF v hvc) (hiF _ hsc),
      hloss, hsloss]
  have hF0 : ∫ z in (-R)..R, F z = 0 :=
    le_antisymm (by rw [hFint]; linarith)
      (intervalIntegral.integral_nonneg hR0.le fun z _ => hFnn z)
  have hFi : IntegrableOn F (Icc (-R) R) := hFc.integrableOn_Icc
  rw [intervalIntegral.integral_of_le hR0.le, ← integral_Icc_eq_integral_Ioc] at hF0
  have hae : F =ᵐ[volume.restrict (Icc (-R) R)] 0 :=
    (integral_eq_zero_iff_of_nonneg hFnn hFi).mp hF0
  have hEq : EqOn F 0 (Icc (-R) R) :=
    Measure.eqOn_Icc_of_ae_eq (μ := volume) hR0.ne hae hFc continuous_zero.continuousOn
  intro z hz
  by_contra hne
  have hlt := abs_rpow_midpoint_lt hp (A := v z - psi m z) (B := psiStar m b z - psi m z)
    (fun h => hne (by linarith))
  have hz0 : F z = 0 := hEq hz
  simp only [hF] at hz0
  rw [hmid z] at hz0
  linarith


/-! ## Section 2: the contact coefficients as derivatives -/

/-- The expansion (4) of `ContactHyp`, restricted to a neighbourhood of the contact inside `I`. -/
theorem ContactHyp.contactExpansion {f f' q : ℝ → ℝ → ℝ} {ℓ rI t0 κ lam : ℝ} {m : ℕ}
    (H : ContactHyp f f' q ℓ rI t0 κ lam m) : ContactExpansion q m κ lam := by
  intro η hη
  obtain ⟨δ, hδ, h⟩ := H.hrem η hη
  refine ⟨min δ (min (-ℓ) rI), lt_min hδ.1 (lt_min (by linarith [H.hℓ]) H.hrI),
    fun t x ht htδ hx => ?_⟩
  have hx1 : |x| < δ := hx.trans_le (min_le_left _ _)
  have hx2 : |x| < min (-ℓ) rI := hx.trans_le (min_le_right _ _)
  have hx3 := abs_lt.mp hx2
  exact h t x ht (htδ.trans_le (min_le_left _ _)) hx1
    ⟨by linarith [min_le_left (-ℓ) rI], by linarith [min_le_right (-ℓ) rI]⟩

/-- Section 2, "`κ = -∂_t q_t(0)|_{t=0}`": under the expansion (4), `t ↦ q_t(0)` has one-sided
derivative `-κ` at `t = 0`. -/
theorem kappa_eq_neg_deriv {q : ℝ → ℝ → ℝ} {m : ℕ} {κ lam : ℝ} (hm : 1 ≤ m)
    (hq : ContactExpansion q m κ lam) :
    HasDerivWithinAt (fun t => q t 0) (-κ) (Ici 0) 0 := by
  have hz : (0 : ℝ) ^ (2 * m) = 0 := zero_pow (by omega)
  have hq00 : q 0 0 = 0 := by
    obtain ⟨δ, hδ, h⟩ := hq 1 one_pos
    have h1 := h 0 0 le_rfl hδ (by simpa using hδ)
    simpa [hz] using h1
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, h⟩ := hq c hc
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)]
    with t ht0 htδ
  have ht0' : 0 ≤ t := ht0
  have h1 := h t 0 ht0' htδ (by simpa using hδ)
  simp only [abs_zero, hz, mul_zero, add_zero] at h1
  rw [hq00]
  simp only [sub_zero, smul_eq_mul, Real.norm_eq_abs]
  rw [abs_of_nonneg ht0']
  have e : q t 0 - t * -κ = q t 0 - -κ * t := by ring
  rw [e]; exact h1

/-- Section 2, "`λ = q_0^{(2m)}(0)/(2m)!`", limit form: under the expansion (4),
`q_0(x)/x^{2m} → λ` as `x → 0`. -/
theorem lam_eq_limit {q : ℝ → ℝ → ℝ} {m : ℕ} {κ lam : ℝ} (hq : ContactExpansion q m κ lam) :
    Tendsto (fun x => q 0 x / x ^ (2 * m)) (𝓝[≠] 0) (𝓝 lam) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hq (ε / 2) (by positivity)
  have hball : {x : ℝ | |x| < δ} ∈ 𝓝 (0 : ℝ) := by
    have h1 : Metric.ball (0 : ℝ) δ ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hδ
    convert h1 using 1
    ext x; simp
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hball] with x hx0 hxδ
  have hx0' : x ≠ 0 := hx0
  have h1 := h 0 x le_rfl hδ hxδ
  have hpow : 0 < |x| ^ (2 * m) := pow_pos (abs_pos.mpr hx0') _
  have hxe : |x| ^ (2 * m) = x ^ (2 * m) := Even.pow_abs (even_two_mul m) x
  rw [hxe] at h1 hpow
  rw [Real.dist_eq]
  have e : q 0 x / x ^ (2 * m) - lam = (q 0 x - (-κ * 0 + lam * x ^ (2 * m))) / x ^ (2 * m) := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos hpow, div_lt_iff₀ hpow]
  calc |q 0 x - (-κ * 0 + lam * x ^ (2 * m))| ≤ ε / 2 * (0 + x ^ (2 * m)) := h1
    _ < ε * x ^ (2 * m) := by nlinarith

/-- A real polynomial that is `o(x^n)` at `0` has vanishing coefficients through order `n`. -/
lemma poly_coeff_zero_of_isLittleO : ∀ (n : ℕ) (p : Polynomial ℝ),
    (fun x : ℝ => p.eval x) =o[𝓝[≠] 0] (fun x : ℝ => x ^ n) → ∀ k ≤ n, p.coeff k = 0 := by
  have hzero : ∀ (n : ℕ) (p : Polynomial ℝ),
      (fun x : ℝ => p.eval x) =o[𝓝[≠] 0] (fun x : ℝ => x ^ n) → p.coeff 0 = 0 := by
    intro n p hp
    have hO : (fun x : ℝ => x ^ n) =O[𝓝[≠] 0] (fun _ : ℝ => (1 : ℝ)) :=
      (((continuous_pow n).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).isBigO_one ℝ
    have h1 : Tendsto (fun x : ℝ => p.eval x) (𝓝[≠] 0) (𝓝 0) :=
      (Asymptotics.isLittleO_one_iff ℝ).mp (hp.trans_isBigO hO)
    have h2 : Tendsto (fun x : ℝ => p.eval x) (𝓝[≠] 0) (𝓝 (p.eval 0)) :=
      (p.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact tendsto_nhds_unique h2 h1
  intro n
  induction n with
  | zero =>
    intro p hp k hk
    obtain rfl : k = 0 := by omega
    exact hzero 0 p hp
  | succ n ih =>
    intro p hp k hk
    have h0 := hzero (n + 1) p hp
    have hq : (fun x : ℝ => p.divX.eval x) =o[𝓝[≠] 0] (fun x : ℝ => x ^ n) := by
      rw [Asymptotics.isLittleO_iff] at hp ⊢
      intro c hc
      filter_upwards [hp hc, self_mem_nhdsWithin] with x hx hx0
      have hx0' : x ≠ 0 := hx0
      have hxpos : 0 < |x| := abs_pos.mpr hx0'
      have e : p.eval x = p.divX.eval x * x := by
        conv_lhs => rw [← Polynomial.divX_mul_X_add p, h0]
        simp
      rw [e] at hx
      simp only [Real.norm_eq_abs, abs_mul, abs_pow, pow_succ] at hx ⊢
      have h3 : |Polynomial.eval x p.divX| * |x| ≤ (c * |x| ^ n) * |x| := by linarith
      exact le_of_mul_le_mul_right h3 hxpos
    rcases k with _ | k
    · exact h0
    · rw [← Polynomial.coeff_divX]
      exact ih p.divX hq k (by omega)

/-- Section 2, "`λ = q_0^{(2m)}(0)/(2m)!`, with all lower spatial derivatives through order
`2m-1` zero": if `q_0` is `2m` times continuously differentiable near `0` and satisfies the
expansion (4), then `q_0^{(k)}(0) = 0` for `k < 2m` and `q_0^{(2m)}(0) = (2m)! λ`. -/
theorem spatial_derivs_at_contact {q : ℝ → ℝ → ℝ} {m : ℕ} {κ lam : ℝ}
    (hq : ContactExpansion q m κ lam) (hsm : ContDiffAt ℝ (2 * m : ℕ) (q 0) 0) :
    (∀ k < 2 * m, iteratedDeriv k (q 0) 0 = 0) ∧
      iteratedDeriv (2 * m) (q 0) 0 = (2 * m).factorial * lam := by
  set n : ℕ := 2 * m with hn
  obtain ⟨u, hu, hcd⟩ := hsm.contDiffOn le_rfl (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hu
  have h0s : (0 : ℝ) ∈ Metric.ball (0 : ℝ) ε := Metric.mem_ball_self hε
  have hT := taylor_isLittleO (convex_ball (0 : ℝ) ε) h0s (hcd.mono hball)
  rw [Metric.isOpen_ball.nhdsWithin_eq h0s] at hT
  set a : ℕ → ℝ := fun k => iteratedDeriv k (q 0) 0 with ha
  have hak : ∀ k, iteratedDerivWithin k (q 0) (Metric.ball (0 : ℝ) ε) 0 = a k := fun k =>
    iteratedDerivWithin_of_isOpen Metric.isOpen_ball h0s
  set P : Polynomial ℝ := ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (a k / k.factorial) * Polynomial.X ^ k - Polynomial.C lam * Polynomial.X ^ n
    with hP
  have hPeval : ∀ x : ℝ, P.eval x
      = (q 0 x - lam * x ^ n) - (q 0 x - taylorWithinEval (q 0) n (Metric.ball (0 : ℝ) ε) 0 x) := by
    intro x
    rw [taylor_within_apply]
    simp only [hP, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hak, sub_zero, smul_eq_mul]
    have : ∀ k, a k / (k.factorial : ℝ) * x ^ k = ((k.factorial : ℝ))⁻¹ * x ^ k * a k := by
      intro k; rw [div_eq_mul_inv]; ring
    simp only [this]
    ring
  have hexp : (fun x : ℝ => q 0 x - lam * x ^ n) =o[𝓝 0] (fun x : ℝ => x ^ n) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ, hδ, h⟩ := hq c hc
    have hb : {x : ℝ | |x| < δ} ∈ 𝓝 (0 : ℝ) := by
      have h1 : Metric.ball (0 : ℝ) δ ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hδ
      convert h1 using 1
      ext x; simp
    filter_upwards [hb] with x hx
    have h1 := h 0 x le_rfl hδ hx
    simp only [Real.norm_eq_abs, abs_pow]
    have e : q 0 x - lam * x ^ n = q 0 x - (-κ * 0 + lam * x ^ (2 * m)) := by rw [hn]; ring
    rw [e]
    calc |q 0 x - (-κ * 0 + lam * x ^ (2 * m))| ≤ c * (0 + |x| ^ (2 * m)) := h1
      _ = c * |x| ^ n := by rw [hn]; ring
  have hTn : (fun x : ℝ => q 0 x - taylorWithinEval (q 0) n (Metric.ball (0 : ℝ) ε) 0 x)
      =o[𝓝 0] (fun x : ℝ => x ^ n) := by
    simpa using hT
  have hPo : (fun x : ℝ => P.eval x) =o[𝓝[≠] 0] (fun x : ℝ => x ^ n) := by
    have h := (hexp.sub hTn).mono (nhdsWithin_le_nhds (s := {0}ᶜ))
    exact h.congr_left fun x => (hPeval x).symm
  have hcoef := poly_coeff_zero_of_isLittleO n P hPo
  have hPc : ∀ k ≤ n, P.coeff k = a k / k.factorial - if k = n then lam else 0 := by
    intro k hk
    have hk' : k < n + 1 := by omega
    simp [hP, hk']
  constructor
  · intro k hk
    have h1 := hcoef k hk.le
    rw [hPc k hk.le, if_neg hk.ne, sub_zero] at h1
    have hf : (k.factorial : ℝ) ≠ 0 := by positivity
    exact (div_eq_zero_iff.mp h1).resolve_right hf
  · have h1 := hcoef n le_rfl
    rw [hPc n le_rfl, if_pos rfl] at h1
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    have h2 : a n / n.factorial = lam := by linarith
    have h3 : a n = n.factorial * lam := by
      rw [← h2]; field_simp
    exact h3

/-- Section 2, the three identifications of `κ` and `λ` under the hypotheses (4) of Theorem 1. -/
theorem ContactHyp.contact_coefficients {f f' q : ℝ → ℝ → ℝ} {ℓ rI t0 κ lam : ℝ} {m : ℕ}
    (H : ContactHyp f f' q ℓ rI t0 κ lam m) :
    HasDerivWithinAt (fun t => q t 0) (-κ) (Ici 0) 0 ∧
      Tendsto (fun x => q 0 x / x ^ (2 * m)) (𝓝[≠] 0) (𝓝 lam) ∧
      (ContDiffAt ℝ (2 * m : ℕ) (q 0) 0 →
        (∀ k < 2 * m, iteratedDeriv k (q 0) 0 = 0) ∧
          iteratedDeriv (2 * m) (q 0) 0 = (2 * m).factorial * lam) :=
  ⟨kappa_eq_neg_deriv H.hm H.contactExpansion, lam_eq_limit H.contactExpansion,
    spatial_derivs_at_contact H.contactExpansion⟩

end

end PredictConvexFitLoss

#print axioms PredictConvexFitLoss.restricted_loss_ge
#print axioms PredictConvexFitLoss.E2_le_restricted
#print axioms PredictConvexFitLoss.restricted_ge_ennreal
#print axioms PredictConvexFitLoss.restricted_loss_ge_lintegral
#print axioms PredictConvexFitLoss.deficit_width
#print axioms PredictConvexFitLoss.budget_le_iff
#print axioms PredictConvexFitLoss.budget_boundary
#print axioms PredictConvexFitLoss.budget_boundary_ninehalf
#print axioms PredictConvexFitLoss.budget_le_iff_ninehalf
#print axioms PredictConvexFitLoss.transfer_ninehalf
#print axioms PredictConvexFitLoss.sqError_quadratic
#print axioms PredictConvexFitLoss.support_homogeneous_convex
#print axioms PredictConvexFitLoss.hasDerivAt_psi
#print axioms PredictConvexFitLoss.hasDerivAt_psiD1
#print axioms PredictConvexFitLoss.normalized_zero
#print axioms PredictConvexFitLoss.normalized_hasDeriv
#print axioms PredictConvexFitLoss.normalized_C2_bound
#print axioms PredictConvexFitLoss.normalized_tendsto_C2
#print axioms PredictConvexFitLoss.lemma1_unique
#print axioms PredictConvexFitLoss.kappa_eq_neg_deriv
#print axioms PredictConvexFitLoss.lam_eq_limit
#print axioms PredictConvexFitLoss.spatial_derivs_at_contact
#print axioms PredictConvexFitLoss.ContactHyp.contact_coefficients
