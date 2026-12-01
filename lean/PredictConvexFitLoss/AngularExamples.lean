/-
Sections 4.4 and 4.5: the angular examples.

* Composite target `f_t(θ) = exp((1+t) e^{cos θ - 1})`: the hypotheses of Theorem 2 (eq. (12))
  with `(m, κ, λ) = (1, e, 3e)`, and the three laws of eq. (20).
* Exponential-cosine family `f_t(θ) = e^{(1+t) cos θ}` of eq. (21): `L f_t`, contact data
  `(1, e, 3e/2)`, global positivity, and the `p = 2` law.
* Fourfold and two-harmonic families of eq. (21), and the two-contact target
  `1 + (1+t) cos(2θ)/3`: contacts, contact data and global positivity, in the form of the
  hypotheses of a multi-contact angular theorem.

Throughout `L h = h'' + h` and `E_p(t) = inf_{h ∈ H} ∫_T |h - f_t|^p`.
-/
import PredictConvexFitLoss.Theorem2
import PredictConvexFitLoss.ExampleTargets
import PredictConvexFitLoss.RepresentationCounterexample

open MeasureTheory Set Filter Topology
open Real

namespace PredictConvexFitLoss

noncomputable section

/-- `E_p(t) = inf_{h ∈ H} ∫_T |h - f_t|^p dθ`, the angular `L^p` loss of Theorem 2. -/
def angLoss (f : ℝ → ℝ → ℝ) (p t : ℝ) : ℝ :=
  sInf ((fun h : ℝ → ℝ => ∫ θ in (-π)..π, |h θ - f t θ| ^ p) '' supportClass)

/-! ## Generic tools for contact expansions -/

/-- A contact expansion holds with `δ` inside any prescribed interval `(0, t0)`. -/
theorem ContactExpansion.to_hrem {q : ℝ → ℝ → ℝ} {m : ℕ} {κ lam t0 : ℝ} (ht0 : 0 < t0)
    (h : ContactExpansion q m κ lam) :
    ∀ η > 0, ∃ δ ∈ Ioo 0 t0, ∀ t x : ℝ, 0 ≤ t → t < δ → |x| < δ →
      |q t x - (-κ * t + lam * x ^ (2 * m))| ≤ η * (t + |x| ^ (2 * m)) := by
  intro η hη
  obtain ⟨δ, hδ, H⟩ := h η hη
  refine ⟨min δ (t0 / 2), ⟨lt_min hδ (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩,
    fun t x ht htd hx => ?_⟩
  exact H t x ht (htd.trans_le (min_le_left _ _)) (hx.trans_le (min_le_left _ _))

/-- Rescaling the angle: if `q` has quadratic contact data `(κ, μ)` then `x ↦ q_t(k x)` has
contact data `(κ, μ k²)`, for `k ≥ 1`. -/
theorem ContactExpansion.scale {q : ℝ → ℝ → ℝ} {κ μ k : ℝ} (hk : 1 ≤ k)
    (h : ContactExpansion q 1 κ μ) :
    ContactExpansion (fun t x => q t (k * x)) 1 κ (μ * k ^ 2) := by
  intro η hη
  have hk0 : 0 < k := by linarith
  obtain ⟨δ, hδ, H⟩ := h (η / k ^ 2) (by positivity)
  refine ⟨δ / k, by positivity, fun t x ht htd hx => ?_⟩
  have hdk : δ / k ≤ δ := div_le_self hδ.le hk
  have hkx : |k * x| < δ := by
    rw [abs_mul, abs_of_pos hk0]
    have := (lt_div_iff₀ hk0).1 hx
    linarith
  have hb := H t (k * x) ht (htd.trans_le hdk) hkx
  simp only [mul_one] at hb ⊢
  have e1 : μ * (k * x) ^ 2 = μ * k ^ 2 * x ^ 2 := by ring
  have e2 : η / k ^ 2 * (t + |k * x| ^ 2) = η * t / k ^ 2 + η * |x| ^ 2 := by
    rw [abs_mul, abs_of_pos hk0]
    field_simp
  have e3 : η * t / k ^ 2 ≤ η * t := div_le_self (mul_nonneg hη.le ht) (one_le_pow₀ hk)
  rw [e1, e2] at hb
  linarith

/-- Chain rule for quadratic contacts. If `q_t(θ) = ψ(t, 1 - cos θ)` with `ψ` differentiable at
the origin, `ψ(0,0) = 0`, `∂_t ψ(0,0) = -κ` and `∂_u ψ(0,0) = 2λ > 0`, then
`q_t(θ) = -κ t + λ θ² + o(t + θ²)`. -/
theorem contact_of_psi {ψ : ℝ × ℝ → ℝ} {κ lam : ℝ} (hlam : 0 < lam)
    (hd : DifferentiableAt ℝ ψ ((0 : ℝ), (0 : ℝ))) (h0 : ψ ((0 : ℝ), (0 : ℝ)) = 0)
    (hpt : HasDerivAt (fun s : ℝ => ψ (s, 0)) (-κ) 0)
    (hpu : HasDerivAt (fun u : ℝ => ψ (0, u)) (2 * lam) 0) :
    ContactExpansion (fun t θ => ψ (t, 1 - cos θ)) 1 κ lam := by
  have hF : HasFDerivAt ψ (fderiv ℝ ψ ((0 : ℝ), (0 : ℝ))) ((0 : ℝ), (0 : ℝ)) := hd.hasFDerivAt
  generalize fderiv ℝ ψ ((0 : ℝ), (0 : ℝ)) = L at hF
  have hL1 : L ((1 : ℝ), (0 : ℝ)) = -κ := by
    have hc : HasDerivAt (fun s : ℝ => (s, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) 0 :=
      (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have h : HasDerivAt (fun s : ℝ => ψ (s, 0)) (L ((1 : ℝ), (0 : ℝ))) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun s : ℝ => (s, (0 : ℝ))) hF hc
    exact h.unique hpt
  have hL2 : L ((0 : ℝ), (1 : ℝ)) = 2 * lam := by
    have hc : HasDerivAt (fun s : ℝ => ((0 : ℝ), s)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id' (0 : ℝ))
    have h : HasDerivAt (fun s : ℝ => ψ (0, s)) (L ((0 : ℝ), (1 : ℝ))) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun s : ℝ => ((0 : ℝ), s)) hF hc
    exact h.unique hpu
  have hL : ∀ t u : ℝ, L (t, u) = -κ * t + 2 * lam * u := by
    intro t u
    have e : ((t, u) : ℝ × ℝ) = t • ((1 : ℝ), (0 : ℝ)) + u • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [e, map_add, map_smul, map_smul, hL1, hL2]
    simp only [smul_eq_mul]
    ring
  intro η hη
  have hlo := hasFDerivAt_iff_isLittleO_nhds_zero.1 hF
  have hev := hlo.def (half_pos hη)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  have hexp : ∀ t u : ℝ, |t| < ε → |u| < ε →
      |ψ (t, u) - (-κ * t + 2 * lam * u)| ≤ η / 2 * (|t| + |u|) := by
    intro t u ht hu
    have hn : ‖((t, u) : ℝ × ℝ)‖ = max |t| |u| := by
      rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs]
    have hb := hball (y := ((t, u) : ℝ × ℝ)) (by rw [dist_zero_right, hn]; exact max_lt ht hu)
    have e1 : ((0 : ℝ), (0 : ℝ)) + ((t, u) : ℝ × ℝ) = (t, u) := by simp
    rw [e1, h0, hL, Real.norm_eq_abs, sub_zero, hn] at hb
    have h1 : max |t| |u| ≤ |t| + |u| :=
      max_le (by linarith [abs_nonneg u]) (by linarith [abs_nonneg t])
    exact hb.trans (mul_le_mul_of_nonneg_left h1 (half_pos hη).le)
  refine ⟨min (min 1 ε) (η / lam), by positivity, fun t θ ht htd hθ => ?_⟩
  have hθ1 : |θ| < 1 := hθ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hθε : |θ| < ε := hθ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have htε : t < ε := htd.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hθη : |θ| < η / lam := hθ.trans_le (min_le_right _ _)
  have hθη' : |θ| * lam < η := (lt_div_iff₀ hlam).1 hθη
  have ha0 := abs_nonneg θ
  have hsq := sq_abs θ
  have hθ2 : θ ^ 2 ≤ |θ| := by nlinarith
  have hc := Real.cos_bound (x := θ) hθ1.le
  have h4 : |θ| ^ 4 = θ ^ 4 := by rw [← abs_pow]; exact abs_of_nonneg (by positivity)
  rw [h4, abs_le] at hc
  have hu0 : 0 ≤ 1 - cos θ := by linarith [Real.cos_le_one θ]
  have hu1 : 1 - cos θ ≤ θ ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have hb := hexp t (1 - cos θ) (by rwa [abs_of_nonneg ht])
    (by rw [abs_of_nonneg hu0]; linarith)
  rw [abs_of_nonneg ht, abs_of_nonneg hu0, abs_le] at hb
  have A1 := mul_le_mul_of_nonneg_left hc.1 hlam.le
  have A2 := mul_le_mul_of_nonneg_left hc.2 hlam.le
  have h7 : lam * θ ^ 2 ≤ η := by nlinarith
  have he4 : lam * θ ^ 4 ≤ η * θ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right h7 (sq_nonneg θ)]
  have h8 := mul_nonneg hη.le ht
  have h9 := mul_nonneg hη.le (sq_nonneg θ)
  have h10 := mul_le_mul_of_nonneg_left hu1 (half_pos hη).le
  show |ψ (t, 1 - cos θ) - (-κ * t + lam * θ ^ (2 * 1))| ≤ η * (t + |θ| ^ (2 * 1))
  simp only [mul_one]
  rw [hsq, abs_le]
  generalize ψ (t, 1 - cos θ) = X at hb ⊢
  generalize cos θ = c at *
  constructor <;> linarith

/-- Contact expansion for `q_t(x) = ψ(t, 1 - cos(k x))`, in the form used by the angular
theorems: `∂_t ψ = -κ`, `∂_u ψ = 2μ`, `λ = μ k²`. -/
theorem psi_hrem {ψ : ℝ × ℝ → ℝ} {κ μ lam k t0 : ℝ} (ht0 : 0 < t0) (hk : 1 ≤ k) (hμ : 0 < μ)
    (hlam : lam = μ * k ^ 2)
    (hd : DifferentiableAt ℝ ψ ((0 : ℝ), (0 : ℝ))) (h0 : ψ ((0 : ℝ), (0 : ℝ)) = 0)
    (hpt : HasDerivAt (fun s : ℝ => ψ (s, 0)) (-κ) 0)
    (hpu : HasDerivAt (fun u : ℝ => ψ (0, u)) (2 * μ) 0) :
    ∀ η > 0, ∃ δ ∈ Ioo 0 t0, ∀ t x : ℝ, 0 ≤ t → t < δ → |x| < δ →
      |ψ (t, 1 - cos (k * x)) - (-κ * t + lam * x ^ (2 * 1))| ≤ η * (t + |x| ^ (2 * 1)) := by
  subst hlam
  exact ((contact_of_psi hμ hd h0 hpt hpu).scale hk).to_hrem ht0

/-- If `cos(Kθ) = 1` and `K s = 2π`, then `θ ≡ j s (mod 2π)` for some `j < K`. -/
theorem exists_contact_of_cos_eq_one {K : ℕ} [NeZero K] {s θ : ℝ} (hs : (K : ℝ) * s = 2 * π)
    (h : cos ((K : ℝ) * θ) = 1) : ∃ j : Fin K, cos (θ - ((j : ℕ) : ℝ) * s) = 1 := by
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h
  have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hKz : (0 : ℤ) < K := by exact_mod_cast hK
  have hr0 : 0 ≤ n % (K : ℤ) := Int.emod_nonneg _ hKz.ne'
  have hr1 : n % (K : ℤ) < K := Int.emod_lt_of_pos _ hKz
  have hjlt : (n % (K : ℤ)).toNat < K := by omega
  refine ⟨⟨(n % (K : ℤ)).toNat, hjlt⟩, ?_⟩
  have hcast : (((n % (K : ℤ)).toNat : ℕ) : ℝ) = ((n % (K : ℤ) : ℤ) : ℝ) := by
    have : (((n % (K : ℤ)).toNat : ℕ) : ℤ) = n % (K : ℤ) := Int.toNat_of_nonneg hr0
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) this
  have hdecomp : (n : ℝ) = (K : ℝ) * ((n / (K : ℤ) : ℤ) : ℝ) + ((n % (K : ℤ) : ℤ) : ℝ) := by
    have := Int.mul_ediv_add_emod n (K : ℤ)
    exact_mod_cast (congrArg (fun z : ℤ => (z : ℝ)) this).symm
  have hθ : θ = (n : ℝ) * s := by
    have h1 : (K : ℝ) * θ = (K : ℝ) * ((n : ℝ) * s) := by
      rw [← hn]
      linear_combination (-(n : ℝ)) * hs
    exact mul_left_cancel₀ hK0.ne' h1
  have harg : θ - (((n % (K : ℤ)).toNat : ℕ) : ℝ) * s = ((n / (K : ℤ) : ℤ) : ℝ) * (2 * π) := by
    rw [hθ, hcast, hdecomp, ← hs]
    ring
  show cos (θ - (((n % (K : ℤ)).toNat : ℕ) : ℝ) * s) = 1
  rw [harg]
  exact Real.cos_int_mul_two_pi _

/-- Equally spaced contacts `j s`, `j < K`, are strictly increasing. -/
theorem contacts_strictMono {K : ℕ} {s : ℝ} (hs : 0 < s) :
    StrictMono (fun j : Fin K => ((j : ℕ) : ℝ) * s) := by
  intro i j hij
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hij) hs

/-- Equally spaced contacts `j s`, `j < K`, `K s = 2π`, lie within one period. -/
theorem contacts_span {K : ℕ} {s : ℝ} (hs : 0 < s) (hK : (K : ℝ) * s = 2 * π) (i j : Fin K) :
    ((j : ℕ) : ℝ) * s < ((i : ℕ) : ℝ) * s + 2 * π := by
  have h1 : ((j : ℕ) : ℝ) * s < (K : ℝ) * s :=
    mul_lt_mul_of_pos_right (by exact_mod_cast j.2) hs
  have h2 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) * s := by positivity
  linarith

theorem hasDerivAt_cos_mul (k θ : ℝ) :
    HasDerivAt (fun x : ℝ => cos (k * x)) (-(k * sin (k * θ))) θ := by
  have h := ((hasDerivAt_id' θ).const_mul k).cos
  convert h using 1
  ring

theorem hasDerivAt_sin_mul (k θ : ℝ) :
    HasDerivAt (fun x : ℝ => sin (k * x)) (k * cos (k * θ)) θ := by
  have h := ((hasDerivAt_id' θ).const_mul k).sin
  convert h using 1
  ring

theorem cos_nat_mul_periodic (K : ℕ) (θ : ℝ) :
    cos ((K : ℝ) * (θ + 2 * π)) = cos ((K : ℝ) * θ) := by
  rw [show (K : ℝ) * (θ + 2 * π) = (K : ℝ) * θ + (K : ℝ) * (2 * π) by ring]
  exact Real.cos_add_nat_mul_two_pi _ K

/-! ## Section 4.4: the composite target `f_t(θ) = exp((1+t) e^{cos θ - 1})` -/

/-- `∂_θ f_t` for the composite target. -/
def dNest (t θ : ℝ) : ℝ := fNest t θ * ((1 + t) * (exp (cos θ - 1) * (-sin θ)))

/-- `∂_θ² f_t` for the composite target. -/
def ddNest (t θ : ℝ) : ℝ :=
  fNest t θ * ((1 + t) * (exp (cos θ - 1) * (-sin θ)))
      * ((1 + t) * (exp (cos θ - 1) * (-sin θ)))
    + fNest t θ * ((1 + t) * (exp (cos θ - 1) * (-sin θ) * (-sin θ)
      + exp (cos θ - 1) * (-cos θ)))

theorem nest_hasDerivAt (t θ : ℝ) : HasDerivAt (fNest t) (dNest t θ) θ := by
  have hE : HasDerivAt (fun x : ℝ => exp (cos x - 1)) (exp (cos θ - 1) * (-sin θ)) θ :=
    ((Real.hasDerivAt_cos θ).sub_const 1).exp
  have h : HasDerivAt (fun x : ℝ => exp ((1 + t) * exp (cos x - 1)))
      (exp ((1 + t) * exp (cos θ - 1)) * ((1 + t) * (exp (cos θ - 1) * (-sin θ)))) θ :=
    (hE.const_mul (1 + t)).exp
  exact h

theorem nest_hasDerivAt2 (t θ : ℝ) : HasDerivAt (dNest t) (ddNest t θ) θ := by
  have hE : HasDerivAt (fun x : ℝ => exp (cos x - 1)) (exp (cos θ - 1) * (-sin θ)) θ :=
    ((Real.hasDerivAt_cos θ).sub_const 1).exp
  have h : HasDerivAt (fun y => fNest t y * ((1 + t) * (exp (cos y - 1) * (-sin y))))
      (fNest t θ * ((1 + t) * (exp (cos θ - 1) * (-sin θ)))
          * ((1 + t) * (exp (cos θ - 1) * (-sin θ)))
        + fNest t θ * ((1 + t) * (exp (cos θ - 1) * (-sin θ) * (-sin θ)
          + exp (cos θ - 1) * (-cos θ)))) θ :=
    (nest_hasDerivAt t θ).mul ((hE.mul (Real.hasDerivAt_sin θ).neg).const_mul (1 + t))
  exact h

/-- `f_t'' + f_t = L f_t`. -/
theorem nest_Lop (t θ : ℝ) : ddNest t θ + fNest t θ = Lop (fNest t) θ := by
  have h1 : deriv (fNest t) = dNest t := funext fun y => (nest_hasDerivAt t y).deriv
  rw [Lop, h1, (nest_hasDerivAt2 t θ).deriv]

theorem nest_hpos : ∀ t ∈ Ico (0 : ℝ) 1, ∀ θ, 0 < fNest t θ := fun _ _ _ => exp_pos _

theorem nest_hper : ∀ t ∈ Ico (0 : ℝ) 1, Function.Periodic (fNest t) (2 * π) := by
  intro t _ θ
  simp only [fNest, Real.cos_add_two_pi]

theorem nest_cont : ContinuousOn (Function.uncurry fNest) (Ico (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
  have h : Continuous fun p : ℝ × ℝ => fNest p.1 p.2 := by
    unfold fNest
    fun_prop
  exact h.continuousOn

theorem nest_cont' : ContinuousOn (Function.uncurry dNest) (Ico (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
  have h : Continuous fun p : ℝ × ℝ => dNest p.1 p.2 := by
    unfold dNest fNest
    fun_prop
  exact h.continuousOn

theorem nest_cont'' :
    ContinuousOn (Function.uncurry ddNest) (Ico (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
  have h : Continuous fun p : ℝ × ℝ => ddNest p.1 p.2 := by
    unfold ddNest fNest
    fun_prop
  exact h.continuousOn

theorem nest_hq00 : ddNest 0 0 + fNest 0 0 = 0 := by
  rw [nest_Lop]
  exact nest_L0_zero 0 Real.cos_zero

theorem nest_hqpos : ∀ θ, cos θ ≠ 1 → 0 < ddNest 0 θ + fNest 0 θ := by
  intro θ hθ
  rw [nest_Lop]
  exact nest_L0_pos θ hθ

/-- Contact data `(m, κ, λ) = (1, e, 3e)` of the composite target. -/
theorem nest_hrem : ∀ η > 0, ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ t θ : ℝ, 0 ≤ t → t < δ → |θ| < δ →
    |ddNest t θ + fNest t θ - (-exp 1 * t + 3 * exp 1 * θ ^ (2 * 1))|
      ≤ η * (t + |θ| ^ (2 * 1)) := by
  intro η hη
  obtain ⟨δ, hδ, H⟩ := nest_contact.to_hrem one_pos η hη
  refine ⟨δ, hδ, fun t θ ht htd hθ => ?_⟩
  rw [nest_Lop]
  exact H t θ ht htd hθ

/-- **Theorem 2 for the composite target** (Section 4.4): for every `p > 1`, with `b = b_{1,p}`
the balance root and `E_{1,p} = modelLoss 1 p b`,
`E_p(t) ~ α^p σ E_{1,p} t^{p + (2p+1)/2}` with `(κ, λ) = (e, 3e)`. -/
theorem nest_law {p b : ℝ} (hp : 1 < p) (hb : b ∈ Ioo 1 (bMax 1)) (hbal : balance 1 p b = 0) :
    Tendsto
      (fun t => angLoss fNest p t
        / (alpha 1 (exp 1) (3 * exp 1) ^ p * sigma 1 (exp 1) (3 * exp 1) * modelLoss 1 p b
          * t ^ lawExponent 1 p))
      (𝓝[>] 0) (𝓝 1) :=
  (theorem2 one_pos nest_hpos nest_hper nest_cont nest_cont' nest_cont'' (fun t _ => nest_hasDerivAt t)
    (fun t _ => nest_hasDerivAt2 t) (exp_pos 1) (mul_pos (by norm_num) (exp_pos 1)) le_rfl
    nest_hq00 nest_hqpos nest_hrem hp hb hbal).1

/-- Eq. (20), `p = 2`: `E_2(t) ~ (e²/16) E_{1,2} t^{9/2}`. -/
theorem nest_law_p2 :
    Tendsto
      (fun t => angLoss fNest 2 t
        / (exp 1 ^ 2 / 16 * modelLoss 1 2 (b2 1) * t ^ (9 / 2 : ℝ)))
      (𝓝[>] 0) (𝓝 1) := by
  have h := nest_law (p := 2) (by norm_num) (b2_mem 1 le_rfl) (b2_balance 1 le_rfl)
  rw [Real.rpow_two, nest_coeff_p2, nest_exponent_p2] at h
  exact h

/-- Eq. (20), `p = 3`: `E_3(t) ~ (e³/64) E_{1,3} t^{13/2}`, `E_{1,3} = modelLoss 1 3 b` with `b`
the balance root for `p = 3`. -/
theorem nest_law_p3 {b : ℝ} (hb : b ∈ Ioo 1 (bMax 1)) (hbal : balance 1 3 b = 0) :
    Tendsto
      (fun t => angLoss fNest 3 t
        / (exp 1 ^ 3 / 64 * modelLoss 1 3 b * t ^ (13 / 2 : ℝ)))
      (𝓝[>] 0) (𝓝 1) := by
  have h := nest_law (p := 3) (by norm_num) hb hbal
  have e : alpha 1 (exp 1) (3 * exp 1) ^ (3 : ℝ) = alpha 1 (exp 1) (3 * exp 1) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast]
    norm_num
  rw [e, nest_coeff_p3, nest_exponent_p3] at h
  exact h

/-- Eq. (20), `p = 3/2`: `E_{3/2}(t) ~ (e^{3/2}/8) E_{1,3/2} t^{7/2}`, `E_{1,3/2} =
modelLoss 1 (3/2) b` with `b` the balance root for `p = 3/2`. -/
theorem nest_law_p32 {b : ℝ} (hb : b ∈ Ioo 1 (bMax 1)) (hbal : balance 1 (3 / 2) b = 0) :
    Tendsto
      (fun t => angLoss fNest (3 / 2) t
        / (exp 1 ^ (3 / 2 : ℝ) / 8 * modelLoss 1 (3 / 2) b * t ^ (7 / 2 : ℝ)))
      (𝓝[>] 0) (𝓝 1) := by
  have h := nest_law (p := 3 / 2) (by norm_num) hb hbal
  rw [nest_coeff_p32, nest_exponent_p32] at h
  exact h

/-- Eq. (20) with the balance roots supplied by Lemma 1: the three roots exist, are unique, and
the three laws hold. -/
theorem nest_laws :
    Tendsto (fun t => angLoss fNest 2 t
        / (exp 1 ^ 2 / 16 * modelLoss 1 2 (b2 1) * t ^ (9 / 2 : ℝ))) (𝓝[>] 0) (𝓝 1) ∧
    (∃! b : ℝ, (b ∈ Ioo 1 (bMax 1) ∧ balance 1 3 b = 0) ∧
      Tendsto (fun t => angLoss fNest 3 t
        / (exp 1 ^ 3 / 64 * modelLoss 1 3 b * t ^ (13 / 2 : ℝ))) (𝓝[>] 0) (𝓝 1)) ∧
    (∃! b : ℝ, (b ∈ Ioo 1 (bMax 1) ∧ balance 1 (3 / 2) b = 0) ∧
      Tendsto (fun t => angLoss fNest (3 / 2) t
        / (exp 1 ^ (3 / 2 : ℝ) / 8 * modelLoss 1 (3 / 2) b * t ^ (7 / 2 : ℝ)))
        (𝓝[>] 0) (𝓝 1)) := by
  refine ⟨nest_law_p2, ?_, ?_⟩
  · obtain ⟨b, hb, hu⟩ := balance_existsUnique 1 le_rfl 3 (by norm_num)
    exact ⟨b, ⟨hb, nest_law_p3 hb.1 hb.2⟩, fun y hy => hu y hy.1⟩
  · obtain ⟨b, hb, hu⟩ := balance_existsUnique 1 le_rfl (3 / 2) (by norm_num)
    exact ⟨b, ⟨hb, nest_law_p32 hb.1 hb.2⟩, fun y hy => hu y hy.1⟩

/-- The `p = 2` law of the composite target in the closed form of Theorem 1:
`E_2(t) ~ (80√5/567) e^{9/2} / (3e)^{5/2} t^{9/2}`. -/
theorem nest_law_ninehalf :
    Tendsto
      (fun t => angLoss fNest 2 t
        / (80 * √5 / 567 * (exp 1 ^ (9 / 2 : ℝ) / (3 * exp 1) ^ (5 / 2 : ℝ)) * t ^ (9 / 2 : ℝ)))
      (𝓝[>] 0) (𝓝 1) := by
  have h := nest_law (p := 2) (by norm_num) (b2_mem 1 le_rfl) (b2_balance 1 le_rfl)
  rw [Real.rpow_two, coeff_ninehalf _ _ (exp_pos 1) (mul_pos (by norm_num) (exp_pos 1)),
    nest_exponent_p2] at h
  exact h

/-! ## Section 4.5, eq. (21): the exponential-cosine family `f_t(θ) = e^{(1+t) cos θ}` -/

/-- `f^exp_t(θ) = e^{(1+t) cos θ}`. -/
def fExp (t θ : ℝ) : ℝ := exp ((1 + t) * cos θ)

/-- `∂_θ f^exp_t`. -/
def dExp (t θ : ℝ) : ℝ := fExp t θ * ((1 + t) * (-sin θ))

/-- `∂_θ² f^exp_t`. -/
def ddExp (t θ : ℝ) : ℝ :=
  fExp t θ * ((1 + t) * (-sin θ)) * ((1 + t) * (-sin θ)) + fExp t θ * ((1 + t) * (-cos θ))

theorem exp_hasDerivAt (t θ : ℝ) : HasDerivAt (fExp t) (dExp t θ) θ := by
  have h : HasDerivAt (fun x : ℝ => exp ((1 + t) * cos x))
      (exp ((1 + t) * cos θ) * ((1 + t) * (-sin θ))) θ :=
    ((Real.hasDerivAt_cos θ).const_mul (1 + t)).exp
  exact h

theorem exp_hasDerivAt2 (t θ : ℝ) : HasDerivAt (dExp t) (ddExp t θ) θ := by
  have h : HasDerivAt (fun y => fExp t y * ((1 + t) * (-sin y)))
      (fExp t θ * ((1 + t) * (-sin θ)) * ((1 + t) * (-sin θ))
        + fExp t θ * ((1 + t) * (-cos θ))) θ :=
    (exp_hasDerivAt t θ).mul ((Real.hasDerivAt_sin θ).neg.const_mul (1 + t))
  exact h

/-- `L f_t = f_t [(1+t)² sin²θ - (1+t) cos θ + 1]`. -/
theorem exp_L (t θ : ℝ) :
    ddExp t θ + fExp t θ = fExp t θ * ((1 + t) ^ 2 * sin θ ^ 2 - (1 + t) * cos θ + 1) := by
  unfold ddExp
  ring

/-- The same formula for `L = (·)'' + (·)` in terms of `deriv`. -/
theorem exp_Lop (t θ : ℝ) :
    Lop (fExp t) θ = fExp t θ * ((1 + t) ^ 2 * sin θ ^ 2 - (1 + t) * cos θ + 1) := by
  have h1 : deriv (fExp t) = dExp t := funext fun y => (exp_hasDerivAt t y).deriv
  rw [Lop, h1, (exp_hasDerivAt2 t θ).deriv, exp_L]

/-- At `t = 0` the bracket is `(1 - cos θ)(2 + cos θ)`. -/
theorem exp_L0 (θ : ℝ) : ddExp 0 θ + fExp 0 θ = fExp 0 θ * ((1 - cos θ) * (2 + cos θ)) := by
  rw [exp_L, Real.sin_sq]
  ring

theorem exp_hpos : ∀ t ∈ Ico (0 : ℝ) 1, ∀ θ, 0 < fExp t θ := fun _ _ _ => exp_pos _

theorem exp_hper : ∀ t ∈ Ico (0 : ℝ) 1, Function.Periodic (fExp t) (2 * π) := by
  intro t _ θ
  simp only [fExp, Real.cos_add_two_pi]

theorem exp_cont : ContinuousOn (Function.uncurry fExp) (Ico (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
  have h : Continuous fun p : ℝ × ℝ => fExp p.1 p.2 := by
    unfold fExp
    fun_prop
  exact h.continuousOn

theorem exp_cont' : ContinuousOn (Function.uncurry dExp) (Ico (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
  have h : Continuous fun p : ℝ × ℝ => dExp p.1 p.2 := by
    unfold dExp fExp
    fun_prop
  exact h.continuousOn

theorem exp_cont'' : ContinuousOn (Function.uncurry ddExp) (Ico (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
  have h : Continuous fun p : ℝ × ℝ => ddExp p.1 p.2 := by
    unfold ddExp fExp
    fun_prop
  exact h.continuousOn

theorem exp_hq00 : ddExp 0 0 + fExp 0 0 = 0 := by
  rw [exp_L0, Real.cos_zero]
  ring

/-- Positivity of `q_0` away from the contact. -/
theorem exp_hqpos : ∀ θ, cos θ ≠ 1 → 0 < ddExp 0 θ + fExp 0 θ := by
  intro θ hθ
  rw [exp_L0]
  have h1 : 0 < 1 - cos θ := sub_pos.2 (lt_of_le_of_ne (Real.cos_le_one θ) hθ)
  have h2 : 0 < 2 + cos θ := by linarith [Real.neg_one_le_cos θ]
  exact mul_pos (exp_pos _) (mul_pos h1 h2)

/-- `L f^exp_t(θ)` as a function of `(t, u)`, `u = 1 - cos θ`. -/
def expPsi (p : ℝ × ℝ) : ℝ :=
  exp ((1 + p.1) * (1 - p.2))
    * ((1 + p.1) ^ 2 * (1 - (1 - p.2) ^ 2) - (1 + p.1) * (1 - p.2) + 1)

theorem exp_L_eq_psi (t θ : ℝ) : ddExp t θ + fExp t θ = expPsi (t, 1 - cos θ) := by
  rw [exp_L, Real.sin_sq]
  simp only [expPsi, fExp, sub_sub_cancel]

theorem expPsi_partial_t : HasDerivAt (fun s : ℝ => expPsi (s, 0)) (-exp 1) 0 := by
  have e : (fun s : ℝ => expPsi (s, 0)) = fun s => -(s * exp (1 + s)) := by
    funext s
    simp only [expPsi]
    simp
    ring
  rw [e]
  have := ((hasDerivAt_id' (0 : ℝ)).mul ((hasDerivAt_id' (0 : ℝ)).const_add 1).exp).neg
  convert this using 1
  simp

theorem expPsi_partial_u : HasDerivAt (fun u : ℝ => expPsi (0, u)) (2 * (3 * exp 1 / 2)) 0 := by
  have e : (fun u : ℝ => expPsi (0, u)) = fun u => exp (1 - u) * (3 * u - u ^ 2) := by
    funext u
    simp only [expPsi]
    ring_nf
  rw [e]
  have hE : HasDerivAt (fun u : ℝ => exp (1 - u)) (exp (1 - 0) * -1) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).const_sub 1).exp
  have hP := ((hasDerivAt_id' (0 : ℝ)).const_mul 3).sub ((hasDerivAt_id' (0 : ℝ)).pow 2)
  have := hE.mul hP
  convert this using 1
  simp
  ring

/-- Contact data `(m, κ, λ) = (1, e, 3e/2)` of the exponential-cosine family. -/
theorem exp_hrem : ∀ η > 0, ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ t θ : ℝ, 0 ≤ t → t < δ → |θ| < δ →
    |ddExp t θ + fExp t θ - (-exp 1 * t + 3 * exp 1 / 2 * θ ^ (2 * 1))|
      ≤ η * (t + |θ| ^ (2 * 1)) := by
  have hd : DifferentiableAt ℝ expPsi ((0 : ℝ), (0 : ℝ)) := by
    unfold expPsi
    fun_prop
  have h0 : expPsi ((0 : ℝ), (0 : ℝ)) = 0 := by simp [expPsi]
  have hc := contact_of_psi (κ := exp 1) (lam := 3 * exp 1 / 2) (by positivity) hd h0
    expPsi_partial_t expPsi_partial_u
  intro η hη
  obtain ⟨δ, hδ, H⟩ := hc.to_hrem one_pos η hη
  refine ⟨δ, hδ, fun t θ ht htd hθ => ?_⟩
  rw [exp_L_eq_psi]
  exact H t θ ht htd hθ

/-- **Theorem 2 for the exponential-cosine family**, all `p > 1`. -/
theorem exp_law {p b : ℝ} (hp : 1 < p) (hb : b ∈ Ioo 1 (bMax 1)) (hbal : balance 1 p b = 0) :
    Tendsto
      (fun t => angLoss fExp p t
        / (alpha 1 (exp 1) (3 * exp 1 / 2) ^ p * sigma 1 (exp 1) (3 * exp 1 / 2)
          * modelLoss 1 p b * t ^ lawExponent 1 p))
      (𝓝[>] 0) (𝓝 1) :=
  (theorem2 one_pos exp_hpos exp_hper exp_cont exp_cont' exp_cont'' (fun t _ => exp_hasDerivAt t)
    (fun t _ => exp_hasDerivAt2 t) (exp_pos 1) (by positivity) le_rfl
    exp_hq00 exp_hqpos exp_hrem hp hb hbal).1

/-- The `p = 2` law of the exponential-cosine family:
`E_2(t) ~ (80√5/567) e^{9/2} / (3e/2)^{5/2} t^{9/2}`. -/
theorem exp_law_ninehalf :
    Tendsto
      (fun t => angLoss fExp 2 t
        / (80 * √5 / 567 * (exp 1 ^ (9 / 2 : ℝ) / (3 * exp 1 / 2) ^ (5 / 2 : ℝ))
          * t ^ (9 / 2 : ℝ)))
      (𝓝[>] 0) (𝓝 1) := by
  have h := exp_law (p := 2) (by norm_num) (b2_mem 1 le_rfl) (b2_balance 1 le_rfl)
  rw [Real.rpow_two, coeff_ninehalf _ _ (exp_pos 1) (by positivity), nest_exponent_p2] at h
  exact h

/-! ## Section 4.5, eq. (21): the fourfold family `f_t(θ) = 1 + (1/15 + t) cos 4θ` -/

/-- `f^four_t(θ) = 1 + (1/15 + t) cos 4θ`. -/
def fFour (t θ : ℝ) : ℝ := 1 + (1 / 15 + t) * cos (4 * θ)

/-- `∂_θ f^four_t`. -/
def dFour (t θ : ℝ) : ℝ := (1 / 15 + t) * (-(4 * sin (4 * θ)))

/-- `∂_θ² f^four_t`. -/
def ddFour (t θ : ℝ) : ℝ := (1 / 15 + t) * (-(4 * (4 * cos (4 * θ))))

/-- The four contacts `j π/2`, `j = 0, 1, 2, 3`. -/
def cFour (j : Fin 4) : ℝ := ((j : ℕ) : ℝ) * (π / 2)

theorem four_hderiv : ∀ t ∈ Ico (0 : ℝ) (1 / 2), ∀ θ, HasDerivAt (fFour t) (dFour t θ) θ :=
  fun t _ θ => ((hasDerivAt_cos_mul 4 θ).const_mul (1 / 15 + t)).const_add 1

theorem four_hderiv2 : ∀ t ∈ Ico (0 : ℝ) (1 / 2), ∀ θ, HasDerivAt (dFour t) (ddFour t θ) θ :=
  fun t _ θ => (((hasDerivAt_sin_mul 4 θ).const_mul 4).neg).const_mul (1 / 15 + t)

/-- `L f_t = 1 - cos 4θ - 15 t cos 4θ`. -/
theorem four_L (t θ : ℝ) :
    ddFour t θ + fFour t θ = 1 - cos (4 * θ) - 15 * t * cos (4 * θ) := by
  unfold ddFour fFour
  ring

theorem four_hpos : ∀ t ∈ Ico (0 : ℝ) (1 / 2), ∀ θ, 0 < fFour t θ := by
  intro t ht θ
  have h1 := Real.neg_one_le_cos (4 * θ)
  have h2 := Real.cos_le_one (4 * θ)
  have h3 : 0 < 1 / 15 + t := by linarith [ht.1]
  have h4 : 1 / 15 + t < 1 := by linarith [ht.2]
  unfold fFour
  nlinarith

theorem four_hper : ∀ t ∈ Ico (0 : ℝ) (1 / 2), Function.Periodic (fFour t) (2 * π) := by
  intro t _ θ
  have h := cos_nat_mul_periodic 4 θ
  simp only [Nat.cast_ofNat] at h
  simp only [fFour, h]

theorem four_cont :
    ContinuousOn (Function.uncurry fFour) (Ico (0 : ℝ) (1 / 2) ×ˢ (univ : Set ℝ)) := by
  have h : Continuous fun p : ℝ × ℝ => fFour p.1 p.2 := by
    unfold fFour
    fun_prop
  exact h.continuousOn

theorem four_cont' :
    ContinuousOn (Function.uncurry dFour) (Ico (0 : ℝ) (1 / 2) ×ˢ (univ : Set ℝ)) := by
  have h : Continuous fun p : ℝ × ℝ => dFour p.1 p.2 := by
    unfold dFour
    fun_prop
  exact h.continuousOn

theorem four_cont'' :
    ContinuousOn (Function.uncurry ddFour) (Ico (0 : ℝ) (1 / 2) ×ˢ (univ : Set ℝ)) := by
  have h : Continuous fun p : ℝ × ℝ => ddFour p.1 p.2 := by
    unfold ddFour
    fun_prop
  exact h.continuousOn

theorem four_hc : StrictMono cFour := contacts_strictMono (by positivity)

theorem four_hspan : ∀ i j, cFour j < cFour i + 2 * π :=
  contacts_span (K := 4) (by positivity) (by push_cast; ring)

/-- `cos(4 (c_j + x)) = cos 4x`. -/
theorem four_shift (j : Fin 4) (x : ℝ) : cos (4 * (cFour j + x)) = cos (4 * x) := by
  rw [show 4 * (cFour j + x) = 4 * x + ((j : ℕ) : ℝ) * (2 * π) by unfold cFour; ring]
  exact Real.cos_add_nat_mul_two_pi _ _

/-- Contact data `(m, κ, λ) = (1, 15, 8)` at each of the four contacts. -/
theorem four_hrem : ∀ j, ∀ η > 0, ∃ δ ∈ Ioo (0 : ℝ) (1 / 2), ∀ t x : ℝ, 0 ≤ t → t < δ →
    |x| < δ →
    |ddFour t (cFour j + x) + fFour t (cFour j + x) - (-15 * t + 8 * x ^ (2 * 1))|
      ≤ η * (t + |x| ^ (2 * 1)) := by
  intro j η hη
  have hpt : HasDerivAt (fun s : ℝ => (fun p : ℝ × ℝ => p.2 - 15 * p.1 * (1 - p.2)) (s, 0))
      (-15) 0 := by
    have h := (hasDerivAt_id' (0 : ℝ)).const_mul (-15 : ℝ)
    convert h using 1
    · funext s
      ring
    · ring
  have hpu : HasDerivAt (fun u : ℝ => (fun p : ℝ × ℝ => p.2 - 15 * p.1 * (1 - p.2)) (0, u))
      (2 * (1 / 2)) 0 := by
    have h := hasDerivAt_id' (0 : ℝ)
    convert h using 1
    · funext u
      ring
    · ring
  obtain ⟨δ, hδ, H⟩ := psi_hrem (ψ := fun p : ℝ × ℝ => p.2 - 15 * p.1 * (1 - p.2))
    (κ := 15) (μ := 1 / 2) (lam := 8) (k := 4) (t0 := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by fun_prop) (by norm_num) hpt hpu η hη
  refine ⟨δ, hδ, fun t x ht htd hx => ?_⟩
  have e : ddFour t (cFour j + x) + fFour t (cFour j + x)
      = (fun p : ℝ × ℝ => p.2 - 15 * p.1 * (1 - p.2)) (t, 1 - cos (4 * x)) := by
    rw [four_L, four_shift]
    ring
  rw [e]
  exact H t x ht htd hx

/-- Positivity of `q_0 = 1 - cos 4θ` away from the four contacts. -/
theorem four_hqpos : ∀ θ, (∀ j, cos (θ - cFour j) ≠ 1) → 0 < ddFour 0 θ + fFour 0 θ := by
  intro θ hθ
  rw [four_L]
  have hne : cos (4 * θ) ≠ 1 := by
    intro h
    obtain ⟨j, hj⟩ := exists_contact_of_cos_eq_one (K := 4) (s := π / 2) (θ := θ)
      (by push_cast; ring) (by simpa using h)
    exact hθ j hj
  have := lt_of_le_of_ne (Real.cos_le_one (4 * θ)) hne
  linarith

/-! ## Section 4.5, eq. (21): the two-harmonic family
`f_t(θ) = 1 + 0.01 cos 6θ + (1/220 + t) cos 12θ` -/

/-- `f^two_t(θ) = 1 + (1/100) cos 6θ + (1/220 + t) cos 12θ`. -/
def fTwo (t θ : ℝ) : ℝ := 1 + 1 / 100 * cos (6 * θ) + (1 / 220 + t) * cos (12 * θ)

/-- `∂_θ f^two_t`. -/
def dTwo (t θ : ℝ) : ℝ :=
  1 / 100 * (-(6 * sin (6 * θ))) + (1 / 220 + t) * (-(12 * sin (12 * θ)))

/-- `∂_θ² f^two_t`. -/
def ddTwo (t θ : ℝ) : ℝ :=
  1 / 100 * (-(6 * (6 * cos (6 * θ)))) + (1 / 220 + t) * (-(12 * (12 * cos (12 * θ))))

/-- The six contacts `j π/3`, `j = 0, …, 5`. -/
def cTwo (j : Fin 6) : ℝ := ((j : ℕ) : ℝ) * (π / 3)

theorem two_hderiv : ∀ t ∈ Ico (0 : ℝ) (1 / 2), ∀ θ, HasDerivAt (fTwo t) (dTwo t θ) θ :=
  fun t _ θ => (((hasDerivAt_cos_mul 6 θ).const_mul (1 / 100)).const_add 1).add
    ((hasDerivAt_cos_mul 12 θ).const_mul (1 / 220 + t))

theorem two_hderiv2 : ∀ t ∈ Ico (0 : ℝ) (1 / 2), ∀ θ, HasDerivAt (dTwo t) (ddTwo t θ) θ :=
  fun t _ θ => ((((hasDerivAt_sin_mul 6 θ).const_mul 6).neg).const_mul (1 / 100)).add
    ((((hasDerivAt_sin_mul 12 θ).const_mul 12).neg).const_mul (1 / 220 + t))

/-- `L f_t = (1 - cos 6θ)(33/20 + (13/10) cos 6θ) - 143 t cos 12θ`. -/
theorem two_L (t θ : ℝ) :
    ddTwo t θ + fTwo t θ
      = (1 - cos (6 * θ)) * (33 / 20 + 13 / 10 * cos (6 * θ)) - 143 * t * cos (12 * θ) := by
  have h : cos (12 * θ) = 2 * cos (6 * θ) ^ 2 - 1 := by
    rw [show 12 * θ = 2 * (6 * θ) by ring, Real.cos_two_mul]
  unfold ddTwo fTwo
  linear_combination (-143 / 220 : ℝ) * h

theorem two_hpos : ∀ t ∈ Ico (0 : ℝ) (1 / 2), ∀ θ, 0 < fTwo t θ := by
  intro t ht θ
  have h1 := Real.neg_one_le_cos (6 * θ)
  have h2 := Real.cos_le_one (6 * θ)
  have h3 := Real.neg_one_le_cos (12 * θ)
  have h4 := Real.cos_le_one (12 * θ)
  have h5 : 0 < 1 / 220 + t := by linarith [ht.1]
  have h6 : 1 / 220 + t < 101 / 200 := by linarith [ht.2]
  unfold fTwo
  nlinarith

theorem two_hper : ∀ t ∈ Ico (0 : ℝ) (1 / 2), Function.Periodic (fTwo t) (2 * π) := by
  intro t _ θ
  have h6 := cos_nat_mul_periodic 6 θ
  have h12 := cos_nat_mul_periodic 12 θ
  simp only [Nat.cast_ofNat] at h6 h12
  simp only [fTwo, h6, h12]

theorem two_cont :
    ContinuousOn (Function.uncurry fTwo) (Ico (0 : ℝ) (1 / 2) ×ˢ (univ : Set ℝ)) := by
  have h : Continuous fun p : ℝ × ℝ => fTwo p.1 p.2 := by
    unfold fTwo
    fun_prop
  exact h.continuousOn

theorem two_cont' :
    ContinuousOn (Function.uncurry dTwo) (Ico (0 : ℝ) (1 / 2) ×ˢ (univ : Set ℝ)) := by
  have h : Continuous fun p : ℝ × ℝ => dTwo p.1 p.2 := by
    unfold dTwo
    fun_prop
  exact h.continuousOn

theorem two_cont'' :
    ContinuousOn (Function.uncurry ddTwo) (Ico (0 : ℝ) (1 / 2) ×ˢ (univ : Set ℝ)) := by
  have h : Continuous fun p : ℝ × ℝ => ddTwo p.1 p.2 := by
    unfold ddTwo
    fun_prop
  exact h.continuousOn

theorem two_hc : StrictMono cTwo := contacts_strictMono (by positivity)

theorem two_hspan : ∀ i j, cTwo j < cTwo i + 2 * π :=
  contacts_span (K := 6) (by positivity) (by push_cast; ring)

/-- `cos(6 (c_j + x)) = cos 6x` and `cos(12 (c_j + x)) = cos 12x`. -/
theorem two_shift (j : Fin 6) (x : ℝ) :
    cos (6 * (cTwo j + x)) = cos (6 * x) ∧ cos (12 * (cTwo j + x)) = cos (12 * x) := by
  constructor
  · rw [show 6 * (cTwo j + x) = 6 * x + ((j : ℕ) : ℝ) * (2 * π) by unfold cTwo; ring]
    exact Real.cos_add_nat_mul_two_pi _ _
  · rw [show 12 * (cTwo j + x) = 12 * x + ((2 * (j : ℕ) : ℕ) : ℝ) * (2 * π) by
      unfold cTwo; push_cast; ring]
    exact Real.cos_add_nat_mul_two_pi _ _

/-- Contact data `(m, κ, λ) = (1, 143, 531/10)` at each of the six contacts. -/
theorem two_hrem : ∀ j, ∀ η > 0, ∃ δ ∈ Ioo (0 : ℝ) (1 / 2), ∀ t x : ℝ, 0 ≤ t → t < δ →
    |x| < δ →
    |ddTwo t (cTwo j + x) + fTwo t (cTwo j + x) - (-143 * t + 531 / 10 * x ^ (2 * 1))|
      ≤ η * (t + |x| ^ (2 * 1)) := by
  intro j η hη
  have hpt : HasDerivAt (fun s : ℝ => (fun p : ℝ × ℝ =>
      p.2 * (33 / 20 + 13 / 10 * (1 - p.2)) - 143 * p.1 * (2 * (1 - p.2) ^ 2 - 1)) (s, 0))
      (-143) 0 := by
    have h := (hasDerivAt_id' (0 : ℝ)).const_mul (-143 : ℝ)
    convert h using 1
    · funext s
      ring
    · ring
  have hpu : HasDerivAt (fun u : ℝ => (fun p : ℝ × ℝ =>
      p.2 * (33 / 20 + 13 / 10 * (1 - p.2)) - 143 * p.1 * (2 * (1 - p.2) ^ 2 - 1)) (0, u))
      (2 * (59 / 40)) 0 := by
    have h := (hasDerivAt_id' (0 : ℝ)).mul
      ((((hasDerivAt_id' (0 : ℝ)).const_sub 1).const_mul (13 / 10 : ℝ)).const_add (33 / 20))
    convert h using 1
    · funext u
      simp only [Pi.mul_apply]
      ring
    · ring
  obtain ⟨δ, hδ, H⟩ := psi_hrem (ψ := fun p : ℝ × ℝ =>
      p.2 * (33 / 20 + 13 / 10 * (1 - p.2)) - 143 * p.1 * (2 * (1 - p.2) ^ 2 - 1))
    (κ := 143) (μ := 59 / 40) (lam := 531 / 10) (k := 6) (t0 := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by fun_prop) (by norm_num) hpt hpu η hη
  refine ⟨δ, hδ, fun t x ht htd hx => ?_⟩
  have e : ddTwo t (cTwo j + x) + fTwo t (cTwo j + x)
      = (fun p : ℝ × ℝ =>
          p.2 * (33 / 20 + 13 / 10 * (1 - p.2)) - 143 * p.1 * (2 * (1 - p.2) ^ 2 - 1))
        (t, 1 - cos (6 * x)) := by
    have h : cos (12 * x) = 2 * cos (6 * x) ^ 2 - 1 := by
      rw [show 12 * x = 2 * (6 * x) by ring, Real.cos_two_mul]
    rw [two_L, (two_shift j x).1, (two_shift j x).2, h]
    ring
  rw [e]
  exact H t x ht htd hx

/-- Positivity of `q_0 = (1 - cos 6θ)(33/20 + (13/10) cos 6θ)` away from the six contacts. -/
theorem two_hqpos : ∀ θ, (∀ j, cos (θ - cTwo j) ≠ 1) → 0 < ddTwo 0 θ + fTwo 0 θ := by
  intro θ hθ
  rw [two_L]
  have hne : cos (6 * θ) ≠ 1 := by
    intro h
    obtain ⟨j, hj⟩ := exists_contact_of_cos_eq_one (K := 6) (s := π / 3) (θ := θ)
      (by push_cast; ring) (by simpa using h)
    exact hθ j hj
  have h1 : 0 < 1 - cos (6 * θ) := sub_pos.2 (lt_of_le_of_ne (Real.cos_le_one (6 * θ)) hne)
  have h2 : 0 < 33 / 20 + 13 / 10 * cos (6 * θ) := by linarith [Real.neg_one_le_cos (6 * θ)]
  have := mul_pos h1 h2
  linarith

/-- `q_0` of the two-harmonic family vanishes exactly at the contacts (mod `2π`). -/
theorem two_q0_zero (j : Fin 6) : ddTwo 0 (cTwo j) + fTwo 0 (cTwo j) = 0 := by
  have h := (two_shift j 0).1
  rw [add_zero, mul_zero, Real.cos_zero] at h
  rw [two_L, h]
  ring

/-- `q_0` of the fourfold family vanishes at the contacts. -/
theorem four_q0_zero (j : Fin 4) : ddFour 0 (cFour j) + fFour 0 (cFour j) = 0 := by
  have h := four_shift j 0
  rw [add_zero, mul_zero, Real.cos_zero] at h
  rw [four_L, h]
  ring

/-! ## Section 4.5: the two-contact target `f_t(θ) = 1 + (1+t) cos(2θ)/3` -/

/-- `∂_θ f_t` for `f_t(θ) = 1 + (1+t) cos(2θ)/3`. -/
def dCex (t θ : ℝ) : ℝ := (1 + t) * (-(2 * sin (2 * θ))) / 3

/-- `∂_θ² f_t` for `f_t(θ) = 1 + (1+t) cos(2θ)/3`. -/
def ddCex (t θ : ℝ) : ℝ := (1 + t) * (-(2 * (2 * cos (2 * θ)))) / 3

/-- The two contacts `0` and `π`. -/
def cCex (j : Fin 2) : ℝ := ((j : ℕ) : ℝ) * π

theorem cCex_zero : cCex 0 = 0 := by simp [cCex]

theorem cCex_one : cCex 1 = π := by simp [cCex]

theorem cex2_hderiv : ∀ t ∈ Ico (0 : ℝ) 1, ∀ θ, HasDerivAt (fCex t) (dCex t θ) θ :=
  fun t _ θ => (((hasDerivAt_cos_mul 2 θ).const_mul (1 + t)).div_const 3).const_add 1

theorem cex2_hderiv2 : ∀ t ∈ Ico (0 : ℝ) 1, ∀ θ, HasDerivAt (dCex t) (ddCex t θ) θ :=
  fun t _ θ => ((((hasDerivAt_sin_mul 2 θ).const_mul 2).neg).const_mul (1 + t)).div_const 3

/-- `L f_t = 1 - (1+t) cos 2θ`. -/
theorem cex2_L (t θ : ℝ) : ddCex t θ + fCex t θ = 1 - (1 + t) * cos (2 * θ) := by
  unfold ddCex fCex
  ring

theorem cex2_hpos : ∀ t ∈ Ico (0 : ℝ) 1, ∀ θ, 0 < fCex t θ := by
  intro t ht θ
  have h1 := Real.neg_one_le_cos (2 * θ)
  have h2 := Real.cos_le_one (2 * θ)
  have h3 : 0 < 1 + t := by linarith [ht.1]
  have h4 : 1 + t < 2 := by linarith [ht.2]
  unfold fCex
  nlinarith

theorem cex2_hper : ∀ t ∈ Ico (0 : ℝ) 1, Function.Periodic (fCex t) (2 * π) := by
  intro t _ θ
  have h := cos_nat_mul_periodic 2 θ
  simp only [Nat.cast_ofNat] at h
  simp only [fCex, h]

theorem cex2_cont : ContinuousOn (Function.uncurry fCex) (Ico (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
  have h : Continuous fun p : ℝ × ℝ => fCex p.1 p.2 := by
    unfold fCex
    fun_prop
  exact h.continuousOn

theorem cex2_cont' : ContinuousOn (Function.uncurry dCex) (Ico (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
  have h : Continuous fun p : ℝ × ℝ => dCex p.1 p.2 := by
    unfold dCex
    fun_prop
  exact h.continuousOn

theorem cex2_cont'' :
    ContinuousOn (Function.uncurry ddCex) (Ico (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
  have h : Continuous fun p : ℝ × ℝ => ddCex p.1 p.2 := by
    unfold ddCex
    fun_prop
  exact h.continuousOn

theorem cex2_hc : StrictMono cCex := contacts_strictMono Real.pi_pos

theorem cex2_hspan : ∀ i j, cCex j < cCex i + 2 * π :=
  contacts_span (K := 2) Real.pi_pos (by push_cast; ring)

/-- `cos(2 (c_j + x)) = cos 2x`. -/
theorem cex2_shift (j : Fin 2) (x : ℝ) : cos (2 * (cCex j + x)) = cos (2 * x) := by
  rw [show 2 * (cCex j + x) = 2 * x + ((j : ℕ) : ℝ) * (2 * π) by unfold cCex; ring]
  exact Real.cos_add_nat_mul_two_pi _ _

/-- Contact data `(m, κ, λ) = (1, 1, 2)` at both contacts. -/
theorem cex2_hrem : ∀ j, ∀ η > 0, ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ t x : ℝ, 0 ≤ t → t < δ →
    |x| < δ →
    |ddCex t (cCex j + x) + fCex t (cCex j + x) - (-1 * t + 2 * x ^ (2 * 1))|
      ≤ η * (t + |x| ^ (2 * 1)) := by
  intro j η hη
  have hpt : HasDerivAt (fun s : ℝ => (fun p : ℝ × ℝ => p.2 - p.1 * (1 - p.2)) (s, 0))
      (-1) 0 := by
    have h := (hasDerivAt_id' (0 : ℝ)).const_mul (-1 : ℝ)
    convert h using 1
    · funext s
      ring
    · ring
  have hpu : HasDerivAt (fun u : ℝ => (fun p : ℝ × ℝ => p.2 - p.1 * (1 - p.2)) (0, u))
      (2 * (1 / 2)) 0 := by
    have h := hasDerivAt_id' (0 : ℝ)
    convert h using 1
    · funext u
      ring
    · ring
  obtain ⟨δ, hδ, H⟩ := psi_hrem (ψ := fun p : ℝ × ℝ => p.2 - p.1 * (1 - p.2))
    (κ := 1) (μ := 1 / 2) (lam := 2) (k := 2) (t0 := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by fun_prop) (by norm_num) hpt hpu η hη
  refine ⟨δ, hδ, fun t x ht htd hx => ?_⟩
  have e : ddCex t (cCex j + x) + fCex t (cCex j + x)
      = (fun p : ℝ × ℝ => p.2 - p.1 * (1 - p.2)) (t, 1 - cos (2 * x)) := by
    rw [cex2_L, cex2_shift]
    ring
  rw [e]
  exact H t x ht htd hx

/-- Positivity of `q_0 = 1 - cos 2θ` away from the two contacts. -/
theorem cex2_hqpos : ∀ θ, (∀ j, cos (θ - cCex j) ≠ 1) → 0 < ddCex 0 θ + fCex 0 θ := by
  intro θ hθ
  rw [cex2_L]
  have hne : cos (2 * θ) ≠ 1 := by
    intro h
    obtain ⟨j, hj⟩ := exists_contact_of_cos_eq_one (K := 2) (s := π) (θ := θ)
      (by push_cast; ring) (by simpa using h)
    exact hθ j hj
  have := lt_of_le_of_ne (Real.cos_le_one (2 * θ)) hne
  linarith

/-- `q_0` vanishes at both contacts. -/
theorem cex2_q0_zero (j : Fin 2) : ddCex 0 (cCex j) + fCex 0 (cCex j) = 0 := by
  have h := cex2_shift j 0
  rw [add_zero, mul_zero, Real.cos_zero] at h
  rw [cex2_L, h]
  ring

/-- The explicit second derivative agrees with `deriv (deriv ·)`. -/
theorem cex2_Lop (t θ : ℝ) :
    ddCex t θ + fCex t θ = deriv (deriv (fCex t)) θ + fCex t θ := by
  rw [cex2_L, cex_Lf]

end

/-! ## Axiom audit -/

#print axioms contact_of_psi
#print axioms nest_law
#print axioms nest_law_p2
#print axioms nest_law_p3
#print axioms nest_law_p32
#print axioms nest_laws
#print axioms nest_law_ninehalf
#print axioms exp_L
#print axioms exp_hrem
#print axioms exp_hqpos
#print axioms exp_law
#print axioms exp_law_ninehalf
#print axioms four_L
#print axioms four_hderiv
#print axioms four_hderiv2
#print axioms four_hpos
#print axioms four_hper
#print axioms four_cont
#print axioms four_cont'
#print axioms four_cont''
#print axioms four_hc
#print axioms four_hspan
#print axioms four_hrem
#print axioms four_hqpos
#print axioms two_L
#print axioms two_hderiv
#print axioms two_hderiv2
#print axioms two_hpos
#print axioms two_hper
#print axioms two_cont
#print axioms two_cont'
#print axioms two_cont''
#print axioms two_hc
#print axioms two_hspan
#print axioms two_hrem
#print axioms two_hqpos
#print axioms cex2_hderiv
#print axioms cex2_hderiv2
#print axioms cex2_hpos
#print axioms cex2_hper
#print axioms cex2_cont
#print axioms cex2_cont'
#print axioms cex2_cont''
#print axioms cex2_hc
#print axioms cex2_hspan
#print axioms cex2_hrem
#print axioms cex2_hqpos

end PredictConvexFitLoss
