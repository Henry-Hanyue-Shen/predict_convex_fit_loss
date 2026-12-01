/-
Section 3.2: basis change, span monotonicity, and the fixed-input coefficient form (cone form
of convexity; piecewise-linear convexity = nondecreasing consecutive slopes).
-/
import Mathlib

open MeasureTheory Set

namespace PredictConvexFitLoss

noncomputable section

/-! ## (a) Basis-change invariance -/

/-- Basis change: with `φ~ = T φ` and `c = Tᵀ c~`, the represented value is the same:
`φ~ᵀ c~ = φᵀ c`. (No invertibility needed for this identity.) -/
theorem basis_change {N : ℕ} (T : Matrix (Fin N) (Fin N) ℝ) (φ ct : Fin N → ℝ) :
    dotProduct (T.mulVec φ) ct = dotProduct φ (T.transpose.mulVec ct) := by
  rw [Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]

/-- The set of functions representable in the basis `φ`: `{x ↦ φ(x)ᵀ c}`. -/
def representable {X : Type*} {N : ℕ} (φ : X → Fin N → ℝ) : Set (X → ℝ) :=
  {h | ∃ c : Fin N → ℝ, h = fun x => dotProduct (φ x) c}

/-- For invertible `T`, the bases `φ` and `T φ` represent exactly the same functions. -/
theorem representable_basis_change {X : Type*} {N : ℕ} (φ : X → Fin N → ℝ)
    (T : Matrix (Fin N) (Fin N) ℝ) (hT : IsUnit T.det) :
    representable (fun x => T.mulVec (φ x)) = representable φ := by
  ext h
  constructor
  · rintro ⟨ct, rfl⟩
    exact ⟨T.transpose.mulVec ct, funext fun x => basis_change T (φ x) ct⟩
  · rintro ⟨c, rfl⟩
    refine ⟨(T⁻¹).transpose.mulVec c, funext fun x => ?_⟩
    rw [basis_change, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul T hT,
      Matrix.transpose_one, Matrix.one_mulVec]

/-- Consequence: for invertible `T` the restricted loss infimum (any loss functional `L`, any
feasible class `A`) is the same for the bases `φ` and `T φ`. -/
theorem restricted_loss_basis_change {X : Type*} {N : ℕ} (φ : X → Fin N → ℝ)
    (T : Matrix (Fin N) (Fin N) ℝ) (hT : IsUnit T.det) (L : (X → ℝ) → ℝ) (A : Set (X → ℝ)) :
    sInf (L '' (representable (fun x => T.mulVec (φ x)) ∩ A))
      = sInf (L '' (representable φ ∩ A)) := by
  rw [representable_basis_change φ T hT]

/-! ## (b) Span monotonicity -/

/-- Span monotonicity for a nonnegative real loss functional. The nonemptiness hypothesis `hne`
is needed because `sInf ∅ = 0` in `ℝ`, whereas the paper's infimum over an empty class is `+∞`. -/
theorem span_mono {X : Type*} (L : (X → ℝ) → ℝ) (hL : ∀ h, 0 ≤ L h) (A W₁ W₂ : Set (X → ℝ))
    (hW : W₁ ⊆ W₂) (hne : (W₁ ∩ A).Nonempty) :
    sInf (L '' (W₂ ∩ A)) ≤ sInf (L '' (W₁ ∩ A)) :=
  csInf_le_csInf ⟨0, by rintro _ ⟨h, -, rfl⟩; exact hL h⟩ (hne.image L)
    (image_mono (inter_subset_inter_left A hW))

/-- Span monotonicity for the integrated squared error `E_{W,2}` of the paper
(`W₁ ⊆ W₂ ⟹ E_{W₂,2} ≤ E_{W₁,2}`), real-valued; `hne` as in `span_mono`. -/
theorem span_mono_sq {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ)
    (A W₁ W₂ : Set (X → ℝ)) (hW : W₁ ⊆ W₂) (hne : (W₁ ∩ A).Nonempty) :
    sInf ((fun h : X → ℝ => ∫ x, (h x - f x) ^ 2 ∂μ) '' (W₂ ∩ A))
      ≤ sInf ((fun h : X → ℝ => ∫ x, (h x - f x) ^ 2 ∂μ) '' (W₁ ∩ A)) :=
  span_mono _ (fun _ => integral_nonneg fun _ => sq_nonneg _) A W₁ W₂ hW hne

/-- Span monotonicity for an extended-valued loss (`ℝ≥0∞`): no extra hypothesis, the infimum over
an empty class being `⊤`. -/
theorem span_mono_ennreal {X : Type*} (L : (X → ℝ) → ENNReal) (A W₁ W₂ : Set (X → ℝ))
    (hW : W₁ ⊆ W₂) :
    ⨅ h ∈ W₂ ∩ A, L h ≤ ⨅ h ∈ W₁ ∩ A, L h :=
  biInf_mono (inter_subset_inter_left A hW)

/-- Span monotonicity for the `p`-th power loss as a lower Lebesgue integral in `ℝ≥0∞`,
with no extra hypothesis. -/
theorem span_mono_lintegral {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : ℝ) (f : X → ℝ)
    (A W₁ W₂ : Set (X → ℝ)) (hW : W₁ ⊆ W₂) :
    ⨅ h ∈ W₂ ∩ A, ∫⁻ x, ENNReal.ofReal (|h x - f x| ^ p) ∂μ
      ≤ ⨅ h ∈ W₁ ∩ A, ∫⁻ x, ENNReal.ofReal (|h x - f x| ^ p) ∂μ :=
  biInf_mono (inter_subset_inter_left A hW)

/-! ## (c) Fixed-input coefficient form: cone form of the convexity inequality -/

/-- Fixed-input coefficient form (Section 3.2): with `a = (1-s) φ(x0) + s φ(x1) - φ(x_s)`, `x_s = (1-s) x0 + s x1`,
`aᵀ c ≥ 0` is exactly the convexity inequality `h_c(x_s) ≤ (1-s) h_c(x0) + s h_c(x1)`
for `h_c = φᵀ c`. -/
theorem cone_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ} (φ : E → Fin N → ℝ)
    (c : Fin N → ℝ) (x0 x1 : E) (s : ℝ) :
    0 ≤ dotProduct ((1 - s) • φ x0 + s • φ x1 - φ ((1 - s) • x0 + s • x1)) c ↔
      dotProduct (φ ((1 - s) • x0 + s • x1)) c
        ≤ (1 - s) * dotProduct (φ x0) c + s * dotProduct (φ x1) c := by
  rw [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, sub_nonneg]
  simp only [smul_eq_mul]

/-- Fixed-input coefficient form, all pairs and fractions: on a convex set `D`, requiring `aᵀ c ≥ 0` for every pair
`x0, x1 ∈ D` and every fraction `s ∈ [0,1]` is exactly convexity of `h_c = φᵀ c` on `D`. -/
theorem cone_forall_iff_convexOn {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    (φ : E → Fin N → ℝ) (c : Fin N → ℝ) (D : Set E) (hD : Convex ℝ D) :
    (∀ x0 ∈ D, ∀ x1 ∈ D, ∀ s ∈ Icc (0 : ℝ) 1,
        0 ≤ dotProduct ((1 - s) • φ x0 + s • φ x1 - φ ((1 - s) • x0 + s • x1)) c) ↔
      ConvexOn ℝ D (fun x => dotProduct (φ x) c) := by
  constructor
  · intro H
    refine ⟨hD, fun x hx y hy a b ha hb hab => ?_⟩
    have hs : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
    have ha' : a = 1 - b := by linarith
    have := (cone_iff φ c x y b).1 (H x hx y hy b hs)
    simpa [ha', smul_eq_mul] using this
  · intro H x0 h0 x1 h1 s hs
    rw [cone_iff]
    have := H.2 h0 h1 (sub_nonneg.2 hs.2) hs.1 (by ring)
    simpa [smul_eq_mul] using this

/-! ## (d) Piecewise-linear functions: convexity = nondecreasing consecutive slopes -/

/-- A real function with a subgradient at every point of a convex set is convex there. -/
theorem convexOn_of_subgradient {S : Set ℝ} (hS : Convex ℝ S) {h : ℝ → ℝ}
    (hsub : ∀ z ∈ S, ∃ d : ℝ, ∀ u ∈ S, h z + d * (u - z) ≤ h u) : ConvexOn ℝ S h := by
  refine ⟨hS, fun x hx y hy a b ha hb hab => ?_⟩
  obtain ⟨d, hd⟩ := hsub _ (hS hx hy ha hb hab)
  have h1 := mul_le_mul_of_nonneg_left (hd x hx) ha
  have h2 := mul_le_mul_of_nonneg_left (hd y hy) hb
  simp only [smul_eq_mul] at *
  have key : a * (h (a * x + b * y) + d * (x - (a * x + b * y)))
      + b * (h (a * x + b * y) + d * (y - (a * x + b * y))) = h (a * x + b * y) := by
    obtain rfl : b = 1 - a := by linarith
    ring
  linarith

/-- Slope of `h` on the cell `[x i, x (i+1)]` of the grid `x`:
`d_i = (h(x_{i+1}) - h(x_i)) / (x_{i+1} - x_i)`. -/
def plSlope (x : ℕ → ℝ) (h : ℝ → ℝ) (i : ℕ) : ℝ := (h (x (i + 1)) - h (x i)) / (x (i + 1) - x i)

/-- Continuous piecewise-linear functions: on a strictly increasing grid `x 0 < x 1 < ... < x n`,
let `h` be given on each cell `[x i, x (i+1)]`, `i < n`, by affine interpolation of its nodal
values (this encodes continuity). Then `h` is convex on `[x 0, x n]` iff the consecutive slopes
are nondecreasing: `d_i ≤ d_{i+1}` whenever `i + 1 < n`. -/
theorem pl_convex_iff (n : ℕ) (x : ℕ → ℝ) (hx : ∀ i < n, x i < x (i + 1)) (h : ℝ → ℝ)
    (haff : ∀ i < n, ∀ u ∈ Icc (x i) (x (i + 1)), h u = h (x i) + plSlope x h i * (u - x i)) :
    ConvexOn ℝ (Icc (x 0) (x n)) h ↔ ∀ i, i + 1 < n → plSlope x h i ≤ plSlope x h (i + 1) := by
  have hmono : ∀ j, j ≤ n → ∀ i, i ≤ j → x i ≤ x j := by
    intro j
    induction j with
    | zero =>
      intro _ i hi
      obtain rfl : i = 0 := by omega
      exact le_rfl
    | succ j ih =>
      intro hj i hi
      rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · exact le_rfl
      · exact (ih (by omega) i (by omega)).trans (hx j (by omega)).le
  constructor
  · intro hc i hi
    have h0 : x i ∈ Icc (x 0) (x n) :=
      ⟨hmono i (by omega) 0 (by omega), hmono n le_rfl i (by omega)⟩
    have h2 : x (i + 1 + 1) ∈ Icc (x 0) (x n) :=
      ⟨hmono (i + 1 + 1) (by omega) 0 (by omega), hmono n le_rfl (i + 1 + 1) (by omega)⟩
    exact hc.slope_mono_adjacent h0 h2 (hx i (by omega)) (hx (i + 1) (by omega))
  · intro hs
    set ℓ : ℕ → ℝ → ℝ := fun i u => h (x i) + plSlope x h i * (u - x i) with hℓ
    have hstep : ∀ i, i + 1 < n → ∀ u,
        ℓ (i + 1) u - ℓ i u = (plSlope x h (i + 1) - plSlope x h i) * (u - x (i + 1)) := by
      intro i hi u
      have hne : x (i + 1) - x i ≠ 0 := sub_ne_zero.2 (hx i (by omega)).ne'
      have e : h (x (i + 1)) = h (x i) + plSlope x h i * (x (i + 1) - x i) := by
        rw [plSlope, div_mul_cancel₀ _ hne]; ring
      simp only [hℓ]
      rw [e]
      ring
    have hA : ∀ i j, i ≤ j → j < n → ∀ u, x j ≤ u → ℓ i u ≤ ℓ j u := by
      intro i j hij
      induction j, hij using Nat.le_induction with
      | base => intros; exact le_rfl
      | succ j hij ih =>
        intro hj u hu
        have h1 := ih (by omega) u ((hx j (by omega)).le.trans hu)
        have h2 := hstep j hj u
        have h3 : 0 ≤ (plSlope x h (j + 1) - plSlope x h j) * (u - x (j + 1)) :=
          mul_nonneg (sub_nonneg.2 (hs j hj)) (sub_nonneg.2 hu)
        linarith
    have hB : ∀ i j, i ≤ j → j < n → ∀ u, u ≤ x (i + 1) → ℓ j u ≤ ℓ i u := by
      intro i j hij
      induction j, hij using Nat.le_induction with
      | base => intros; exact le_rfl
      | succ j hij ih =>
        intro hj u hu
        have h1 := ih (by omega) u hu
        have h2 := hstep j hj u
        have hu' : u ≤ x (j + 1) := hu.trans (hmono (j + 1) (by omega) (i + 1) (by omega))
        have h3 : (plSlope x h (j + 1) - plSlope x h j) * (u - x (j + 1)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hs j hj)) (sub_nonpos.2 hu')
        linarith
    have hcell : ∀ m, m ≤ n → ∀ u ∈ Icc (x 0) (x m), 0 < m →
        ∃ j, j < m ∧ u ∈ Icc (x j) (x (j + 1)) := by
      intro m
      induction m with
      | zero => intro _ _ _ h0; omega
      | succ m ih =>
        intro hm u hu _
        by_cases hle : x m ≤ u
        · exact ⟨m, by omega, hle, hu.2⟩
        · have hm0 : 0 < m := by
            rcases Nat.eq_zero_or_pos m with rfl | hpos
            · exact absurd hu.1 hle
            · exact hpos
          obtain ⟨j, hj, hju⟩ := ih (by omega) u ⟨hu.1, (not_le.1 hle).le⟩ hm0
          exact ⟨j, by omega, hju⟩
    apply convexOn_of_subgradient (convex_Icc _ _)
    intro z hz
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨0, fun u hu => ?_⟩
      have : u = z := le_antisymm (hu.2.trans hz.1) (hz.2.trans hu.1)
      simp [this]
    · obtain ⟨i, hi, hzi⟩ := hcell n le_rfl z hz hn
      refine ⟨plSlope x h i, fun u hu => ?_⟩
      obtain ⟨j, hj, huj⟩ := hcell n le_rfl u hu hn
      have e1 : h z + plSlope x h i * (u - z) = ℓ i u := by
        rw [haff i hi z hzi]
        simp only [hℓ]
        ring
      have e2 : h u = ℓ j u := haff j hj u huj
      rw [e1, e2]
      rcases le_total i j with hij | hji
      · exact hA i j hij hj u huj.1
      · exact hB j i hji hi u huj.2

end

end PredictConvexFitLoss

#print axioms PredictConvexFitLoss.basis_change
#print axioms PredictConvexFitLoss.representable_basis_change
#print axioms PredictConvexFitLoss.restricted_loss_basis_change
#print axioms PredictConvexFitLoss.span_mono
#print axioms PredictConvexFitLoss.span_mono_sq
#print axioms PredictConvexFitLoss.span_mono_ennreal
#print axioms PredictConvexFitLoss.span_mono_lintegral
#print axioms PredictConvexFitLoss.cone_iff
#print axioms PredictConvexFitLoss.cone_forall_iff_convexOn
#print axioms PredictConvexFitLoss.convexOn_of_subgradient
#print axioms PredictConvexFitLoss.pl_convex_iff
