/-
Section 3.2 (after Proposition 1): the refinement schedule `Δ = o(t^{9/8})` for uniform
piecewise-linear grids, quadratic contact (Theorem 1 with `m = 1`, eq. (10)).

Setting: `I = [ℓ, rI]`, uniform grid with `N ≥ 1` cells, spacing `Δ = (rI - ℓ)/N`, nodes
`x_i = ℓ + i Δ`; `plInterp` is nodal piecewise-linear interpolation, `plClass` the functions
affine on each cell (the representation `W`).

Main results:
* `schedule_arith`      : `Δ = o(t^{9/8})` implies `C₁ Δ² + C₂ t^{3/2} Δ^{3/2} = o(t^{9/4})`.
* `plInterp_convex`     : nodal interpolation of a convex function is convex, continuous and
  piecewise linear on the grid.
* `chord_jump_bound`    : the two slope jumps of the convex chord construction are `O(t^{3/2})`.
* `interp_error_bound`  : the interpolation error of the chord construction is at most
  `C₁ Δ² + C₂ t^{3/2} Δ^{3/2}` in the square-integral norm.
* `grid_transfer`       : if `Δ(t) = o(t^{9/8})`, the loss restricted to convex piecewise-linear
  functions on the grid obeys eq. (10) (Proposition 1 with condition (13), `p = 2`, `ν = 9/2`).
-/
import PredictConvexFitLoss.Theorem1
import PredictConvexFitLoss.Proposition1
import PredictConvexFitLoss.Representations

open MeasureTheory Set Filter Topology

namespace PredictConvexFitLoss

noncomputable section

/-! ## The refinement schedule -/

/-- `ν / p = 9/4` for `ν = 9/2`, `p = 2`. -/
lemma schedule_exponent : (9 / 2 : ℝ) / 2 = 9 / 4 := by norm_num

/-- If `Δ = o(t^{9/8})` then `C₁ Δ² + C₂ t^{3/2} Δ^{3/2} = o(t^{9/4})`. -/
theorem schedule_arith {Δ : ℝ → ℝ} (hΔ : ∀ t, 0 < t → 0 < Δ t)
    (hsched : Tendsto (fun t => Δ t / t ^ (9 / 8 : ℝ)) (𝓝[>] 0) (𝓝 0)) (C₁ C₂ : ℝ) :
    Tendsto (fun t => (C₁ * Δ t ^ 2 + C₂ * t ^ (3 / 2 : ℝ) * Δ t ^ (3 / 2 : ℝ)) / t ^ (9 / 4 : ℝ))
      (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun t => (Δ t / t ^ (9 / 8 : ℝ)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using hsched.pow 2
  have h2 : Tendsto (fun t => (Δ t / t ^ (9 / 8 : ℝ)) ^ (3 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hsched.rpow_const (p := (3 / 2 : ℝ)) (Or.inr (by norm_num))
  have h3 : Tendsto (fun t : ℝ => t ^ (15 / 16 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.rpow_const (p := (15 / 16 : ℝ)) (Or.inr (by norm_num))
  have h4 : Tendsto (fun t => C₁ * (Δ t / t ^ (9 / 8 : ℝ)) ^ 2
      + C₂ * ((Δ t / t ^ (9 / 8 : ℝ)) ^ (3 / 2 : ℝ) * t ^ (15 / 16 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (h1.const_mul C₁).add ((h2.mul h3).const_mul C₂)
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  have hρ : 0 ≤ Δ t / t ^ (9 / 8 : ℝ) := by
    have := hΔ t ht
    positivity
  have hτ : 0 < t ^ (9 / 8 : ℝ) := Real.rpow_pos_of_pos ht _
  have hD : Δ t = Δ t / t ^ (9 / 8 : ℝ) * t ^ (9 / 8 : ℝ) := by field_simp
  have e1 : (t ^ (9 / 8 : ℝ)) ^ 2 = t ^ (9 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
  have e2 : (t ^ (9 / 8 : ℝ)) ^ (3 / 2 : ℝ) = t ^ (27 / 16 : ℝ) := by
    rw [← Real.rpow_mul ht.le]; norm_num
  have e3 : t ^ (3 / 2 : ℝ) * t ^ (27 / 16 : ℝ) = t ^ (15 / 16 : ℝ) * t ^ (9 / 4 : ℝ) := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]; norm_num
  have hpos : 0 < t ^ (9 / 4 : ℝ) := Real.rpow_pos_of_pos ht _
  set ρ := Δ t / t ^ (9 / 8 : ℝ) with hρdef
  rw [hD, mul_pow, Real.mul_rpow hρ hτ.le, e1, e2, eq_div_iff hpos.ne']
  calc (C₁ * ρ ^ 2 + C₂ * (ρ ^ (3 / 2 : ℝ) * t ^ (15 / 16 : ℝ))) * t ^ (9 / 4 : ℝ)
      = C₁ * (ρ ^ 2 * t ^ (9 / 4 : ℝ))
        + C₂ * (ρ ^ (3 / 2 : ℝ) * (t ^ (15 / 16 : ℝ) * t ^ (9 / 4 : ℝ))) := by ring
    _ = _ := by rw [← e3]; ring

/-! ## Uniform grids and nodal interpolation -/

/-- Node `x_i = ℓ + i Δ` of the uniform grid with `N` cells on `[ℓ, rI]`, `Δ = (rI - ℓ)/N`. -/
def gridNode (ℓ rI : ℝ) (N i : ℕ) : ℝ := ℓ + i * ((rI - ℓ) / N)

/-- Index of the grid cell containing `x` (the last cell for `x = rI`). -/
def cellIdx (ℓ rI : ℝ) (N : ℕ) (x : ℝ) : ℕ := min (N - 1) ⌊(x - ℓ) / ((rI - ℓ) / N)⌋₊

/-- Nodal piecewise-linear interpolant of `h` on the uniform grid with `N` cells on `[ℓ, rI]`. -/
def plInterp (ℓ rI : ℝ) (N : ℕ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  h (gridNode ℓ rI N (cellIdx ℓ rI N x))
    + (h (gridNode ℓ rI N (cellIdx ℓ rI N x + 1)) - h (gridNode ℓ rI N (cellIdx ℓ rI N x)))
      / ((rI - ℓ) / N) * (x - gridNode ℓ rI N (cellIdx ℓ rI N x))

/-- The representation `W`: functions that are affine on each cell `[x_i, x_{i+1}]` of the uniform
grid with `N` cells on `[ℓ, rI]`. -/
def plClass (ℓ rI : ℝ) (N : ℕ) : Set (ℝ → ℝ) :=
  {h | ∀ i < N, ∃ a b : ℝ,
    ∀ x ∈ Icc (gridNode ℓ rI N i) (gridNode ℓ rI N (i + 1)), h x = a + b * x}

section Grid

variable {ℓ rI : ℝ} {N : ℕ}

lemma spacing_pos (hL : ℓ < rI) (hN : 1 ≤ N) : 0 < (rI - ℓ) / N := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  have := sub_pos.mpr hL
  positivity

lemma gridNode_zero : gridNode ℓ rI N 0 = ℓ := by simp [gridNode]

lemma gridNode_last (hN : 1 ≤ N) : gridNode ℓ rI N N = rI := by
  have : (N : ℝ) ≠ 0 := by positivity
  unfold gridNode; field_simp; ring

lemma gridNode_succ (i : ℕ) : gridNode ℓ rI N (i + 1) = gridNode ℓ rI N i + (rI - ℓ) / N := by
  unfold gridNode; push_cast; ring

lemma gridNode_lt (hL : ℓ < rI) (hN : 1 ≤ N) (i : ℕ) :
    gridNode ℓ rI N i < gridNode ℓ rI N (i + 1) := by
  rw [gridNode_succ]; linarith [spacing_pos hL hN]

lemma gridNode_mem (hL : ℓ < rI) (hN : 1 ≤ N) {i : ℕ} (hi : i ≤ N) :
    gridNode ℓ rI N i ∈ Icc ℓ rI := by
  have hΔ := spacing_pos hL hN
  have hi' : (i : ℝ) ≤ N := by exact_mod_cast hi
  constructor
  · unfold gridNode; nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  · have hNΔ : (N : ℝ) * ((rI - ℓ) / N) = rI - ℓ := by field_simp
    unfold gridNode
    nlinarith

/-- A point of the closed cell `i` has cell index `i`, unless it is the right node. -/
lemma cellIdx_cases (hL : ℓ < rI) (hN : 1 ≤ N) {i : ℕ} (hi : i < N) {u : ℝ}
    (hu : u ∈ Icc (gridNode ℓ rI N i) (gridNode ℓ rI N (i + 1))) :
    cellIdx ℓ rI N u = i ∨ (cellIdx ℓ rI N u = i + 1 ∧ u = gridNode ℓ rI N (i + 1)) := by
  have hΔ := spacing_pos hL hN
  set Δ := (rI - ℓ) / N with hΔdef
  have h1 : (i : ℝ) ≤ (u - ℓ) / Δ := by
    rw [le_div_iff₀ hΔ]; have := hu.1; unfold gridNode at this; linarith
  have h2 : (u - ℓ) / Δ ≤ (i : ℝ) + 1 := by
    rw [div_le_iff₀ hΔ]; have := hu.2; unfold gridNode at this; push_cast at this; linarith
  have h0 : 0 ≤ (u - ℓ) / Δ := (Nat.cast_nonneg i).trans h1
  have hk1 : i ≤ ⌊(u - ℓ) / Δ⌋₊ := Nat.le_floor h1
  have hk2 : ⌊(u - ℓ) / Δ⌋₊ ≤ i + 1 := by
    have := Nat.floor_le_floor h2
    rwa [show ((i : ℝ) + 1) = ((i + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast] at this
  unfold cellIdx
  rw [← hΔdef]
  rcases Nat.eq_or_lt_of_le hk1 with hk | hk
  · left; rw [← hk]; omega
  · have hk' : ⌊(u - ℓ) / Δ⌋₊ = i + 1 := by omega
    have h3 : ((i + 1 : ℕ) : ℝ) ≤ (u - ℓ) / Δ := by rw [← hk']; exact Nat.floor_le h0
    have h4 : (u - ℓ) / Δ = (i : ℝ) + 1 := le_antisymm h2 (by push_cast at h3; exact h3)
    have hu' : u = gridNode ℓ rI N (i + 1) := by
      rw [div_eq_iff hΔ.ne'] at h4
      unfold gridNode; push_cast; rw [← hΔdef]; linarith
    rw [hk']
    by_cases hlast : i + 1 ≤ N - 1
    · right; exact ⟨by omega, hu'⟩
    · left; omega

/-- Every point of `[ℓ, rI]` lies in the closed cell given by its cell index. -/
lemma mem_cell (hL : ℓ < rI) (hN : 1 ≤ N) {x : ℝ} (hx : x ∈ Icc ℓ rI) :
    cellIdx ℓ rI N x < N ∧
      x ∈ Icc (gridNode ℓ rI N (cellIdx ℓ rI N x)) (gridNode ℓ rI N (cellIdx ℓ rI N x + 1)) := by
  have hΔ := spacing_pos hL hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set Δ := (rI - ℓ) / N with hΔdef
  have hNΔ : (N : ℝ) * Δ = rI - ℓ := by rw [hΔdef]; field_simp
  have h0 : 0 ≤ (x - ℓ) / Δ := div_nonneg (by linarith [hx.1]) hΔ.le
  have hle : (x - ℓ) / Δ ≤ N := by rw [div_le_iff₀ hΔ]; linarith [hx.2]
  have hfl := Nat.floor_le h0
  have hfl2 := Nat.lt_floor_add_one ((x - ℓ) / Δ)
  have hidx : cellIdx ℓ rI N x = min (N - 1) ⌊(x - ℓ) / Δ⌋₊ := rfl
  set k := ⌊(x - ℓ) / Δ⌋₊ with hk
  set j := cellIdx ℓ rI N x with hj
  have hjk : j ≤ k := by rw [hidx]; exact min_le_right _ _
  have hjN : j < N := by rw [hidx]; have := min_le_left (N - 1) k; omega
  have hj1 : (j : ℝ) ≤ (x - ℓ) / Δ := le_trans (by exact_mod_cast hjk) hfl
  have hj2 : (x - ℓ) / Δ ≤ (j : ℝ) + 1 := by
    by_cases hkN : k ≤ N - 1
    · have : j = k := by rw [hidx]; exact min_eq_right hkN
      rw [this]; exact hfl2.le
    · have : j = N - 1 := by rw [hidx]; exact min_eq_left (by omega)
      have hc : (j : ℝ) + 1 = N := by
        rw [this]; have : N - 1 + 1 = N := by omega
        exact_mod_cast this
      rw [hc]; exact hle
  refine ⟨hjN, ?_, ?_⟩
  · rw [le_div_iff₀ hΔ] at hj1; unfold gridNode; rw [← hΔdef]; linarith
  · rw [div_le_iff₀ hΔ] at hj2; unfold gridNode; push_cast; rw [← hΔdef]; linarith

/-- On the closed cell `i` the interpolant is the chord through the two nodal values. -/
lemma plInterp_cell (hL : ℓ < rI) (hN : 1 ≤ N) (h : ℝ → ℝ) {i : ℕ} (hi : i < N) {u : ℝ}
    (hu : u ∈ Icc (gridNode ℓ rI N i) (gridNode ℓ rI N (i + 1))) :
    plInterp ℓ rI N h u = h (gridNode ℓ rI N i)
      + (h (gridNode ℓ rI N (i + 1)) - h (gridNode ℓ rI N i)) / ((rI - ℓ) / N)
        * (u - gridNode ℓ rI N i) := by
  have hΔ := spacing_pos hL hN
  rcases cellIdx_cases hL hN hi hu with hc | ⟨hc, rfl⟩
  · unfold plInterp; rw [hc]
  · unfold plInterp; rw [hc, sub_self, mul_zero, add_zero]
    have e : gridNode ℓ rI N (i + 1) - gridNode ℓ rI N i = (rI - ℓ) / N := by
      rw [gridNode_succ]; ring
    rw [e, div_mul_cancel₀ _ hΔ.ne']; ring

lemma plInterp_node (hL : ℓ < rI) (hN : 1 ≤ N) (h : ℝ → ℝ) {i : ℕ} (hi : i ≤ N) :
    plInterp ℓ rI N h (gridNode ℓ rI N i) = h (gridNode ℓ rI N i) := by
  have hΔ := spacing_pos hL hN
  rcases Nat.eq_or_lt_of_le hi with rfl | hlt
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have e : gridNode ℓ rI (j + 1) (j + 1) - gridNode ℓ rI (j + 1) j
        = (rI - ℓ) / ((j + 1 : ℕ) : ℝ) := by
      rw [gridNode_succ]; ring
    rw [plInterp_cell hL hN h (i := j) (by omega) ⟨(gridNode_lt hL hN j).le, le_rfl⟩, e,
      div_mul_cancel₀ _ hΔ.ne']
    ring
  · rw [plInterp_cell hL hN h hlt ⟨le_rfl, (gridNode_lt hL hN i).le⟩]; simp

lemma plInterp_mem_plClass (hL : ℓ < rI) (hN : 1 ≤ N) (h : ℝ → ℝ) :
    plInterp ℓ rI N h ∈ plClass ℓ rI N := by
  intro i hi
  refine ⟨h (gridNode ℓ rI N i) - (h (gridNode ℓ rI N (i + 1)) - h (gridNode ℓ rI N i))
    / ((rI - ℓ) / N) * gridNode ℓ rI N i,
    (h (gridNode ℓ rI N (i + 1)) - h (gridNode ℓ rI N i)) / ((rI - ℓ) / N), fun x hx => ?_⟩
  rw [plInterp_cell hL hN h hi hx]; ring

lemma plInterp_continuousOn (hL : ℓ < rI) (hN : 1 ≤ N) (h : ℝ → ℝ) :
    ContinuousOn (plInterp ℓ rI N h) (Icc ℓ rI) := by
  have key : ∀ k, k ≤ N →
      ContinuousOn (plInterp ℓ rI N h) (Icc (gridNode ℓ rI N 0) (gridNode ℓ rI N k)) := by
    intro k
    induction k with
    | zero => intro _; rw [Icc_self]; exact continuousOn_singleton _ _
    | succ k ih =>
      intro hk
      have hmono : gridNode ℓ rI N 0 ≤ gridNode ℓ rI N k := by
        unfold gridNode
        have := spacing_pos hL hN
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        simp only [Nat.cast_zero, zero_mul, add_zero]
        nlinarith
      rw [← Icc_union_Icc_eq_Icc hmono (gridNode_lt hL hN k).le]
      refine (ih (by omega)).union_of_isClosed ?_ isClosed_Icc isClosed_Icc
      have hc : ContinuousOn (fun u => h (gridNode ℓ rI N k)
          + (h (gridNode ℓ rI N (k + 1)) - h (gridNode ℓ rI N k)) / ((rI - ℓ) / N)
            * (u - gridNode ℓ rI N k)) (Icc (gridNode ℓ rI N k) (gridNode ℓ rI N (k + 1))) := by
        fun_prop
      exact hc.congr fun u hu => plInterp_cell hL hN h (by omega) hu
  have := key N le_rfl
  rwa [gridNode_zero, gridNode_last hN] at this

/-- Nodal interpolation on a uniform grid preserves convexity (Section 3.2). -/
theorem plInterp_convex (hL : ℓ < rI) (hN : 1 ≤ N) {h : ℝ → ℝ}
    (hh : ConvexOn ℝ (Icc ℓ rI) h) :
    ConvexOn ℝ (Icc ℓ rI) (plInterp ℓ rI N h) ∧ ContinuousOn (plInterp ℓ rI N h) (Icc ℓ rI) ∧
      plInterp ℓ rI N h ∈ plClass ℓ rI N := by
  refine ⟨?_, plInterp_continuousOn hL hN h, plInterp_mem_plClass hL hN h⟩
  have hΔ := spacing_pos hL hN
  have hslope : ∀ i < N, plSlope (gridNode ℓ rI N) (plInterp ℓ rI N h) i
      = (h (gridNode ℓ rI N (i + 1)) - h (gridNode ℓ rI N i))
        / (gridNode ℓ rI N (i + 1) - gridNode ℓ rI N i) := by
    intro i hi
    unfold plSlope
    rw [plInterp_node hL hN h (by omega : i + 1 ≤ N), plInterp_node hL hN h hi.le]
  have hdiff : ∀ i, gridNode ℓ rI N (i + 1) - gridNode ℓ rI N i = (rI - ℓ) / N := fun i => by
    rw [gridNode_succ]; ring
  have hiff := pl_convex_iff N (gridNode ℓ rI N) (fun i _ => gridNode_lt hL hN i)
    (plInterp ℓ rI N h) (fun i hi u hu => by
      rw [hslope i hi, hdiff, plInterp_node hL hN h hi.le]
      exact plInterp_cell hL hN h hi hu)
  rw [gridNode_zero, gridNode_last hN] at hiff
  rw [hiff]
  intro i hi
  rw [hslope i (by omega), hslope (i + 1) hi]
  exact hh.slope_mono_adjacent (gridNode_mem hL hN (by omega)) (gridNode_mem hL hN (by omega))
    (gridNode_lt hL hN i) (gridNode_lt hL hN (i + 1))

end Grid

/-! ## Slope jumps of the chord construction -/

set_option maxHeartbeats 1600000 in
/-- For small `t > 0` the chord interval `[-β, β]`, `β = b_{m,2} r_t`, lies in `I`, and the two
slope jumps of the chord construction at `±β` are nonnegative and at most a constant times
`d_t / r_t`. -/
lemma chord_slope_control {f f' q : ℝ → ℝ → ℝ} {ℓ rI t0 κ lam : ℝ} {m : ℕ}
    (H : ContactHyp f f' q ℓ rI t0 κ lam m) :
    ∃ t1 > 0, ∀ t, 0 < t → t < t1 →
      t < t0 ∧ 0 < b2 m * rScale m κ lam t ∧ ℓ ≤ -(b2 m * rScale m κ lam t) ∧
      b2 m * rScale m κ lam t ≤ rI ∧
      0 ≤ f' t (b2 m * rScale m κ lam t)
        - (f t (b2 m * rScale m κ lam t) - f t (-(b2 m * rScale m κ lam t)))
          / (2 * (b2 m * rScale m κ lam t)) ∧
      rScale m κ lam t * (f' t (b2 m * rScale m κ lam t)
        - (f t (b2 m * rScale m κ lam t) - f t (-(b2 m * rScale m κ lam t)))
          / (2 * (b2 m * rScale m κ lam t)))
        ≤ (b2 m * (2 * ((m : ℝ) + 1)) * (2 * m / 3) + 2) * dScale m κ lam t ∧
      0 ≤ (f t (b2 m * rScale m κ lam t) - f t (-(b2 m * rScale m κ lam t)))
          / (2 * (b2 m * rScale m κ lam t)) - f' t (-(b2 m * rScale m κ lam t)) ∧
      rScale m κ lam t * ((f t (b2 m * rScale m κ lam t) - f t (-(b2 m * rScale m κ lam t)))
          / (2 * (b2 m * rScale m κ lam t)) - f' t (-(b2 m * rScale m κ lam t)))
        ≤ (b2 m * (2 * ((m : ℝ) + 1)) * (2 * m / 3) + 2) * dScale m κ lam t := by
  have hm := H.hm
  have hκ := H.hκ
  have hlam := H.hlam
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hb := b2_mem m hm
  set b := b2 m with hbdef
  set R : ℝ := b + 1 with hRdef
  have hb0 : 0 < b := by linarith [hb.1]
  obtain ⟨t1, ht1, hctl⟩ := eventually_control H (η := 1) one_pos
  refine ⟨t1, ht1, fun t ht htt1 => ?_⟩
  obtain ⟨htt0, hXI, hclose, -⟩ := hctl t ht htt1
  have S := scales_of_pos hm hκ hlam ht
  set r := rScale m κ lam t with hrdef
  set d := dScale m κ lam t with hddef
  have hr := S.hr
  have hd := S.hd
  set β : ℝ := b * r with hβdef
  have hβ : 0 < β := by positivity
  have hβX : β ≤ R * r := by rw [hβdef, hRdef]; nlinarith only [hr]
  have hℓX : ℓ ≤ -(R * r) := by linarith [hXI.trans (min_le_left _ _)]
  have hXr : R * r ≤ rI := hXI.trans (min_le_right _ _)
  have hβmem : β ∈ Icc (-(R * r)) (R * r) := ⟨by linarith, hβX⟩
  have hβmem' : -β ∈ Icc (-(R * r)) (R * r) := ⟨by linarith, by linarith⟩
  set A : ℝ → ℝ := fun x => f t x - f t 0 - f' t 0 * x - d * psi m (x / r) with hA
  set A1 : ℝ → ℝ := fun x => f' t x - f' t 0 - Mod' m κ lam t x with hA1
  have hAp := abs_le.mp (hclose β hβmem).1
  have hAm := abs_le.mp (hclose (-β) hβmem').1
  have hA1p := (hclose β hβmem).2
  have hA1m := (hclose (-β) hβmem').2
  have hψm : psi m (-β / r) = psi m (β / r) := by rw [neg_div, psi_neg]
  have hb2m : b ^ (2 * m) = (2 * (m : ℝ) + 3) / 3 := b2_pow hm
  have hModβ : r * Mod' m κ lam t β = b * (2 * ((m : ℝ) + 1) * d) * (2 * m / 3) := by
    have e : lam * (b * r) ^ (2 * m + 1) = b ^ (2 * m) * b * r * ((2 * m + 1) * κ * t) := by
      rw [← S.h1]; ring
    unfold Mod'
    rw [hβdef, e, hb2m, S.h2]
    have hm21 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  have hModβm : Mod' m κ lam t (-β) = -Mod' m κ lam t β := by
    unfold Mod'
    rw [Odd.neg_pow (by exact ⟨m, by ring⟩)]
    ring
  have hMod2 : 2 * d ≤ r * Mod' m κ lam t β := by
    rw [hModβ]
    have h1 : (2 : ℝ) ≤ (m : ℝ) * (m + 1) := by nlinarith only [hm1]
    have h2 : (m : ℝ) * (m + 1) ≤ b * ((m : ℝ) * (m + 1)) :=
      le_mul_of_one_le_left (by positivity) hb.1.le
    have h3 : b * (2 * ((m : ℝ) + 1) * d) * (2 * m / 3) = 4 / 3 * (b * ((m : ℝ) * (m + 1))) * d := by
      ring
    rw [h3]
    have h4 : (2 : ℝ) ≤ b * ((m : ℝ) * (m + 1)) := h1.trans h2
    linarith only [mul_le_mul_of_nonneg_right h4 hd.le, hd]
  set s : ℝ := (f t β - f t (-β)) / (2 * β) with hs
  have hs_eq : r * s = r * f' t 0 + (A β - A (-β)) / (2 * b) := by
    simp only [hs, hA]
    rw [hψm, hβdef]
    field_simp
    ring
  have hAdiff : |(A β - A (-β)) / (2 * b)| ≤ 1 * d := by
    rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < 2 * b), div_le_iff₀ (by linarith)]
    have : |A β - A (-β)| ≤ 2 * (1 * d) := by
      rw [abs_le]; constructor <;> linarith [hAp.1, hAp.2, hAm.1, hAm.2]
    calc |A β - A (-β)| ≤ 2 * (1 * d) := this
      _ ≤ 1 * d * (2 * b) := by nlinarith only [hd, hb.1]
  have h3 := abs_le.mp hAdiff
  have hK : r * Mod' m κ lam t β + 2 * d = (b * (2 * ((m : ℝ) + 1)) * (2 * m / 3) + 2) * d := by
    rw [hModβ]; ring
  have e1 : r * f' t β = r * f' t 0 + r * Mod' m κ lam t β + r * A1 β := by
    simp only [hA1]; ring
  have h2 := abs_le.mp (by rw [abs_mul, abs_of_pos hr]; exact hA1p : |r * A1 β| ≤ 1 * d)
  have e1' : r * f' t (-β) = r * f' t 0 - r * Mod' m κ lam t β + r * A1 (-β) := by
    simp only [hA1]; rw [hModβm]; ring
  have h2' := abs_le.mp (by rw [abs_mul, abs_of_pos hr]; exact hA1m : |r * A1 (-β)| ≤ 1 * d)
  have hR1 : 0 ≤ r * (f' t β - s) := by
    rw [mul_sub, hs_eq, e1]; linarith only [h2.1, h3.2, hMod2]
  have hR2 : r * (f' t β - s) ≤ (b * (2 * ((m : ℝ) + 1)) * (2 * m / 3) + 2) * d := by
    rw [← hK, mul_sub, hs_eq, e1]; linarith only [h2.2, h3.1]
  have hL1 : 0 ≤ r * (s - f' t (-β)) := by
    rw [mul_sub, hs_eq, e1']; linarith only [h2'.2, h3.1, hMod2]
  have hL2 : r * (s - f' t (-β)) ≤ (b * (2 * ((m : ℝ) + 1)) * (2 * m / 3) + 2) * d := by
    rw [← hK, mul_sub, hs_eq, e1']; linarith only [h2'.1, h3.2]
  exact ⟨htt0, hβ, by linarith, by linarith, nonneg_of_mul_nonneg_right hR1 hr, hR2,
    nonneg_of_mul_nonneg_right hL1 hr, hL2⟩

/-- Quadratic contact: chord interval inside `I` and slope jumps `O(t^{3/2})`, for small `t`. -/
lemma chord_jump_control {f f' q : ℝ → ℝ → ℝ} {ℓ rI t0 κ lam : ℝ}
    (H : ContactHyp f f' q ℓ rI t0 κ lam 1) :
    ∃ C > 0, ∃ t1 > 0, ∀ t, 0 < t → t < t1 →
      t < t0 ∧ 0 < b2 1 * rScale 1 κ lam t ∧ ℓ ≤ -(b2 1 * rScale 1 κ lam t) ∧
      b2 1 * rScale 1 κ lam t ≤ rI ∧
      0 ≤ f' t (b2 1 * rScale 1 κ lam t)
        - (f t (b2 1 * rScale 1 κ lam t) - f t (-(b2 1 * rScale 1 κ lam t)))
          / (2 * (b2 1 * rScale 1 κ lam t)) ∧
      f' t (b2 1 * rScale 1 κ lam t)
        - (f t (b2 1 * rScale 1 κ lam t) - f t (-(b2 1 * rScale 1 κ lam t)))
          / (2 * (b2 1 * rScale 1 κ lam t)) ≤ C * t ^ (3 / 2 : ℝ) ∧
      0 ≤ (f t (b2 1 * rScale 1 κ lam t) - f t (-(b2 1 * rScale 1 κ lam t)))
          / (2 * (b2 1 * rScale 1 κ lam t)) - f' t (-(b2 1 * rScale 1 κ lam t)) ∧
      (f t (b2 1 * rScale 1 κ lam t) - f t (-(b2 1 * rScale 1 κ lam t)))
          / (2 * (b2 1 * rScale 1 κ lam t)) - f' t (-(b2 1 * rScale 1 κ lam t))
        ≤ C * t ^ (3 / 2 : ℝ) := by
  have hσ := sigma_pos (m := 1) H.hκ H.hlam
  have hα := alpha_pos (m := 1) H.hκ H.hlam
  have hb := (b2_mem 1 le_rfl).1
  obtain ⟨t1, ht1, hc⟩ := chord_slope_control H
  set K : ℝ := b2 1 * (2 * (((1 : ℕ) : ℝ) + 1)) * (2 * ((1 : ℕ) : ℝ) / 3) + 2 with hK
  have hKpos : 0 < K := by rw [hK]; positivity
  refine ⟨K * (alpha 1 κ lam / sigma 1 κ lam), by positivity, t1, ht1, fun t ht htt1 => ?_⟩
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hc t ht htt1
  have hr := (scales_of_pos le_rfl H.hκ H.hlam ht).hr
  have e : t ^ (1 + 1 / ((1 : ℕ) : ℝ)) = t ^ (3 / 2 : ℝ) * t ^ (1 / (2 * ((1 : ℕ) : ℝ))) := by
    rw [← Real.rpow_add ht]; norm_num
  have hdr : K * dScale 1 κ lam t
      = rScale 1 κ lam t * (K * (alpha 1 κ lam / sigma 1 κ lam) * t ^ (3 / 2 : ℝ)) := by
    unfold dScale rScale; rw [e]; field_simp
  rw [hdr] at h5 h7
  exact ⟨h0, h1, h2, h3, h4, le_of_mul_le_mul_left h5 hr, h6, le_of_mul_le_mul_left h7 hr⟩

/-- **Section 3.2.** For quadratic contact the two slope jumps of the convex chord construction
are `O(t^{3/2})`: with `β = b_{1,2} r_t` and chord slope `s = (f_t(β) - f_t(-β)) / (2β)`,
`0 ≤ f_t'(β) - s ≤ C t^{3/2}` and `0 ≤ s - f_t'(-β) ≤ C t^{3/2}` for all small `t > 0`. -/
theorem chord_jump_bound {f f' q : ℝ → ℝ → ℝ} {ℓ rI t0 κ lam : ℝ}
    (H : ContactHyp f f' q ℓ rI t0 κ lam 1) :
    ∃ C > 0, ∃ t1 > 0, ∀ t, 0 < t → t < t1 →
      (0 ≤ f' t (b2 1 * rScale 1 κ lam t)
        - (f t (b2 1 * rScale 1 κ lam t) - f t (-(b2 1 * rScale 1 κ lam t)))
          / (2 * (b2 1 * rScale 1 κ lam t)) ∧
      f' t (b2 1 * rScale 1 κ lam t)
        - (f t (b2 1 * rScale 1 κ lam t) - f t (-(b2 1 * rScale 1 κ lam t)))
          / (2 * (b2 1 * rScale 1 κ lam t)) ≤ C * t ^ (3 / 2 : ℝ)) ∧
      (0 ≤ (f t (b2 1 * rScale 1 κ lam t) - f t (-(b2 1 * rScale 1 κ lam t)))
          / (2 * (b2 1 * rScale 1 κ lam t)) - f' t (-(b2 1 * rScale 1 κ lam t)) ∧
      (f t (b2 1 * rScale 1 κ lam t) - f t (-(b2 1 * rScale 1 κ lam t)))
          / (2 * (b2 1 * rScale 1 κ lam t)) - f' t (-(b2 1 * rScale 1 κ lam t))
        ≤ C * t ^ (3 / 2 : ℝ)) := by
  obtain ⟨C, hC, t1, ht1, h⟩ := chord_jump_control H
  refine ⟨C, hC, t1, ht1, fun t ht htt1 => ?_⟩
  obtain ⟨-, -, -, -, h4, h5, h6, h7⟩ := h t ht htt1
  exact ⟨⟨h4, h5⟩, h6, h7⟩

/-! ## Interpolation error of the chord construction -/

/-- One-sided (right) slope of the chord construction: `g'` outside `[-β, β)`, the chord slope
inside. -/
def chordSlope (g g' : ℝ → ℝ) (β x : ℝ) : ℝ :=
  if x < -β then g' x else if x < β then (g β - g (-β)) / (2 * β) else g' x

lemma chordRepl_hasDerivWithinAt_Ici {g g' : ℝ → ℝ} {ℓ rI β : ℝ} (hβ : 0 < β)
    (hr : β ≤ rI)
    (hg : ∀ x ∈ Icc ℓ rI, HasDerivWithinAt g (g' x) (Icc ℓ rI) x) {x : ℝ} (hx : x ∈ Ico ℓ rI) :
    HasDerivWithinAt (chordRepl g β) (chordSlope g g' β x) (Ici x) x := by
  have aux : ∀ (F : ℝ → ℝ) (d c : ℝ), x < c → HasDerivWithinAt F d (Icc x c) x →
      (∀ y ∈ Icc x c, chordRepl g β y = F y) →
      HasDerivWithinAt (chordRepl g β) d (Ici x) x := by
    intro F d c hxc hF heq
    exact (hF.congr heq (heq x ⟨le_rfl, hxc.le⟩)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hxc)
  unfold chordSlope
  split_ifs with h1 h2
  · refine aux g _ (-β) h1 ((hg x ⟨hx.1, hx.2.le⟩).mono (Icc_subset_Icc hx.1 (by linarith [hx.2])))
      fun y hy => chordRepl_of_le g hβ ?_
    rw [abs_of_nonpos (by linarith [hy.2])]; linarith [hy.2]
  · refine aux (chordLine g β) _ β h2 ?_
      fun y hy => chordRepl_of_mem g ⟨by linarith [hy.1], hy.2⟩
    have : HasDerivAt (fun y => g (-β) + (g β - g (-β)) / (2 * β) * (y + β))
        ((g β - g (-β)) / (2 * β)) x := by
      simpa using
        ((((hasDerivAt_id x).add_const β).const_mul ((g β - g (-β)) / (2 * β))).const_add (g (-β)))
    exact this.hasDerivWithinAt
  · refine aux g _ rI hx.2 ((hg x ⟨hx.1, hx.2.le⟩).mono (Icc_subset_Icc hx.1 le_rfl))
      fun y hy => chordRepl_of_le g hβ ?_
    exact (by linarith [hy.1] : β ≤ y).trans (le_abs_self y)

/-- A continuous function whose right derivative stays within `E` of `d0` is, up to the linear
function `d0 x`, `E`-Lipschitz. -/
lemma lip_of_rightDeriv {w D : ℝ → ℝ} {a c d0 E : ℝ} (hc : ContinuousOn w (Icc a c))
    (hD : ∀ x ∈ Ico a c, HasDerivWithinAt w (D x) (Ici x) x)
    (hb : ∀ x ∈ Ico a c, |D x - d0| ≤ E) {x y : ℝ} (hax : a ≤ x) (hxy : x ≤ y) (hyc : y ≤ c) :
    |w y - w x - d0 * (y - x)| ≤ E * (y - x) := by
  have hsub : Icc x y ⊆ Icc a c := Icc_subset_Icc hax hyc
  have hsub' : Ico x y ⊆ Ico a c := Ico_subset_Ico hax hyc
  have hlin : ∀ z : ℝ, HasDerivWithinAt (fun z => d0 * z) d0 (Ici z) z := fun z => by
    simpa using ((hasDerivAt_id z).const_mul d0).hasDerivWithinAt
  have h := norm_image_sub_le_of_norm_deriv_right_le_segment (f := fun z => w z - d0 * z)
    (f' := fun z => D z - d0) (C := E) ((hc.mono hsub).sub (by fun_prop))
    (fun z hz => (hD z (hsub' hz)).sub (hlin z))
    (fun z hz => by rw [Real.norm_eq_abs]; exact hb z (hsub' hz)) y ⟨hxy, le_rfl⟩
  rw [Real.norm_eq_abs] at h
  have e : w y - w x - d0 * (y - x) = w y - d0 * y - (w x - d0 * x) := by ring
  rw [e]; exact h

/-- Interpolation error on one cell `[a, a + Δ]` in terms of the slope oscillation `E`. -/
lemma interp_err_le {h : ℝ → ℝ} {a Δ d0 E u : ℝ} (hΔ : 0 < Δ) (hE : 0 ≤ E)
    (hu : u ∈ Icc a (a + Δ))
    (h1 : |h u - h a - d0 * (u - a)| ≤ E * (u - a))
    (h2 : |h (a + Δ) - h u - d0 * (a + Δ - u)| ≤ E * (a + Δ - u)) :
    |h a + (h (a + Δ) - h a) / Δ * (u - a) - h u| ≤ E * Δ := by
  have hua : 0 ≤ u - a := by linarith [hu.1]
  have huc : 0 ≤ a + Δ - u := by linarith [hu.2]
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  have key : h a + (h (a + Δ) - h a) / Δ * (u - a) - h u
      = ((u - a) * (h (a + Δ) - h u - d0 * (a + Δ - u))
          - (a + Δ - u) * (h u - h a - d0 * (u - a))) / Δ := by
    field_simp; ring
  rw [key, abs_div, abs_of_pos hΔ, div_le_iff₀ hΔ]
  have t1 := mul_le_mul_of_nonneg_left a2.2 hua
  have t2 := mul_le_mul_of_nonneg_left a2.1 hua
  have t3 := mul_le_mul_of_nonneg_left a1.2 huc
  have t4 := mul_le_mul_of_nonneg_left a1.1 huc
  have t5 : E * (2 * ((u - a) * (a + Δ - u))) ≤ E * (Δ * Δ) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (u - a - (a + Δ - u))]) hE
  rw [abs_le]; constructor <;> nlinarith only [t1, t2, t3, t4, t5]

/-- Oscillation of the one-sided slope of the chord construction between `a ≤ x`: the Lipschitz
part `M (x - a)` plus the jumps at those kinks `±β` that lie in `(a, x]`. -/
lemma chordSlope_osc {g g' : ℝ → ℝ} {ℓ rI β M J J₁ J₂ a x : ℝ} (hβ : 0 < β) (hℓ : ℓ ≤ -β)
    (hr : β ≤ rI) (hM : 0 ≤ M)
    (hLip : ∀ y ∈ Icc ℓ rI, ∀ z ∈ Icc ℓ rI, y ≤ z → |g' z - g' y| ≤ M * (z - y))
    (hjR : 0 ≤ g' β - (g β - g (-β)) / (2 * β)) (hjR' : g' β - (g β - g (-β)) / (2 * β) ≤ J)
    (hjL : 0 ≤ (g β - g (-β)) / (2 * β) - g' (-β)) (hjL' : (g β - g (-β)) / (2 * β) - g' (-β) ≤ J)
    (ha : ℓ ≤ a) (hax : a ≤ x) (hx : x ≤ rI)
    (hJ1 : a < -β → -β ≤ x → J ≤ J₁) (hJ2 : a < β → β ≤ x → J ≤ J₂)
    (h01 : 0 ≤ J₁) (h02 : 0 ≤ J₂) :
    |chordSlope g g' β x - chordSlope g g' β a| ≤ M * (x - a) + J₁ + J₂ := by
  have hMxa : 0 ≤ M * (x - a) := mul_nonneg hM (by linarith)
  have hMβ : 0 ≤ M * β := mul_nonneg hM hβ.le
  have haI : a ∈ Icc ℓ rI := ⟨ha, by linarith⟩
  have hxI : x ∈ Icc ℓ rI := ⟨by linarith, hx⟩
  have hβI : β ∈ Icc ℓ rI := ⟨by linarith, hr⟩
  have hβI' : -β ∈ Icc ℓ rI := ⟨hℓ, by linarith⟩
  rcases lt_or_ge a (-β) with ha1 | ha1
  · have ea : chordSlope g g' β a = g' a := if_pos ha1
    have L1 := abs_le.mp (hLip a haI (-β) hβI' ha1.le)
    rcases lt_or_ge x (-β) with hx1 | hx1
    · have ex : chordSlope g g' β x = g' x := if_pos hx1
      rw [ex, ea]
      linarith [hLip a haI x hxI hax]
    · rcases lt_or_ge x β with hx2 | hx2
      · have ex : chordSlope g g' β x = (g β - g (-β)) / (2 * β) := by
          unfold chordSlope; rw [if_neg (not_lt.mpr hx1), if_pos hx2]
        have := hJ1 ha1 hx1
        have hm := mul_le_mul_of_nonneg_left (by linarith : -β - a ≤ x - a) hM
        rw [ex, ea, abs_le]; constructor <;> linarith
      · have ex : chordSlope g g' β x = g' x := by
          unfold chordSlope; rw [if_neg (not_lt.mpr hx1), if_neg (not_lt.mpr hx2)]
        have L2 := abs_le.mp (hLip β hβI x hxI hx2)
        have := hJ1 ha1 hx1
        have := hJ2 (by linarith) hx2
        rw [ex, ea, abs_le]; constructor <;> linarith
  · rcases lt_or_ge a β with ha2 | ha2
    · have ea : chordSlope g g' β a = (g β - g (-β)) / (2 * β) := by
        unfold chordSlope; rw [if_neg (not_lt.mpr ha1), if_pos ha2]
      rcases lt_or_ge x β with hx2 | hx2
      · have ex : chordSlope g g' β x = (g β - g (-β)) / (2 * β) := by
          unfold chordSlope; rw [if_neg (not_lt.mpr (ha1.trans hax)), if_pos hx2]
        rw [ex, ea, sub_self, abs_zero]; linarith
      · have ex : chordSlope g g' β x = g' x := by
          unfold chordSlope; rw [if_neg (not_lt.mpr (ha1.trans hax)), if_neg (not_lt.mpr hx2)]
        have L2 := abs_le.mp (hLip β hβI x hxI hx2)
        have := hJ2 ha2 hx2
        have hm := mul_le_mul_of_nonneg_left (by linarith : x - β ≤ x - a) hM
        rw [ex, ea, abs_le]; constructor <;> linarith
    · have ea : chordSlope g g' β a = g' a := by
        unfold chordSlope; rw [if_neg (not_lt.mpr ha1), if_neg (not_lt.mpr ha2)]
      have ex : chordSlope g g' β x = g' x := by
        unfold chordSlope
        rw [if_neg (not_lt.mpr (ha1.trans hax)), if_neg (not_lt.mpr (ha2.trans hax))]
      rw [ex, ea]
      linarith [hLip a haI x hxI hax]

lemma intervalIntegrable_indicator_Ioo (a b p q : ℝ) :
    IntervalIntegrable ((Ioo p q).indicator fun _ => (1 : ℝ)) volume a b :=
  ⟨(intervalIntegrable_const (c := (1 : ℝ)) (a := a) (b := b)).1.indicator measurableSet_Ioo,
    (intervalIntegrable_const (c := (1 : ℝ)) (a := a) (b := b)).2.indicator measurableSet_Ioo⟩

lemma integral_indicator_Ioo_le {a b p q : ℝ} (hab : a ≤ b) (hpq : p ≤ q) :
    ∫ x in a..b, (Ioo p q).indicator (fun _ => (1 : ℝ)) x ≤ q - p := by
  rw [intervalIntegral.integral_of_le hab, setIntegral_indicator measurableSet_Ioo,
    setIntegral_const, smul_eq_mul, mul_one]
  calc volume.real (Ioc a b ∩ Ioo p q) ≤ volume.real (Ioo p q) :=
        measureReal_mono inter_subset_right (by simp)
    _ = q - p := by
        simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hpq)]

set_option maxHeartbeats 1600000 in
/-- **Section 3.2.** Interpolation error of the convex chord construction on a uniform grid of
spacing `Δ = (rI - ℓ)/N`: in the square-integral norm it is at most
`C₁ Δ² + C₂ t^{3/2} Δ^{3/2}` (smooth cells, and the cells containing the two slope jumps), with
constants independent of `t` and `N`. -/
theorem interp_error_bound {f f' q : ℝ → ℝ → ℝ} {ℓ rI t0 κ lam : ℝ}
    (H : ContactHyp f f' q ℓ rI t0 κ lam 1) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ t1 > 0, ∀ t, 0 < t → t < t1 → ∀ N : ℕ, 1 ≤ N →
      ∫ x in ℓ..rI, (plInterp ℓ rI N (chordRepl (f t) (b2 1 * rScale 1 κ lam t)) x
          - chordRepl (f t) (b2 1 * rScale 1 κ lam t) x) ^ 2
        ≤ (C₁ * ((rI - ℓ) / N) ^ 2
            + C₂ * t ^ (3 / 2 : ℝ) * ((rI - ℓ) / N) ^ (3 / 2 : ℝ)) ^ 2 := by
  have hL : ℓ < rI := H.hℓ.trans H.hrI
  have ht0 := H.ht0
  obtain ⟨C, hC, t1, ht1, hjc⟩ := chord_jump_control H
  have hKsub : Icc (0 : ℝ) (t0 / 2) ×ˢ Icc ℓ rI ⊆ Ico 0 t0 ×ˢ Icc ℓ rI :=
    prod_mono (fun t ht => ⟨ht.1, by linarith [ht.2]⟩) le_rfl
  obtain ⟨Mb, hMb⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (H.hq.mono hKsub)
  set M : ℝ := |Mb| + 1 with hMdef
  have hM : 0 < M := by positivity
  set L : ℝ := rI - ℓ with hLdef
  have hLpos : 0 < L := sub_pos.mpr hL
  refine ⟨(3 * L + 1) * M, by positivity, 4 * C, by positivity, min t1 (t0 / 2),
    lt_min ht1 (by linarith), fun t ht htt N hN => ?_⟩
  obtain ⟨htt0, hβ, hℓβ, hβr, hjR, hjR', hjL, hjL'⟩ :=
    hjc t ht (lt_of_lt_of_le htt (min_le_left _ _))
  have htt2 : t ≤ t0 / 2 := (lt_of_lt_of_le htt (min_le_right _ _)).le
  have htmem : t ∈ Ico 0 t0 := ⟨ht.le, htt0⟩
  set β : ℝ := b2 1 * rScale 1 κ lam t with hβdef
  set h : ℝ → ℝ := chordRepl (f t) β with hh
  have hΔ : 0 < L / N := spacing_pos hL hN
  set Δ : ℝ := L / N with hΔdef
  set τ : ℝ := t ^ (3 / 2 : ℝ) with hτ
  have hτpos : 0 < τ := Real.rpow_pos_of_pos ht _
  set J : ℝ := C * τ with hJ
  have hJ0 : 0 ≤ J := by positivity
  have hgc : ContinuousOn (f t) (Icc ℓ rI) := fun x hx =>
    (H.hderiv t htmem x hx).continuousWithinAt
  have hhc : ContinuousOn h (Icc ℓ rI) := chordRepl_continuousOn hβ hℓβ hβr hgc
  have hLip : ∀ y ∈ Icc ℓ rI, ∀ z ∈ Icc ℓ rI, y ≤ z → |f' t z - f' t y| ≤ M * (z - y) := by
    intro y hy z hz hyz
    have hb : ∀ x ∈ Icc ℓ rI, ‖q t x‖ ≤ M := fun x hx => by
      have := hMb (t, x) ⟨⟨ht.le, htt2⟩, hx⟩
      simp only [Function.uncurry] at this
      exact this.trans ((le_abs_self Mb).trans (by rw [hMdef]; linarith))
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (H.hderiv2 t htmem) hb
      (convex_Icc ℓ rI) hy hz
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hyz)] at this
  have hD : ∀ x ∈ Ico ℓ rI,
      HasDerivWithinAt h (chordSlope (f t) (f' t) β x) (Ici x) x := fun x hx =>
    chordRepl_hasDerivWithinAt_Ici hβ hβr (H.hderiv t htmem) hx
  -- pointwise bound on the interpolation error
  have hpt : ∀ x ∈ Icc ℓ rI, (plInterp ℓ rI N h x - h x) ^ 2
      ≤ 3 * M ^ 2 * Δ ^ 4
        + 3 * J ^ 2 * Δ ^ 2 * (Ioo (-β - Δ) (-β + Δ)).indicator (fun _ => (1 : ℝ)) x
        + 3 * J ^ 2 * Δ ^ 2 * (Ioo (β - Δ) (β + Δ)).indicator (fun _ => (1 : ℝ)) x := by
    intro x hx
    obtain ⟨hiN, hxc⟩ := mem_cell hL hN hx
    have hcell := plInterp_cell hL hN h hiN hxc
    have hc : gridNode ℓ rI N (cellIdx ℓ rI N x + 1) = gridNode ℓ rI N (cellIdx ℓ rI N x) + Δ :=
      gridNode_succ _
    have haI : gridNode ℓ rI N (cellIdx ℓ rI N x) ∈ Icc ℓ rI := gridNode_mem hL hN hiN.le
    have hcI : gridNode ℓ rI N (cellIdx ℓ rI N x + 1) ∈ Icc ℓ rI :=
      gridNode_mem hL hN (by omega)
    rw [hc] at hxc hcI hcell
    rw [hcell]
    generalize gridNode ℓ rI N (cellIdx ℓ rI N x) = a at hxc haI hcI
    obtain ⟨i1, hi1, hi1'⟩ : ∃ i1 : ℝ,
        i1 = (Ioo (-β - Δ) (-β + Δ)).indicator (fun _ => (1 : ℝ)) x ∧ (i1 = 0 ∨ i1 = 1) := by
      refine ⟨_, rfl, ?_⟩
      by_cases hmem : x ∈ Ioo (-β - Δ) (-β + Δ)
      · right; exact indicator_of_mem hmem _
      · left; exact indicator_of_notMem hmem _
    obtain ⟨i2, hi2, hi2'⟩ : ∃ i2 : ℝ,
        i2 = (Ioo (β - Δ) (β + Δ)).indicator (fun _ => (1 : ℝ)) x ∧ (i2 = 0 ∨ i2 = 1) := by
      refine ⟨_, rfl, ?_⟩
      by_cases hmem : x ∈ Ioo (β - Δ) (β + Δ)
      · right; exact indicator_of_mem hmem _
      · left; exact indicator_of_notMem hmem _
    rw [← hi1, ← hi2]
    have hi1nn : 0 ≤ i1 := by rcases hi1' with e | e <;> simp [e]
    have hi2nn : 0 ≤ i2 := by rcases hi2' with e | e <;> simp [e]
    have hsq1 : i1 * i1 = i1 := by rcases hi1' with e | e <;> rw [e] <;> norm_num
    have hsq2 : i2 * i2 = i2 := by rcases hi2' with e | e <;> rw [e] <;> norm_num
    set E : ℝ := M * Δ + J * i1 + J * i2 with hE
    have hE0 : 0 ≤ E := by positivity
    have hosc : ∀ z ∈ Ico a (a + Δ),
        |chordSlope (f t) (f' t) β z - chordSlope (f t) (f' t) β a| ≤ E := by
      intro z hz
      have h1 : a < -β → -β ≤ z → J ≤ J * i1 := by
        intro h1 h2
        have hmem : x ∈ Ioo (-β - Δ) (-β + Δ) := ⟨by linarith [hz.2, hxc.1], by linarith [hxc.2]⟩
        rw [hi1, indicator_of_mem hmem, mul_one]
      have h2 : a < β → β ≤ z → J ≤ J * i2 := by
        intro h1 h2
        have hmem : x ∈ Ioo (β - Δ) (β + Δ) := ⟨by linarith [hz.2, hxc.1], by linarith [hxc.2]⟩
        rw [hi2, indicator_of_mem hmem, mul_one]
      have := chordSlope_osc hβ hℓβ hβr hM.le hLip hjR hjR' hjL hjL' haI.1 hz.1
        (by linarith [hz.2, hcI.2]) h1 h2 (mul_nonneg hJ0 hi1nn) (mul_nonneg hJ0 hi2nn)
      have hm := mul_le_mul_of_nonneg_left (by linarith [hz.2] : z - a ≤ Δ) hM.le
      rw [hE]; linarith
    have hcs : Icc a (a + Δ) ⊆ Icc ℓ rI := Icc_subset_Icc haI.1 hcI.2
    have hDc : ∀ z ∈ Ico a (a + Δ),
        HasDerivWithinAt h (chordSlope (f t) (f' t) β z) (Ici z) z := fun z hz =>
      hD z ⟨haI.1.trans hz.1, lt_of_lt_of_le hz.2 hcI.2⟩
    have H1 := lip_of_rightDeriv (hhc.mono hcs) hDc hosc le_rfl hxc.1 hxc.2
    have H2 := lip_of_rightDeriv (hhc.mono hcs) hDc hosc hxc.1 hxc.2 le_rfl
    have herr := interp_err_le hΔ hE0 hxc H1 H2
    have hsq := pow_le_pow_left₀ (abs_nonneg _) herr 2
    rw [sq_abs] at hsq
    refine hsq.trans ?_
    have e0 : E * Δ = M * Δ ^ 2 + J * Δ * i1 + J * Δ * i2 := by rw [hE]; ring
    have e1 : (J * Δ * i1) ^ 2 = J ^ 2 * Δ ^ 2 * i1 := by
      rw [show (J * Δ * i1) ^ 2 = J ^ 2 * Δ ^ 2 * (i1 * i1) by ring, hsq1]
    have e2 : (J * Δ * i2) ^ 2 = J ^ 2 * Δ ^ 2 * i2 := by
      rw [show (J * Δ * i2) ^ 2 = J ^ 2 * Δ ^ 2 * (i2 * i2) by ring, hsq2]
    have e3 : (M * Δ ^ 2) ^ 2 = M ^ 2 * Δ ^ 4 := by ring
    rw [e0]
    nlinarith only [e1, e2, e3, sq_nonneg (M * Δ ^ 2 - J * Δ * i1),
      sq_nonneg (M * Δ ^ 2 - J * Δ * i2), sq_nonneg (J * Δ * i1 - J * Δ * i2)]
  -- integration
  have hint : IntervalIntegrable (fun x => (plInterp ℓ rI N h x - h x) ^ 2) volume ℓ rI := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hL.le]
    exact ((plInterp_continuousOn hL hN h).sub hhc).pow 2
  have hi1 := intervalIntegrable_indicator_Ioo ℓ rI (-β - Δ) (-β + Δ)
  have hi2 := intervalIntegrable_indicator_Ioo ℓ rI (β - Δ) (β + Δ)
  have hFint : IntervalIntegrable (fun x => 3 * M ^ 2 * Δ ^ 4
        + 3 * J ^ 2 * Δ ^ 2 * (Ioo (-β - Δ) (-β + Δ)).indicator (fun _ => (1 : ℝ)) x
        + 3 * J ^ 2 * Δ ^ 2 * (Ioo (β - Δ) (β + Δ)).indicator (fun _ => (1 : ℝ)) x) volume ℓ rI :=
    (IntervalIntegrable.add intervalIntegrable_const (hi1.const_mul _)).add (hi2.const_mul _)
  have hmono := intervalIntegral.integral_mono_on hL.le hint hFint hpt
  have hval : ∫ x in ℓ..rI, (3 * M ^ 2 * Δ ^ 4
        + 3 * J ^ 2 * Δ ^ 2 * (Ioo (-β - Δ) (-β + Δ)).indicator (fun _ => (1 : ℝ)) x
        + 3 * J ^ 2 * Δ ^ 2 * (Ioo (β - Δ) (β + Δ)).indicator (fun _ => (1 : ℝ)) x)
      = 3 * M ^ 2 * Δ ^ 4 * L
        + 3 * J ^ 2 * Δ ^ 2 * (∫ x in ℓ..rI, (Ioo (-β - Δ) (-β + Δ)).indicator (fun _ => (1 : ℝ)) x)
        + 3 * J ^ 2 * Δ ^ 2
          * (∫ x in ℓ..rI, (Ioo (β - Δ) (β + Δ)).indicator (fun _ => (1 : ℝ)) x) := by
    have hc0 : ∫ _ in ℓ..rI, (3 * M ^ 2 * Δ ^ 4 : ℝ) = 3 * M ^ 2 * Δ ^ 4 * L := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hLdef]; ring
    rw [intervalIntegral.integral_add
        (IntervalIntegrable.add intervalIntegrable_const (hi1.const_mul _)) (hi2.const_mul _),
      intervalIntegral.integral_add intervalIntegrable_const (hi1.const_mul _), hc0,
      intervalIntegral.integral_const_mul (3 * J ^ 2 * Δ ^ 2)
        ((Ioo (-β - Δ) (-β + Δ)).indicator fun _ => (1 : ℝ)),
      intervalIntegral.integral_const_mul (3 * J ^ 2 * Δ ^ 2)
        ((Ioo (β - Δ) (β + Δ)).indicator fun _ => (1 : ℝ))]
  have hI1 := integral_indicator_Ioo_le (p := -β - Δ) (q := -β + Δ) hL.le (by linarith)
  have hI2 := integral_indicator_Ioo_le (p := β - Δ) (q := β + Δ) hL.le (by linarith)
  have hcoef : 0 ≤ 3 * J ^ 2 * Δ ^ 2 := by positivity
  have hb1 := mul_le_mul_of_nonneg_left hI1 hcoef
  have hb2 := mul_le_mul_of_nonneg_left hI2 hcoef
  have hs0 : 0 ≤ Δ ^ (3 / 2 : ℝ) := Real.rpow_nonneg hΔ.le _
  have hs32 : (Δ ^ (3 / 2 : ℝ)) ^ 2 = Δ ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hΔ.le]
    norm_num
  have hA : 3 * L ≤ (3 * L + 1) ^ 2 := by nlinarith only [hLpos]
  have hA' := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ M ^ 2 * Δ ^ 4)
  have hcross : 0 ≤ 2 * ((3 * L + 1) * M) * (4 * C) * τ * Δ ^ 2 * Δ ^ (3 / 2 : ℝ) := by positivity
  have hJJ : 0 ≤ C ^ 2 * τ ^ 2 * Δ ^ 3 := by positivity
  have hexp : ((3 * L + 1) * M * Δ ^ 2 + 4 * C * τ * Δ ^ (3 / 2 : ℝ)) ^ 2
      = (3 * L + 1) ^ 2 * (M ^ 2 * Δ ^ 4)
        + 2 * ((3 * L + 1) * M) * (4 * C) * τ * Δ ^ 2 * Δ ^ (3 / 2 : ℝ)
        + 16 * (C ^ 2 * τ ^ 2 * Δ ^ 3) := by
    rw [← hs32]; ring
  rw [hexp]
  rw [hval] at hmono
  have hJe : 3 * J ^ 2 * Δ ^ 2 * (-β + Δ - (-β - Δ)) + 3 * J ^ 2 * Δ ^ 2 * (β + Δ - (β - Δ))
      = 12 * (C ^ 2 * τ ^ 2 * Δ ^ 3) := by rw [hJ]; ring
  linarith only [hmono, hb1, hb2, hA', hcross, hJJ, hJe]

/-! ## The refinement schedule transfers the prediction -/

lemma memLp_two_of_continuousOn {ℓ rI : ℝ} {w : ℝ → ℝ} (hw : ContinuousOn w (Icc ℓ rI)) :
    MemLp w (ENNReal.ofReal 2) (volume.restrict (Ioc ℓ rI)) := by
  have h2 : ENNReal.ofReal 2 = 2 := by simp
  rw [h2, memLp_two_iff_integrable_sq
    ((hw.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)]
  exact ((hw.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self

lemma sqLoss_eq_integral {ℓ rI : ℝ} (hL : ℓ ≤ rI) (g h : ℝ → ℝ) :
    sqLoss g ℓ rI h = ∫ x, |h x - g x| ^ (2 : ℝ) ∂(volume.restrict (Ioc ℓ rI)) := by
  unfold sqLoss
  rw [intervalIntegral.integral_of_le hL]
  simp only [abs_rpow_two]

set_option maxHeartbeats 1600000 in
/-- **Section 3.2, refinement schedule for (13).** Quadratic contact, uniform piecewise-linear
grids with `N(t)` cells and spacing `Δ(t) = (rI - ℓ)/N(t) = o(t^{9/8})`: the loss restricted to
convex piecewise-linear functions on the grid obeys the law (10),
`E_{W,2}(t) ~ (80 √5 / 567) κ^(9/2) / λ^(5/2) t^(9/2)`. This is Proposition 1 with `p = 2`,
`ν = 9/2`, `h_t^app` the convex chord construction and `h_{W,t}` its nodal interpolant. -/
theorem grid_transfer {f f' q : ℝ → ℝ → ℝ} {ℓ rI t0 κ lam : ℝ}
    (H : ContactHyp f f' q ℓ rI t0 κ lam 1) (N : ℝ → ℕ) (hN : ∀ t, 1 ≤ N t)
    (hsched : Tendsto (fun t => (rI - ℓ) / N t / t ^ (9 / 8 : ℝ)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => sInf (sqLoss (f t) ℓ rI '' (plClass ℓ rI (N t) ∩ convexClass ℓ rI))
      / (80 * Real.sqrt 5 / 567 * (κ ^ (9 / 2 : ℝ) / lam ^ (5 / 2 : ℝ)) * t ^ (9 / 2 : ℝ)))
      (𝓝[>] 0) (𝓝 1) := by
  have hL : ℓ < rI := H.hℓ.trans H.hrI
  have hκ := Real.rpow_pos_of_pos H.hκ (9 / 2 : ℝ)
  have hlam := Real.rpow_pos_of_pos H.hlam (5 / 2 : ℝ)
  have hCst : 0 < 80 * Real.sqrt 5 / 567 * (κ ^ (9 / 2 : ℝ) / lam ^ (5 / 2 : ℝ)) := by positivity
  have hfun : ∀ t, (fun h : ℝ → ℝ => ∫ x, |h x - f t x| ^ (2 : ℝ) ∂(volume.restrict (Ioc ℓ rI)))
      = sqLoss (f t) ℓ rI := fun t => funext fun h => (sqLoss_eq_integral hL.le (f t) h).symm
  have hchord := theorem1_chord H
  have happA := hchord.1
  have hΔpos : ∀ t, 0 < (rI - ℓ) / N t := fun t => spacing_pos hL (hN t)
  have key := transfer (volume.restrict (Ioc ℓ rI)) 2 (by norm_num) (convexClass ℓ rI)
    (fun t => plClass ℓ rI (N t)) f (fun t => chordRepl (f t) (b2 1 * rScale 1 κ lam t))
    (fun t => plInterp ℓ rI (N t) (chordRepl (f t) (b2 1 * rScale 1 κ lam t)))
    (80 * Real.sqrt 5 / 567 * (κ ^ (9 / 2 : ℝ) / lam ^ (5 / 2 : ℝ))) (9 / 2) hCst
    (by simp only [hfun]; exact theorem1_ninehalf H) happA
    (by
      filter_upwards [happA, Ioo_mem_nhdsGT H.ht0] with t hA ht
      have hgc : ContinuousOn (f t) (Icc ℓ rI) := fun x hx =>
        (H.hderiv t ⟨ht.1.le, ht.2⟩ x hx).continuousWithinAt
      exact memLp_two_of_continuousOn (hA.1.sub hgc))
    (by
      have h := hchord.2
      have e1 : lawCoeff 1 κ lam
          = 80 * Real.sqrt 5 / 567 * (κ ^ (9 / 2 : ℝ) / lam ^ (5 / 2 : ℝ)) :=
        coeff_ninehalf κ lam H.hκ H.hlam
      have e2 : (2 + 5 / (2 * ((1 : ℕ) : ℝ))) = (9 / 2 : ℝ) := by norm_num
      rw [e1, e2] at h
      refine h.congr fun t => ?_
      rw [sqLoss_eq_integral hL.le])
    (by
      filter_upwards [happA] with t hA
      have h := plInterp_convex hL (hN t) hA.2
      exact ⟨h.2.2, h.2.1, h.1⟩)
    (by
      filter_upwards [happA] with t hA
      exact memLp_two_of_continuousOn ((plInterp_continuousOn hL (hN t) _).sub hA.1))
    (by
      obtain ⟨C₁, hC₁, C₂, hC₂, t1, ht1, herr⟩ := interp_error_bound H
      have hs := schedule_arith (Δ := fun t => (rI - ℓ) / N t) (fun t _ => hΔpos t) hsched C₁ C₂
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact div_nonneg (Real.rpow_nonneg (integral_nonneg fun x =>
          Real.rpow_nonneg (abs_nonneg _) _) _) (Real.rpow_nonneg (le_of_lt ht) _)
      · filter_upwards [Ioo_mem_nhdsGT ht1] with t ht
        have h1 := herr t ht.1 ht.2 (N t) (hN t)
        have hB : 0 ≤ C₁ * ((rI - ℓ) / N t) ^ 2
            + C₂ * t ^ (3 / 2 : ℝ) * ((rI - ℓ) / N t) ^ (3 / 2 : ℝ) := by
          have := Real.rpow_nonneg (hΔpos t).le (3 / 2 : ℝ)
          have := Real.rpow_nonneg ht.1.le (3 / 2 : ℝ)
          positivity
        have hI : ∫ x, |plInterp ℓ rI (N t) (chordRepl (f t) (b2 1 * rScale 1 κ lam t)) x
            - chordRepl (f t) (b2 1 * rScale 1 κ lam t) x| ^ (2 : ℝ) ∂(volume.restrict (Ioc ℓ rI))
            = ∫ x in ℓ..rI, (plInterp ℓ rI (N t) (chordRepl (f t) (b2 1 * rScale 1 κ lam t)) x
              - chordRepl (f t) (b2 1 * rScale 1 κ lam t) x) ^ 2 := by
          rw [intervalIntegral.integral_of_le hL.le]
          simp only [abs_rpow_two]
        have h2 := Real.rpow_le_rpow (intervalIntegral.integral_nonneg hL.le
          fun x _ => sq_nonneg _) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.sqrt_eq_rpow (_ ^ 2), Real.sqrt_sq hB] at h2
        rw [schedule_exponent]
        show _ ^ (1 / (2 : ℝ)) / _ ≤ _
        rw [hI]
        exact div_le_div_of_nonneg_right h2 (Real.rpow_nonneg ht.1.le _))
  simp only [hfun] at key
  exact key

end

end PredictConvexFitLoss

#print axioms PredictConvexFitLoss.schedule_arith
#print axioms PredictConvexFitLoss.plInterp_convex
#print axioms PredictConvexFitLoss.chord_jump_bound
#print axioms PredictConvexFitLoss.interp_error_bound
#print axioms PredictConvexFitLoss.grid_transfer
