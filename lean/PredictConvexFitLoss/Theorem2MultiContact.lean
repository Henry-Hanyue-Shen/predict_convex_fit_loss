/-
Remark after Theorem 2: finitely many separated angular contacts.

"For finitely many separated angular contacts with orders `2 m_j`, apply the same construction and
lower bound in disjoint neighborhoods. Their contributions sum as
`E_p(t) = Σ_j C_j t^{ν_j} + o(Σ_j t^{ν_j})`, where `C_j` and `ν_j` use each contact's data."

Here `C_j = α_j^p σ_j E_{m_j,p}` and `ν_j = p + (2p+1)/(2 m_j)`, with the scales of eq. (5) and the
model quantities of eqs. (7)-(8) computed from the data `(m_j, κ_j, λ_j)` of the `j`-th contact.

The bounds are in `Theorem2MultiContactBounds.lean`; the membership of the simultaneous sine
replacement in the class `H` is in `PiecewiseSupport.lean`.
-/
import PredictConvexFitLoss.Theorem2MultiContactBounds
import PredictConvexFitLoss.PiecewiseSupport

open MeasureTheory Set Filter Topology
open scoped Real

namespace PredictConvexFitLoss

noncomputable section

/-- **Remark after Theorem 2 (several contacts).** Let `f_t` be a positive `2π`-periodic target
with `f_t, f_t', f_t''` jointly continuous for `0 ≤ t < t0`, and let `q_t = f_t'' + f_t` satisfy
the contact expansion (4) with uniform remainder at each of the contacts `c j` (pairwise distinct
within one period), with data `(m j, κ j, λ j)`, and `q_0 > 0` away from the contacts. For `p > 1`
and the balance roots `b j = b_{m_j,p}`:

1. `E_p(t) = Σ_j C_j t^{ν_j} + o(Σ_j t^{ν_j})` as `t → 0+`;
2. equivalently `E_p(t) / Σ_j C_j t^{ν_j} → 1`;
3. the simultaneous sine replacement on the arcs `[c j - β_j, c j + β_j]`,
   `β_j = arctan (b_j r_{t,j})`, is a support function for all small `t > 0`;
4. its loss has the same asymptotics. -/
theorem theorem2_multi
    {n : ℕ} {c : Fin n → ℝ} {m : Fin n → ℕ} {κ lam b : Fin n → ℝ}
    {f f' f'' : ℝ → ℝ → ℝ} {t0 p : ℝ}
    (hn : 0 < n) (hc : StrictMono c) (hspan : ∀ i j, c j < c i + 2 * π)
    (ht0 : 0 < t0)
    (hpos : ∀ t ∈ Ico 0 t0, ∀ θ, 0 < f t θ)
    (hper : ∀ t ∈ Ico 0 t0, Function.Periodic (f t) (2 * π))
    (hf : ContinuousOn (Function.uncurry f) (Ico 0 t0 ×ˢ (univ : Set ℝ)))
    (hf' : ContinuousOn (Function.uncurry f') (Ico 0 t0 ×ˢ (univ : Set ℝ)))
    (hf'' : ContinuousOn (Function.uncurry f'') (Ico 0 t0 ×ˢ (univ : Set ℝ)))
    (hderiv : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f t) (f' t θ) θ)
    (hderiv2 : ∀ t ∈ Ico 0 t0, ∀ θ, HasDerivAt (f' t) (f'' t θ) θ)
    (hκ : ∀ j, 0 < κ j) (hlam : ∀ j, 0 < lam j) (hm : ∀ j, 1 ≤ m j)
    (hqpos : ∀ θ, (∀ j, Real.cos (θ - c j) ≠ 1) → 0 < f'' 0 θ + f 0 θ)
    (hrem : ∀ j, ∀ η > 0, ∃ δ ∈ Ioo 0 t0, ∀ t x : ℝ, 0 ≤ t → t < δ → |x| < δ →
      |f'' t (c j + x) + f t (c j + x) - (-(κ j) * t + lam j * x ^ (2 * m j))|
        ≤ η * (t + |x| ^ (2 * m j)))
    (hp : 1 < p) (hb : ∀ j, b j ∈ Ioo 1 (bMax (m j))) (hbal : ∀ j, balance (m j) p (b j) = 0) :
    Tendsto
      (fun t => (sInf ((fun h : ℝ → ℝ => ∫ θ in (-π)..π, |h θ - f t θ| ^ p) '' supportClass)
          - ∑ j, alpha (m j) (κ j) (lam j) ^ p * sigma (m j) (κ j) (lam j)
              * modelLoss (m j) p (b j) * t ^ lawExponent (m j) p)
        / ∑ j, t ^ lawExponent (m j) p)
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto
      (fun t => sInf ((fun h : ℝ → ℝ => ∫ θ in (-π)..π, |h θ - f t θ| ^ p) '' supportClass)
        / ∑ j, alpha (m j) (κ j) (lam j) ^ p * sigma (m j) (κ j) (lam j)
              * modelLoss (m j) p (b j) * t ^ lawExponent (m j) p)
      (𝓝[>] 0) (𝓝 1) ∧
    (∀ᶠ t in 𝓝[>] 0,
      multiRepl (f t) c (fun j => Real.arctan (b j * rScale (m j) (κ j) (lam j) t))
        ∈ supportClass) ∧
    Tendsto
      (fun t => (∫ θ in (-π)..π, |multiRepl (f t) c
            (fun j => Real.arctan (b j * rScale (m j) (κ j) (lam j) t)) θ - f t θ| ^ p)
        / ∑ j, alpha (m j) (κ j) (lam j) ^ p * sigma (m j) (κ j) (lam j)
              * modelLoss (m j) p (b j) * t ^ lawExponent (m j) p)
      (𝓝[>] 0) (𝓝 1) :=
  theorem2_multi_of_mem hn hc hspan ht0 hpos hper hf hf' hf'' hderiv hderiv2 hκ hlam hm hqpos hrem
    hp hb hbal
    (fun _ _ _ _ hper' hpos' hd hd2 hβ0 hβ1 hsep hwrap hq hR hL =>
      multiRepl_mem_supportClass hn hper' hpos' hd hd2 hβ0 hβ1 hsep hwrap hq hR hL)

end

end PredictConvexFitLoss

#print axioms PredictConvexFitLoss.theorem2_multi
