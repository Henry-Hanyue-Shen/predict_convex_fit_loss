/-
Sine replacement on several disjoint arcs.

Used for the remark after Theorem 2 of the paper (finitely many separated angular contacts):
the feasible construction replaces the target near every contact at once.
-/
import PredictConvexFitLoss.Theorem2Lemmas

open scoped Real

namespace PredictConvexFitLoss

noncomputable section

/-- The sine replacement of `g` on the arc of half-width `β` centred at `c`: `sineRepl` applied to
the rotated function `φ ↦ g (φ + c)`, rotated back. -/
def sineReplAt (g : ℝ → ℝ) (c β θ : ℝ) : ℝ := sineRepl (fun φ => g (φ + c)) β (θ - c)

/-- Simultaneous sine replacement of `g` on the arcs of half-widths `β j` centred at `c j`.
When the arcs are pairwise disjoint (mod `2π`), this is `sineReplAt g (c j) (β j)` on the `j`-th
arc and `g` outside all arcs. -/
def multiRepl (g : ℝ → ℝ) {n : ℕ} (c β : Fin n → ℝ) (θ : ℝ) : ℝ :=
  g θ + ∑ j, (sineReplAt g (c j) (β j) θ - g θ)

end

end PredictConvexFitLoss
