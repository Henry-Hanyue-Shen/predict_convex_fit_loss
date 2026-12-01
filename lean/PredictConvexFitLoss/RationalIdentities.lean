/-
Auxiliary rational identities (plain algebra, no analysis).

IMPORTANT: these are NOT formalizations of the paper's statements. They are stated over `Rat`, or
over an arbitrary characteristic-zero field where a hypothesis such as `b^2 = 5/3` has no rational
solution (no real numbers, no integrals, no square roots, no trigonometric functions) and only check the
polynomial / rational arithmetic that the paper's closed forms rest on. Each docstring says which
paper item the identity belongs to and what is left unformalized.
-/

namespace PredictConvexFitLoss.Core

/-! ## (Theorem 1, closed forms for p = 2, m = 1): psi_1(z) = z^4 - 2 z^2 -/

/-- Balance equation (7) for p = 2, m = 1, after integrating the polynomial by hand:
`b * psi(b) - b^5/5 + 2 b^3/3` vanishes when `b^2 = 5/3`.
(The step "integral of psi(b) - psi(z) over [0,b] equals this polynomial" is not formalized.) -/
theorem balance_m1_p2 {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (b : α) (hb : b ^ 2 = 5 / 3) :
    b * (b ^ 4 - 2 * b ^ 2) - b ^ 5 / 5 + 2 * b ^ 3 / 3 = 0 := by
  have h4 : b ^ 4 = 25 / 9 := by grind
  grind

/-- psi_1(b) = -5/9 when b^2 = 5/3. -/
theorem psi_m1_at_b {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (b : α) (hb : b ^ 2 = 5 / 3) : b ^ 4 - 2 * b ^ 2 = -5 / 9 := by
  grind

/-- Expansion of the squared integrand of E_{1,2}. -/
theorem integrand_m1_p2 (z : Rat) :
    (-5 / 9 - (z ^ 4 - 2 * z ^ 2)) ^ 2
      = z ^ 8 - 4 * z ^ 6 + 46 / 9 * z ^ 4 - 20 / 9 * z ^ 2 + 25 / 81 := by
  grind

/-- Antiderivative of the expanded integrand evaluated at `b` with `b^2 = 5/3` equals `(640/5103) b`.
Twice this is `(1280/5103) b`, the rational part of E_{1,2} = (1280/5103) sqrt(5/3).
(The integral itself and `b = sqrt(5/3)` are not formalized.) -/
theorem antiderivative_m1_p2 {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (b : α) (hb : b ^ 2 = 5 / 3) :
    b ^ 9 / 9 - 4 * b ^ 7 / 7 + 46 * b ^ 5 / 45 - 20 * b ^ 3 / 27 + 25 * b / 81
      = 640 / 5103 * b := by
  have h3 : b ^ 3 = 5 / 3 * b := by grind
  have h5 : b ^ 5 = 25 / 9 * b := by grind
  have h7 : b ^ 7 = 125 / 27 * b := by grind
  have h9 : b ^ 9 = 625 / 81 * b := by grind
  grind

/-- Rational part of the eq. (10) coefficient: alpha^2 sigma E_{1,2} with sigma^2 = 3 kappa/lambda,
alpha = kappa sigma^2/4 gives (kappa^2 sigma^5/16)(1280/5103) sqrt(5/3), and
sigma^5 sqrt(5/3) = 9 sqrt 5 (kappa/lambda)^(5/2); the rational factor is 9*1280/(16*5103) = 80/567.
(The handling of the square roots and real powers is not formalized.) -/
theorem coeff_rational_part : (9 : Rat) * 1280 / (16 * 5103) = 80 / 567 := by
  grind

/-! ## Section 4.5, exact representation counterexample -/

/-- The identity for Q(a,b) - Q(a*,b*), with Q(a,b) = (a-1)^2 + (1/2)(b-(1+t)/3)^2,
a* = 1 + t/19, b* = 1/3 + t/57. -/
theorem Q_identity (a b t : Rat) :
    ((a - 1) ^ 2 + 1 / 2 * (b - (1 + t) / 3) ^ 2)
      - (((1 + t / 19) - 1) ^ 2 + 1 / 2 * ((1 / 3 + t / 57) - (1 + t) / 3) ^ 2)
      = (a - (1 + t / 19)) ^ 2 + 1 / 2 * (b - (1 / 3 + t / 57)) ^ 2
        + 2 * t / 19 * (a - 3 * b) := by
  grind

/-- Q(a*,b*) = t^2/19 (so the integrated loss over a period of length 2 pi is 2 pi t^2/19). -/
theorem Q_min_value (t : Rat) :
    ((1 + t / 19) - 1) ^ 2 + 1 / 2 * ((1 / 3 + t / 57) - (1 + t) / 3) ^ 2 = t ^ 2 / 19 := by
  grind

/-- (a*, b*) lies on the boundary a = 3 b of the feasible set. -/
theorem star_on_boundary (t : Rat) : (1 + t / 19) = 3 * (1 / 3 + t / 57) := by
  grind

/-! ## Section 4.5 (two-harmonic target) -/

/-- With c = cos 6 theta and cos 12 theta = 2 c^2 - 1:
1 - (35/100) c - (143/220)(2 c^2 - 1) = (1 - c)(33/20 + (13/10) c). -/
theorem two_harmonic_factor (c : Rat) :
    1 - 35 / 100 * c - 143 / 220 * (2 * c ^ 2 - 1) = (1 - c) * (33 / 20 + 13 / 10 * c) := by
  grind

end PredictConvexFitLoss.Core

#print axioms PredictConvexFitLoss.Core.balance_m1_p2
#print axioms PredictConvexFitLoss.Core.psi_m1_at_b
#print axioms PredictConvexFitLoss.Core.integrand_m1_p2
#print axioms PredictConvexFitLoss.Core.antiderivative_m1_p2
#print axioms PredictConvexFitLoss.Core.coeff_rational_part
#print axioms PredictConvexFitLoss.Core.Q_identity
#print axioms PredictConvexFitLoss.Core.Q_min_value
#print axioms PredictConvexFitLoss.Core.star_on_boundary
#print axioms PredictConvexFitLoss.Core.two_harmonic_factor
