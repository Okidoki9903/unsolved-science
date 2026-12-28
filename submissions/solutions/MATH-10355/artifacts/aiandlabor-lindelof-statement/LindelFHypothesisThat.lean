import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic

/-!
# The Lindelöf Hypothesis (MATH-10355)

Formalization of the Lindelöf hypothesis, which states that the Riemann zeta function
on the critical line grows slower than any power of t.

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Analytic_number_theory>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and provides basic
  properties of the Riemann zeta function. It does not settle the hypothesis.
- **Definition:** The Lindelöf hypothesis asserts that for every ε > 0,
  ζ(1/2 + it) = o(t^ε) as t → ∞.
-/

/-- The Lindelöf hypothesis: for every ε > 0, ζ(1/2 + it) = o(t^ε) as t → ∞. -/
def LindelofHypothesis : Prop :=
  ∀ ε : ℝ, ε > 0 →
    Asymptotics.IsLittleO Filter.atTop
      (fun t : ℝ => riemannZeta (1 / 2 + (t : ℂ) * Complex.I))
      (fun t : ℝ => t ^ ε)

/-- The value of the Riemann zeta function at 0 is -1/2. -/
theorem riemannZeta_zero_val : riemannZeta 0 = -1 / 2 :=
  riemannZeta_zero
