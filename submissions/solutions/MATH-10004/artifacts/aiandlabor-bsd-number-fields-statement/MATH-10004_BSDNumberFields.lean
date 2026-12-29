import Mathlib

/-!
# Birch and Swinnerton-Dyer over number fields (MATH-10004)

The Birch and Swinnerton-Dyer conjecture for an elliptic curve `E` over a
number field `K`: the Mordell-Weil rank of `E(K)` equals the order of
vanishing at `s = 1` of the Hasse-Weil `L`-function `L(E/K, s)`.
The catalog entry MATH-10004 notes that the conjecture can be formulated for
elliptic curves over any number field.

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Millennium_Prize_Problems>
- **Author:** AIandLabor
- **Status:** The catalog lists MATH-10004 as open. A December 2026 preprint
  claims a proof of the Birch and Swinnerton-Dyer conjecture for elliptic curves
  over `ℚ`; Wikipedia describes that claim as still being verified. The
  statement below is the formulation over an arbitrary number field.
  This file records the statement and checks small facts. It does not settle
  `BirchSwinnertonDyerNumberField`.
- **Definition:** The Mordell-Weil rank is `Module.finrank ℚ (ℚ ⊗[ℤ] E(K))`.
  Mathlib defines the Hasse-Weil `L`-series of a Weierstrass curve over a
  number field, but not its analytic continuation. The analytic rank is
  therefore the order of vanishing at `1` of an entire function that agrees
  with the `L`-series on the half-plane `re s > 3/2`. The conjecture is stated
  for every such continuation; it presupposes analytic continuation, which is
  known over `ℚ` by modularity and is not known for every number field.
-/

open scoped TensorProduct

/-- The Mordell-Weil rank of an elliptic curve over a field. -/
noncomputable def mordellWeilRank {K : Type} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] : ℕ :=
  Module.finrank ℚ (ℚ ⊗[ℤ] W.toAffine.Point)

/-- An entire function continuing the Hasse-Weil `L`-series of `W`. -/
def IsLContinuation {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K)
    (Λ : ℂ → ℂ) : Prop :=
  Differentiable ℂ Λ ∧ ∀ s : ℂ, 3 / 2 < s.re → Λ s = W.LSeries s

/-- Birch and Swinnerton-Dyer over number fields (MATH-10004): for every
elliptic curve over a number field and every entire continuation `Λ` of its
Hasse-Weil `L`-series, the Mordell-Weil rank equals the order of vanishing of
`Λ` at `s = 1`. An entire continuation is unique if it exists, by the identity
theorem. -/
def BirchSwinnertonDyerNumberField : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] (Λ : ℂ → ℂ),
      IsLContinuation W Λ → mordellWeilRank W = analyticOrderNatAt Λ 1

/-- The constant function `1` has order of vanishing `0` at `1`. -/
theorem analyticOrderNatAt_one_at_one :
    analyticOrderNatAt (fun _ : ℂ => (1 : ℂ)) 1 = 0 := by
  simp

/-- The identity function has order of vanishing `0` at `1`, since `1 ≠ 0`. -/
theorem analyticOrderNatAt_id_at_one :
    analyticOrderNatAt (fun s : ℂ => s) 1 = 0 := by
  have h := analyticOrderAt_id_sub_const_of_ne (c := (0 : ℂ)) (x := (1 : ℂ)) one_ne_zero
  simp only [sub_zero] at h
  simp [analyticOrderNatAt, h]

/-- An entire continuation is unique on the half-plane of convergence, where it
equals the `L`-series. -/
theorem continuation_eq_LSeries {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (Λ : ℂ → ℂ) (h : IsLContinuation W Λ)
    (s : ℂ) (hs : 3 / 2 < s.re) : Λ s = W.LSeries s :=
  h.2 s hs
