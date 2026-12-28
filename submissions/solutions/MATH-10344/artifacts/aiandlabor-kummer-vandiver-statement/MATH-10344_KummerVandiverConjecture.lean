import Mathlib

/-!
# Kummer–Vandiver conjecture (MATH-10344)

The Kummer–Vandiver conjecture states that a prime `p` does not divide the class
number of the maximal real subfield `ℚ(ζ_p)⁺` of the `p`-th cyclotomic field.

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and does not settle it.
-/

/-- The maximal real subfield of the `p`-th cyclotomic field, as a subfield of
`CyclotomicField p ℚ`. Mathlib's `NumberField.maximalRealSubfield K` consists of the
elements of `K` fixed by complex conjugation under every complex embedding, which for
`K = ℚ(ζ_p)` is exactly `ℚ(ζ_p)⁺`. -/
noncomputable def maximalRealCyclotomic (p : ℕ) : Subfield (CyclotomicField p ℚ) :=
  NumberField.maximalRealSubfield (CyclotomicField p ℚ)

/-- The Kummer–Vandiver conjecture: for every prime `p`, `p` does not divide the class
number of the maximal real subfield of the `p`-th cyclotomic field. -/
def KummerVandiverConjecture : Prop :=
  ∀ p : ℕ, p.Prime → ¬ p ∣ NumberField.classNumber (maximalRealCyclotomic p)

/-- The rational field has class number one. -/
theorem classNumber_rat_eq_one : NumberField.classNumber ℚ = 1 :=
  Rat.classNumber_eq

/-- `3` does not divide `1`, the class number of `ℚ`, which is the maximal real
subfield of the third cyclotomic field. -/
theorem three_not_dvd_one : ¬ (3 ∣ 1) := by decide

/-- `5` does not divide `1`. -/
theorem five_not_dvd_one : ¬ (5 ∣ 1) := by decide
