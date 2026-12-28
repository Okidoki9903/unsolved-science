import Mathlib

/-!
# Artin's conjecture on primitive roots (MATH-10403)

Catalog statement: Artin's conjecture on primitive roots that if an integer is neither a
perfect square nor -1, then it is a primitive root modulo infinitely many prime numbers p.

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Prime_numbers>
  - Wikipedia, Artin's conjecture on primitive roots:
    <https://en.wikipedia.org/wiki/Artin%27s_conjecture_on_primitive_roots>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and checks that 2 is a
  primitive root modulo 3 and 5, and not modulo 7. It does not settle the conjecture.
- **Definition:** An integer `a` is a primitive root modulo a prime `p` when the
  multiplicative order of `a` modulo `p` equals `p - 1`.
-/

/-- `a` is a primitive root modulo `p`: the order of `a` in `ZMod p` is `p - 1`. -/
def IsPrimitiveRootMod (a : ℤ) (p : ℕ) : Prop :=
  orderOf (a : ZMod p) = p - 1

/-- MATH-10403: every integer `a` that is not a perfect square and not `-1` is a
primitive root modulo infinitely many primes `p`. -/
def ArtinsConjectureOnPrimitiveRoots : Prop :=
  ∀ a : ℤ, (¬ ∃ n : ℤ, n ^ 2 = a) → a ≠ -1 →
    {p : ℕ | p.Prime ∧ IsPrimitiveRootMod a p}.Infinite

theorem primitiveRoot_two_mod_three : IsPrimitiveRootMod 2 3 := by
  unfold IsPrimitiveRootMod
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m; decide

theorem primitiveRoot_two_mod_five : IsPrimitiveRootMod 2 5 := by
  unfold IsPrimitiveRootMod
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

theorem not_primitiveRoot_two_mod_seven : ¬ IsPrimitiveRootMod 2 7 := by
  unfold IsPrimitiveRootMod
  intro h
  have h3 : ((2 : ℤ) : ZMod 7) ^ 3 = 1 := by decide
  have hdvd := orderOf_dvd_of_pow_eq_one h3
  rw [h] at hdvd
  norm_num at hdvd
theorem two_not_square : ¬ ∃ n : ℤ, n ^ 2 = 2 := by
  rintro ⟨n, hn⟩
  have h1 : n < 2 := by nlinarith
  have h2 : -2 < n := by nlinarith
  interval_cases n <;> norm_num at hn
