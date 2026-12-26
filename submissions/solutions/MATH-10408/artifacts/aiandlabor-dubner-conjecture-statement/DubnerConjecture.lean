import Mathlib

/-!
# Dubner's Conjecture (MATH-10408)

Formalization of Harvey Dubner's 1996 conjecture: every even integer strictly greater than 4208
can be written as the sum of two primes that each belong to a twin prime pair (so-called
*t-primes*).

- **Sources:**
  - Wikipedia, Dubner's conjecture: <https://en.wikipedia.org/wiki/Dubner%27s_conjecture>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file defines `HasTwinPrime` and `DubnerConjecture`, proves
  equivalent formulations of `HasTwinPrime` and `DubnerConjecture`, verifies small examples of
  twin-participating and non-twin-participating primes, and exhibits the representation
  `4210 = 191 + 4019` at the first even integer above the boundary 4208. It does not settle
  `DubnerConjecture`.
-/

/-- A natural number `p` is a twin-participating prime (or *t-prime*) if `p` is prime and at least
one of `p + 2` or `p - 2` is also prime (with `2 ≤ p` in the latter case). -/
def HasTwinPrime (p : ℕ) : Prop :=
  p.Prime ∧ ((p + 2).Prime ∨ (2 ≤ p ∧ (p - 2).Prime))

/-- Open problem (MATH-10408, Dubner's conjecture): every even natural number greater than 4208 is
the sum of two twin-participating primes. -/
def DubnerConjecture : Prop :=
  ∀ n : ℕ, Even n → 4208 < n → ∃ p q : ℕ, HasTwinPrime p ∧ HasTwinPrime q ∧ p + q = n

/-- The explicit `2 ≤ p` guard in `HasTwinPrime` is redundant because `p.Prime` implies `2 ≤ p`. -/
theorem hasTwinPrime_iff (p : ℕ) :
    HasTwinPrime p ↔ p.Prime ∧ ((p + 2).Prime ∨ (p - 2).Prime) := by
  unfold HasTwinPrime
  constructor
  · rintro ⟨hp, h | ⟨_, hm⟩⟩
    · exact ⟨hp, Or.inl h⟩
    · exact ⟨hp, Or.inr hm⟩
  · rintro ⟨hp, h | hm⟩
    · exact ⟨hp, Or.inl h⟩
    · exact ⟨hp, Or.inr ⟨hp.two_le, hm⟩⟩

/-- Every twin-participating prime is odd (in particular, 2 has no twin prime). -/
theorem hasTwinPrime_odd {p : ℕ} (hp : HasTwinPrime p) : Odd p := by
  rcases hp with ⟨hprime, hplus | ⟨_, hminus⟩⟩
  · rcases hprime.eq_two_or_odd' with rfl | hodd
    · norm_num at hplus
    · exact hodd
  · rcases hprime.eq_two_or_odd' with rfl | hodd
    · norm_num at hminus
    · exact hodd

/-- Dubner's conjecture is equivalent to its formulation parameterized by `2 * k` for `k ≥ 2105`. -/
theorem dubnerConjecture_iff_two_mul :
    DubnerConjecture ↔
      ∀ k : ℕ, 2105 ≤ k → ∃ p q : ℕ, HasTwinPrime p ∧ HasTwinPrime q ∧ p + q = 2 * k := by
  unfold DubnerConjecture
  constructor
  · intro h k hk
    exact h (2 * k) ⟨k, by omega⟩ (by omega)
  · intro h n ⟨k, hk⟩ hgt
    have hkge : 2105 ≤ k := by omega
    rcases h k hkge with ⟨p, q, hp, hq, hsum⟩
    exact ⟨p, q, hp, hq, by omega⟩

theorem not_hasTwinPrime_2 : ¬ HasTwinPrime 2 := by
  intro h
  have hodd : Odd 2 := hasTwinPrime_odd h
  norm_num at hodd

theorem hasTwinPrime_3 : HasTwinPrime 3 := ⟨by norm_num, Or.inl (by norm_num)⟩
theorem hasTwinPrime_5 : HasTwinPrime 5 := ⟨by norm_num, Or.inl (by norm_num)⟩
theorem hasTwinPrime_7 : HasTwinPrime 7 := ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
theorem hasTwinPrime_11 : HasTwinPrime 11 := ⟨by norm_num, Or.inl (by norm_num)⟩
theorem hasTwinPrime_13 : HasTwinPrime 13 := ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩

theorem not_hasTwinPrime_23 : ¬ HasTwinPrime 23 := by
  unfold HasTwinPrime
  norm_num

/-- The first even integer strictly above 4208 satisfies Dubner's representation:
`4210 = 191 + 4019`, where `(191, 193)` and `(4019, 4021)` are twin prime pairs. -/
theorem dubner_4210 :
    ∃ p q : ℕ, HasTwinPrime p ∧ HasTwinPrime q ∧ p + q = 4210 := by
  refine ⟨191, 4019, ?_, ?_, by norm_num⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · exact ⟨by norm_num, Or.inl (by norm_num)⟩
