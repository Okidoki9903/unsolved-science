import Mathlib

/-!
# Relatively Prime Amicable Numbers (MATH-10316)

Formalization of the question: are there any pairs of relatively prime amicable numbers?

- **Sources:**
  - Wikipedia, Amicable numbers: <https://en.wikipedia.org/wiki/Amicable_numbers>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file defines proper divisor sums, amicable pairs, and
  relatively prime amicable pairs, proves symmetry and positivity of amicable pairs, and
  checks that `(220, 284)` is an amicable pair that is not relatively prime (with `gcd 220 284 = 4`),
  while `(6, 6)` is excluded by distinctness. It does not settle `ExistsCoprimeAmicablePair`.
- **Definition:** `(a, b)` is an amicable pair when `0 < a`, `0 < b`, `a ≠ b`,
  `properDivisorSum a = b`, and `properDivisorSum b = a`. It is relatively prime when
  `Nat.Coprime a b`.
-/

/-- The sum of proper divisors of `n` (all positive divisors of `n` strictly less than `n`). -/
def properDivisorSum (n : ℕ) : ℕ :=
  ∑ d ∈ n.properDivisors, d

/-- Two positive integers `a` and `b` form an amicable pair if they are distinct and each
equals the sum of the proper divisors of the other. -/
def IsAmicablePair (a b : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ a ≠ b ∧ properDivisorSum a = b ∧ properDivisorSum b = a

/-- The catalog question (MATH-10316): does there exist a pair of relatively prime amicable
numbers? -/
def ExistsCoprimeAmicablePair : Prop :=
  ∃ a b : ℕ, IsAmicablePair a b ∧ Nat.Coprime a b

/-- Amicability is symmetric. -/
theorem IsAmicablePair.symm {a b : ℕ} (h : IsAmicablePair a b) : IsAmicablePair b a :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.2, h.2.2.2.1⟩

/-- Every amicable pair has `a < b` or `b < a`, so an ordered formulation is equivalent. -/
theorem existsCoprimeAmicablePair_iff_ordered :
    ExistsCoprimeAmicablePair ↔
      ∃ a b : ℕ, a < b ∧ IsAmicablePair a b ∧ Nat.Coprime a b := by
  constructor
  · rintro ⟨a, b, hab, hcop⟩
    rcases lt_or_gt_of_ne hab.2.2.1 with hlt | hgt
    · exact ⟨a, b, hlt, hab, hcop⟩
    · exact ⟨b, a, hgt, hab.symm, hcop.symm⟩
  · rintro ⟨a, b, -, hab, hcop⟩
    exact ⟨a, b, hab, hcop⟩

/-! ### Small checks -/

theorem properDivisorSum_220 : properDivisorSum 220 = 284 := by decide

theorem properDivisorSum_284 : properDivisorSum 284 = 220 := by decide

theorem isAmicablePair_220_284 : IsAmicablePair 220 284 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · decide
  · decide

theorem not_coprime_220_284 : ¬ Nat.Coprime 220 284 := by decide

theorem not_isAmicablePair_6_6 : ¬ IsAmicablePair 6 6 := by
  rintro ⟨-, -, hne, -⟩
  exact hne rfl
