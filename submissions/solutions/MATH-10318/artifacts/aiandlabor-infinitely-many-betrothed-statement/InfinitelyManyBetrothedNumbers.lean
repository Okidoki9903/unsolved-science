import Mathlib

/-!
# Are there infinitely many betrothed numbers? (MATH-10318)

Catalog statement: Are there infinitely many betrothed numbers?

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#General>
  - Wikipedia, Betrothed numbers: <https://en.wikipedia.org/wiki/Betrothed_numbers>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and verifies the
  pairs (48, 75) and (140, 195). It does not settle the infinitude.
- **Definition:** Positive integers `m` and `n` are betrothed (quasi-amicable) when
  `σ(m) = σ(n) = m + n + 1`, where `σ` is the sum of all positive divisors.
  A betrothed number is a positive integer that is a member of some betrothed pair.
-/

/-- The sum of the positive divisors of `n`. -/
def sigma (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, d

/-- `(m, n)` is a betrothed pair. -/
def IsBetrothedPair (m n : ℕ) : Prop :=
  0 < m ∧ 0 < n ∧ sigma m = m + n + 1 ∧ sigma n = m + n + 1

/-- `m` is a betrothed number: it belongs to some betrothed pair. -/
def IsBetrothedNumber (m : ℕ) : Prop :=
  ∃ n : ℕ, IsBetrothedPair m n

/-- MATH-10318: there are infinitely many betrothed numbers. -/
def InfinitelyManyBetrothedNumbers : Prop :=
  {m : ℕ | IsBetrothedNumber m}.Infinite

theorem sigma_48 : sigma 48 = 124 := by decide

theorem sigma_75 : sigma 75 = 124 := by decide

/-- (48, 75) is a betrothed pair. -/
theorem betrothed_48_75 : IsBetrothedPair 48 75 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;> decide

/-- (140, 195) is a betrothed pair. -/
theorem betrothed_140_195 : IsBetrothedPair 140 195 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;> decide

theorem betrothedNumber_48 : IsBetrothedNumber 48 := ⟨75, betrothed_48_75⟩

theorem betrothedNumber_75 : IsBetrothedNumber 75 :=
  ⟨48, betrothed_48_75.2.1, betrothed_48_75.1, betrothed_48_75.2.2.2, betrothed_48_75.2.2.1⟩

/-- 1 is not betrothed: `σ(1) = 1 < 1 + n + 1`. -/
theorem not_betrothedNumber_one : ¬ IsBetrothedNumber 1 := by
  rintro ⟨n, -, hn, h1, -⟩
  have : sigma 1 = 1 := by decide
  omega
