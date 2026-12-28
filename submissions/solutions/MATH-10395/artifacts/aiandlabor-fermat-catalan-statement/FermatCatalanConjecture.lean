import Mathlib

/-!
# Fermat–Catalan conjecture (MATH-10395)

Catalog statement: there are finitely many distinct solutions (a^m, b^n, c^k) to the equation
a^m + b^n = c^k with a, b, c being positive coprime integers and m, n, k being positive
integers satisfying 1/m + 1/n + 1/k < 1. (The catalog text cuts off the inequality "< 1";
the Wikipedia article states 1/m + 1/n + 1/k < 1 and counts distinct triples of values
(a^m, b^n, c^k).)

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Diophantine_equations>
  - Wikipedia, Fermat–Catalan conjecture:
    <https://en.wikipedia.org/wiki/Fermat%E2%80%93Catalan_conjecture>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and checks two known solutions.
  It does not settle the conjecture.
- **Definition:** "Positive coprime integers" is read as a triple with gcd(a, b, c) = 1.
-/

/-- `a^m + b^n = c^k` with `a, b, c > 0`, `gcd(a, b, c) = 1`, `m, n, k > 0` and
`1/m + 1/n + 1/k < 1`. -/
def IsFermatCatalanSolution (a b c m n k : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < m ∧ 0 < n ∧ 0 < k ∧
  Nat.gcd a (Nat.gcd b c) = 1 ∧
  a ^ m + b ^ n = c ^ k ∧
  (1 : ℚ) / m + 1 / n + 1 / k < 1

/-- The set of distinct triples of values `(a^m, b^n, c^k)` arising from solutions. -/
def fermatCatalanTriples : Set (ℕ × ℕ × ℕ) :=
  {t | ∃ a b c m n k : ℕ, IsFermatCatalanSolution a b c m n k ∧ t = (a ^ m, b ^ n, c ^ k)}

/-- MATH-10395: there are only finitely many distinct triples `(a^m, b^n, c^k)`. -/
def FermatCatalanConjecture : Prop :=
  fermatCatalanTriples.Finite

/-- `2^5 + 7^2 = 3^4`. -/
theorem solution_two_seven_three : IsFermatCatalanSolution 2 7 3 5 2 4 := by
  unfold IsFermatCatalanSolution
  norm_num

/-- `7^3 + 13^2 = 2^9`. -/
theorem solution_seven_thirteen_two : IsFermatCatalanSolution 7 13 2 3 2 9 := by
  unfold IsFermatCatalanSolution
  norm_num

/-- `1^7 + 2^3 = 3^2`; here `1/7 + 1/3 + 1/2 < 1`. -/
theorem solution_one_two_three : IsFermatCatalanSolution 1 2 3 7 3 2 := by
  unfold IsFermatCatalanSolution
  norm_num

theorem triple_32_49_81_mem : ((32, 49, 81) : ℕ × ℕ × ℕ) ∈ fermatCatalanTriples :=
  ⟨2, 7, 3, 5, 2, 4, solution_two_seven_three, by norm_num⟩
