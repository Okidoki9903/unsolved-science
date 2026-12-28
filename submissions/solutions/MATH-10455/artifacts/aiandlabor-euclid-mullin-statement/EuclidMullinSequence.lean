import Mathlib

/-!
# Does every prime number appear in the Euclid–Mullin sequence? (MATH-10455)

Catalog statement: Does every prime number appear in the Euclid–Mullin sequence?

- **Sources:**
  - Wikipedia — List of unsolved problems in mathematics: <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Prime_numbers>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and proves small
  auxiliary facts. It does not settle the question.
-/

/-- State after generating a term: the current term and the product of all terms so far. -/
def euclidMullinState : ℕ → ℕ × ℕ
  | 0 => (2, 2)
  | n + 1 =>
    let s := euclidMullinState n
    let p := Nat.minFac (1 + s.2)
    (p, s.2 * p)

/-- The first Euclid–Mullin sequence, indexed from zero. -/
def euclidMullin (n : ℕ) : ℕ := (euclidMullinState n).1

/-- MATH-10455: does every prime appear in the Euclid–Mullin sequence? -/
def EveryPrimeInEuclidMullin : Prop :=
  ∀ p : ℕ, Nat.Prime p → ∃ n : ℕ, euclidMullin n = p

theorem euclidMullin_zero : euclidMullin 0 = 2 := rfl

theorem euclidMullin_one : euclidMullin 1 = 3 := by
  decide +kernel

theorem euclidMullin_two : euclidMullin 2 = 7 := by
  decide +kernel

theorem euclidMullin_three : euclidMullin 3 = 43 := by
  decide +kernel
