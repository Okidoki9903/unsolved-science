import Mathlib

/-!
# Newman's conjecture (MATH-10307)

Catalog statement: the partition function satisfies any arbitrary congruence infinitely often.

- **Sources:**
  - Wikipedia — List of unsolved problems in mathematics: <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#General>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and proves small
  auxiliary facts. It does not settle the question.
-/

/-- The number of integer partitions of n. -/
def partitionCount (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- MATH-10307: every residue class modulo every positive m occurs infinitely often
as a value of the partition function. -/
def NewmansConjecture : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ r : ℕ, r < m →
    Set.Infinite {n : ℕ | partitionCount n ≡ r [MOD m]}

theorem partitionCount_zero : partitionCount 0 = 1 := by
  decide +kernel

theorem partitionCount_one : partitionCount 1 = 1 := by
  decide +kernel

theorem partitionCount_pos (n : ℕ) : 0 < partitionCount n := by
  exact Fintype.card_pos_iff.mpr ⟨Nat.Partition.indiscrete n⟩
