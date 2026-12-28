import Mathlib

/-!
# Does every positive integer generate a juggler sequence terminating at 1? (MATH-10101)

Catalog statement: Does every positive integer generate a juggler sequence terminating at 1?

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Dynamical_systems>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and checks the sequence
  starting at 3. It does not settle the question.
- **Definition:** The juggler sequence starts with `a₀ = n > 0`. If `aₖ` is even,
  `aₖ₊₁ = ⌊√aₖ⌋`; if `aₖ` is odd, `aₖ₊₁ = ⌊aₖ^(3/2)⌋ = ⌊√(aₖ³)⌋`.
-/

/-- The next term of the juggler sequence. -/
def jugglerStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then Nat.sqrt n else Nat.sqrt (n ^ 3)

/-- The `k`-th term of the juggler sequence starting at `n`. -/
def jugglerIter (n k : ℕ) : ℕ :=
  jugglerStep^[k] n

/-- The juggler sequence starting at `n` reaches 1. -/
def ReachesOne (n : ℕ) : Prop :=
  ∃ k : ℕ, jugglerIter n k = 1

/-- MATH-10101: every positive integer generates a juggler sequence terminating at 1. -/
def AllJugglerSequencesTerminate : Prop :=
  ∀ n : ℕ, 0 < n → ReachesOne n

theorem juggler_step_3 : jugglerStep 3 = 5 := by
  have h : Nat.sqrt (3 ^ 3) = 5 := (Nat.eq_sqrt.2 (by norm_num)).symm
  rw [jugglerStep, ite_eq_right (by decide), h]

theorem juggler_step_5 : jugglerStep 5 = 11 := by
  have h : Nat.sqrt (5 ^ 3) = 11 := (Nat.eq_sqrt.2 (by norm_num)).symm
  rw [jugglerStep, ite_eq_right (by decide), h]

theorem juggler_step_11 : jugglerStep 11 = 36 := by
  have h : Nat.sqrt (11 ^ 3) = 36 := (Nat.eq_sqrt.2 (by norm_num)).symm
  rw [jugglerStep, ite_eq_right (by decide), h]

theorem juggler_step_36 : jugglerStep 36 = 6 := by
  have h : Nat.sqrt 36 = 6 := (Nat.eq_sqrt.2 (by norm_num)).symm
  rw [jugglerStep, ite_eq_left (by decide), h]

theorem juggler_step_6 : jugglerStep 6 = 2 := by
  have h : Nat.sqrt 6 = 2 := (Nat.eq_sqrt.2 (by norm_num)).symm
  rw [jugglerStep, ite_eq_left (by decide), h]

theorem juggler_step_2 : jugglerStep 2 = 1 := by
  have h : Nat.sqrt 2 = 1 := (Nat.eq_sqrt.2 (by norm_num)).symm
  rw [jugglerStep, ite_eq_left (by decide), h]

/-- The sequence starting at 3 is 3, 5, 11, 36, 6, 2, 1, so it reaches 1. -/
theorem reachesOne_three : ReachesOne 3 := by
  refine ⟨6, ?_⟩
  simp only [jugglerIter, Function.iterate_succ_apply', Function.iterate_zero_apply,
    juggler_step_3, juggler_step_5, juggler_step_11, juggler_step_36, juggler_step_6,
    juggler_step_2]

theorem reachesOne_one : ReachesOne 1 := ⟨0, rfl⟩

theorem reachesOne_two : ReachesOne 2 := by
  refine ⟨1, ?_⟩
  simpa [jugglerIter] using juggler_step_2
