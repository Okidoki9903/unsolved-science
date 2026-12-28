import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Tactic.NormNum.Prime

/-!
# Erdős–Mollin–Walsh Conjecture (MATH-10410)

Formalization of the open question whether there exist three consecutive powerful numbers.
A number is powerful if for every prime p dividing n, p^2 also divides n.

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Prime_numbers>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and checks that
  the first few integers are not three consecutive powerful numbers.
-/

/-- A natural number `n` is powerful if for every prime `p` dividing `n`, `p^2` divides `n`. -/
def IsPowerful (n : ℕ) : Prop :=
  n > 0 ∧ ∀ p : ℕ, p.Prime → (p ∣ n → p^2 ∣ n)

/-- The Erdős–Mollin–Walsh conjecture: there are no three consecutive powerful integers. -/
def ErdősMollinWalshConjecture : Prop :=
  ¬ ∃ n : ℕ, n > 0 ∧ IsPowerful n ∧ IsPowerful (n + 1) ∧ IsPowerful (n + 2)

theorem isPowerful_one : IsPowerful 1 := by
  constructor
  · norm_num
  · intro p hp h
    exact False.elim (Nat.not_prime_one (Nat.dvd_one.mp h ▸ hp))

theorem isPowerful_four : IsPowerful 4 := by
  constructor
  · norm_num
  · intro p hp h
    have hle : p ≤ 4 := Nat.le_of_dvd (by norm_num) h
    have hp0 : p ≠ 0 := fun h0 => absurd (h0 ▸ h) (by norm_num)
    have hp1 : p ≠ 1 := fun h1 => Nat.not_prime_one (h1 ▸ hp)
    have hp3 : p ≠ 3 := fun h3 => absurd (h3 ▸ h) (by norm_num)
    have hp4 : p ≠ 4 := fun h4 => absurd (h4 ▸ hp) (by norm_num)
    have : p = 2 := by omega
    rw [this]
    norm_num

theorem isPowerful_eight : IsPowerful 8 := by
  constructor
  · norm_num
  · intro p hp h
    have hle : p ≤ 8 := Nat.le_of_dvd (by norm_num) h
    have hp0 : p ≠ 0 := fun h0 => absurd (h0 ▸ h) (by norm_num)
    have hp1 : p ≠ 1 := fun h1 => Nat.not_prime_one (h1 ▸ hp)
    have hp3 : p ≠ 3 := fun h3 => absurd (h3 ▸ h) (by norm_num)
    have hp4 : p ≠ 4 := fun h4 => absurd (h4 ▸ hp) (by norm_num)
    have hp5 : p ≠ 5 := fun h5 => absurd (h5 ▸ h) (by norm_num)
    have hp6 : p ≠ 6 := fun h6 => absurd (h6 ▸ h) (by norm_num)
    have hp7 : p ≠ 7 := fun h7 => absurd (h7 ▸ h) (by norm_num)
    have hp8 : p ≠ 8 := fun h8 => absurd (h8 ▸ hp) (by norm_num)
    have : p = 2 := by omega
    rw [this]
    norm_num

theorem isPowerful_nine : IsPowerful 9 := by
  constructor
  · norm_num
  · intro p hp h
    have hle : p ≤ 9 := Nat.le_of_dvd (by norm_num) h
    have hp0 : p ≠ 0 := fun h0 => absurd (h0 ▸ h) (by norm_num)
    have hp1 : p ≠ 1 := fun h1 => Nat.not_prime_one (h1 ▸ hp)
    have hp2 : p ≠ 2 := fun h2 => absurd (h2 ▸ h) (by norm_num)
    have hp4 : p ≠ 4 := fun h4 => absurd (h4 ▸ hp) (by norm_num)
    have hp5 : p ≠ 5 := fun h5 => absurd (h5 ▸ h) (by norm_num)
    have hp6 : p ≠ 6 := fun h6 => absurd (h6 ▸ h) (by norm_num)
    have hp7 : p ≠ 7 := fun h7 => absurd (h7 ▸ h) (by norm_num)
    have hp8 : p ≠ 8 := fun h8 => absurd (h8 ▸ h) (by norm_num)
    have hp9 : p ≠ 9 := fun h9 => absurd (h9 ▸ hp) (by norm_num)
    have : p = 3 := by omega
    rw [this]
    norm_num

theorem not_isPowerful_two : ¬ IsPowerful 2 := by
  intro h
  rcases h with ⟨_, hp⟩
  specialize hp 2 (by norm_num) (by norm_num)
  norm_num at hp

theorem not_isPowerful_three : ¬ IsPowerful 3 := by
  intro h
  rcases h with ⟨_, hp⟩
  specialize hp 3 (by norm_num) (by norm_num)
  norm_num at hp

theorem not_isPowerful_five : ¬ IsPowerful 5 := by
  intro h
  rcases h with ⟨_, hp⟩
  specialize hp 5 (by norm_num) (by norm_num)
  norm_num at hp

theorem not_isPowerful_six : ¬ IsPowerful 6 := by
  intro h
  rcases h with ⟨_, hp⟩
  specialize hp 2 (by norm_num) (by norm_num)
  norm_num at hp

theorem not_isPowerful_seven : ¬ IsPowerful 7 := by
  intro h
  rcases h with ⟨_, hp⟩
  specialize hp 7 (by norm_num) (by norm_num)
  norm_num at hp

/-- Verify that (1, 2, 3) are not three consecutive powerful numbers. -/
theorem not_three_consecutive_1_2_3 : ¬ (IsPowerful 1 ∧ IsPowerful 2 ∧ IsPowerful 3) := by
  intro h
  rcases h with ⟨_, h2, _⟩
  exact not_isPowerful_two h2

/-- Verify that (7, 8, 9) are not three consecutive powerful numbers. -/
theorem not_three_consecutive_7_8_9 : ¬ (IsPowerful 7 ∧ IsPowerful 8 ∧ IsPowerful 9) := by
  intro h
  rcases h with ⟨h7, _, _⟩
  exact not_isPowerful_seven h7
