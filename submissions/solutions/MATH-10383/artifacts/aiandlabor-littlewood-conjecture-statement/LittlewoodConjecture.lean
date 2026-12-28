import Mathlib

/-!
# Littlewood conjecture (MATH-10383)

Catalog statement: for any two real numbers α, β,
liminf_{n → ∞} n ‖nα‖ ‖nβ‖ = 0, where ‖x‖ is the distance from x to the nearest integer.

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Diophantine_approximation_and_transcendental_number_theory>
  - Wikipedia, Littlewood conjecture: <https://en.wikipedia.org/wiki/Littlewood_conjecture>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and checks values of the
  distance to the nearest integer. It does not settle the conjecture.
-/

/-- The distance from `x` to the nearest integer, `‖x‖ = min {x} (1 - {x})`. -/
noncomputable def distNearestInt (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

/-- MATH-10383: for all real `α`, `β`, `liminf_{n→∞} n ‖nα‖ ‖nβ‖ = 0`, with `n` a natural
number tending to infinity. -/
def LittlewoodConjecture : Prop :=
  ∀ α β : ℝ,
    Filter.liminf (fun n : ℕ => (n : ℝ) * distNearestInt (n * α) * distNearestInt (n * β))
      Filter.atTop = 0

theorem distNearestInt_int (k : ℤ) : distNearestInt (k : ℝ) = 0 := by
  simp [distNearestInt]

theorem distNearestInt_half : distNearestInt (1 / 2) = 1 / 2 := by
  have h : Int.fract (1 / 2 : ℝ) = 1 / 2 := by
    rw [Int.fract_eq_iff]
    exact ⟨by norm_num, by norm_num, 0, by norm_num⟩
  rw [distNearestInt, h]
  norm_num

theorem distNearestInt_neg_half : distNearestInt (-(1 / 2)) = 1 / 2 := by
  have h : Int.fract (-(1 / 2) : ℝ) = 1 / 2 := by
    rw [Int.fract_eq_iff]
    exact ⟨by norm_num, by norm_num, -1, by norm_num⟩
  rw [distNearestInt, h]
  norm_num

theorem distNearestInt_nonneg (x : ℝ) : 0 ≤ distNearestInt x :=
  le_min (Int.fract_nonneg x) (by linarith [Int.fract_lt_one x])
