import Mathlib

/-!
# Lander–Parkin–Selfridge Conjecture (MATH-10330)

Formalization of the Lander, Parkin, and Selfridge conjecture: if the sum of `m` positive
`k`-th powers equals a different sum of `n` positive `k`-th powers, then `m + n ≥ k`.

- **Sources:**
  - Wikipedia, Lander, Parkin, and Selfridge conjecture:
    <https://en.wikipedia.org/wiki/Lander,_Parkin,_and_Selfridge_conjecture>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open conjecture. This file records the statement, proves that a common term on
  both sides is excluded by the distinctness hypothesis, and checks Euler's identity
  `59 ^ 4 + 158 ^ 4 = 133 ^ 4 + 134 ^ 4`, which has `m + n = 4 = k`, and the equality
  `3 ^ 3 + 4 ^ 3 + 5 ^ 3 = 6 ^ 3`. It does not prove `LanderParkinSelfridge`.
- **Definition:** The two sides are sequences of positive natural numbers, and no value on the
  left equals a value on the right. Repetitions within one side are allowed. The numbers of
  terms are positive.
-/

/-- The Lander–Parkin–Selfridge conjecture (MATH-10330). -/
def LanderParkinSelfridge : Prop :=
  ∀ (k n m : ℕ) (x : Fin n → ℕ) (y : Fin m → ℕ),
    0 < n → 0 < m →
    (∀ i, 0 < x i) → (∀ j, 0 < y j) →
    (∀ i j, x i ≠ y j) →
    ∑ i, x i ^ k = ∑ j, y j ^ k →
    k ≤ n + m

/-- If some term occurs on both sides, the distinctness hypothesis fails. -/
theorem not_distinct_of_common_term {n m : ℕ} (x : Fin n → ℕ) (y : Fin m → ℕ)
    (i : Fin n) (j : Fin m) (h : x i = y j) :
    ¬ ∀ i j, x i ≠ y j := by
  intro hd
  exact hd i j h

/-- A counterexample would be an equality of positive powers with no common term and with
fewer than `k` terms in total. -/
theorem not_landerParkinSelfridge_iff :
    ¬ LanderParkinSelfridge ↔
      ∃ (k n m : ℕ) (x : Fin n → ℕ) (y : Fin m → ℕ),
        0 < n ∧ 0 < m ∧ (∀ i, 0 < x i) ∧ (∀ j, 0 < y j) ∧
          (∀ i j, x i ≠ y j) ∧ ∑ i, x i ^ k = ∑ j, y j ^ k ∧ n + m < k := by
  constructor
  · intro h
    simp only [LanderParkinSelfridge, not_forall] at h
    obtain ⟨k, n, m, x, y, hn, hm, hx, hy, hd, hs, hk⟩ := h
    exact ⟨k, n, m, x, y, hn, hm, hx, hy, hd, hs, Nat.lt_of_not_ge hk⟩
  · rintro ⟨k, n, m, x, y, hn, hm, hx, hy, hd, hs, hk⟩ hLPS
    exact (not_le_of_gt hk) (hLPS k n m x y hn hm hx hy hd hs)

/-! ### Known equalities that meet the bound -/

/-- Euler's sum of powers: `59 ^ 4 + 158 ^ 4 = 133 ^ 4 + 134 ^ 4`. -/
theorem euler_fourth_powers : 59 ^ 4 + 158 ^ 4 = 133 ^ 4 + 134 ^ 4 := by
  norm_num

/-- The fourth-power identity uses four terms, matching `m + n = k`. -/
theorem euler_fourth_powers_term_count : 2 + 2 = 4 := rfl

/-- `3 ^ 3 + 4 ^ 3 + 5 ^ 3 = 6 ^ 3`. -/
theorem cubes_three_four_five : 3 ^ 3 + 4 ^ 3 + 5 ^ 3 = 6 ^ 3 := by
  norm_num
