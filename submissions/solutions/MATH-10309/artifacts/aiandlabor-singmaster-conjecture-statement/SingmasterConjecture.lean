import Mathlib

/-!
# Singmaster's Conjecture (MATH-10309)

Formalization of Singmaster's conjecture: is there a finite upper bound on the multiplicities of
entries greater than `1` in Pascal's triangle?

- **Sources:**
  - Wikipedia, Singmaster's conjecture: <https://en.wikipedia.org/wiki/Singmaster%27s_conjecture>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file defines the set of Pascal's triangle occurrences
  `{(n, k) | k ≤ n ∧ n.choose k = a}`, proves that for `a ≥ 2` every occurrence satisfies
  `n ≤ a` (hence the occurrence set is finite and agrees with a computable `Finset` filter on
  `[0, a] × [0, a]`), defines `pascalMultiplicity a` and `SingmasterConjecture`, proves that
  `a = 1` has infinitely many occurrences (showing why `2 ≤ a` is essential), and computes
  `pascalMultiplicity 2 = 1`, `pascalMultiplicity 6 = 3`, and `pascalMultiplicity 10 = 4`.
  It does not settle `SingmasterConjecture`.
-/

/-- The set of positions `(n, k)` in Pascal's triangle (`k ≤ n`) where `n.choose k = a`. -/
def pascalOccurrences (a : ℕ) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ | p.2 ≤ p.1 ∧ Nat.choose p.1 p.2 = a}

/-- Computable finite set of positions `(n, k)` with `n ≤ a`, `k ≤ n`, and `n.choose k = a`. -/
def pascalOccurrencesFinset (a : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (a + 1) ×ˢ Finset.range (a + 1)).filter
    (fun p => p.2 ≤ p.1 ∧ Nat.choose p.1 p.2 = a)

/-- The multiplicity `N(a)` of `a` in Pascal's triangle (valid for all `a ≥ 2`). -/
def pascalMultiplicity (a : ℕ) : ℕ :=
  (pascalOccurrencesFinset a).card

/-- Singmaster's conjecture (MATH-10309): there is a finite upper bound `C` on the multiplicity
of every integer `a ≥ 2` in Pascal's triangle. -/
def SingmasterConjecture : Prop :=
  ∃ C : ℕ, ∀ a : ℕ, 2 ≤ a → pascalMultiplicity a ≤ C

/-- For `1 ≤ k < n`, `n ≤ Nat.choose n k`. -/
theorem le_choose_of_pos_of_lt : ∀ n k : ℕ, 1 ≤ k → k < n → n ≤ Nat.choose n k
  | 0, _, _, hlt => by omega
  | m + 1, k, hk1, hlt => by
    cases k with
    | zero => omega
    | succ j =>
      by_cases hj0 : j = 0
      · subst hj0; simp
      · by_cases hjm : j + 1 = m
        · rw [← Nat.choose_symm (by omega : j + 1 ≤ m + 1)]
          have hsub : m + 1 - (j + 1) = 1 := by omega
          rw [hsub, Nat.choose_one_right]
        · rw [Nat.choose_succ_succ]
          have ih := le_choose_of_pos_of_lt m j (by omega) (by omega)
          have hpos : 0 < Nat.choose m j.succ := Nat.choose_pos (by omega)
          omega

/-- For `a ≥ 2`, any occurrence `n.choose k = a` with `k ≤ n` satisfies `n ≤ a`. -/
theorem pascalOccurrences_row_le {a n k : ℕ} (ha : 2 ≤ a) (hk : k ≤ n)
    (hchoose : Nat.choose n k = a) : n ≤ a := by
  by_cases hk0 : k = 0
  · subst hk0; simp at hchoose; omega
  · by_cases hkn : k = n
    · subst hkn; simp at hchoose; omega
    · have := le_choose_of_pos_of_lt n k (by omega) (by omega)
      omega

/-- For `a ≥ 2`, the set `pascalOccurrences a` coincides with the finset
`pascalOccurrencesFinset a`. -/
theorem pascalOccurrences_eq_finset {a : ℕ} (ha : 2 ≤ a) :
    pascalOccurrences a = (pascalOccurrencesFinset a : Set (ℕ × ℕ)) := by
  ext ⟨n, k⟩
  simp only [pascalOccurrences, Set.mem_ofPred_eq, pascalOccurrencesFinset,
    Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨hkn, hch⟩
    have hna : n ≤ a := pascalOccurrences_row_le ha hkn hch
    exact ⟨⟨by omega, by omega⟩, hkn, hch⟩
  · rintro ⟨-, hkn, hch⟩
    exact ⟨hkn, hch⟩

/-- For `a ≥ 2`, `pascalOccurrences a` is finite. -/
theorem pascalOccurrences_finite {a : ℕ} (ha : 2 ≤ a) : (pascalOccurrences a).Finite := by
  rw [pascalOccurrences_eq_finset ha]
  exact (pascalOccurrencesFinset a).finite_toSet

/-- Without `2 ≤ a`, the entry `1` occurs infinitely often in Pascal's triangle. -/
theorem pascalOccurrences_one_infinite : (pascalOccurrences 1).Infinite := by
  apply Set.Infinite.mono (s := Set.range (fun n : ℕ => (n, 0)))
  · rintro _ ⟨n, rfl⟩
    exact ⟨Nat.zero_le n, Nat.choose_zero_right n⟩
  · exact Set.infinite_range_of_injective (fun a b h => congrArg Prod.fst h)

/-! ### Small checks -/

theorem pascalMultiplicity_2 : pascalMultiplicity 2 = 1 := by decide
theorem pascalMultiplicity_6 : pascalMultiplicity 6 = 3 := by decide
theorem pascalMultiplicity_10 : pascalMultiplicity 10 = 4 := by decide
