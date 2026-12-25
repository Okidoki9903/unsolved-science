import Mathlib

/-!
# Magic Square of Squares (MATH-10305)

Formalization of the question: is there a `3 × 3` magic square composed of distinct perfect
squares?

- **Sources:**
  - Wikipedia, Magic square: <https://en.wikipedia.org/wiki/Magic_square#Magic_square_of_squares>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file defines a `3 × 3` magic square (requiring all 3 rows, all 3
  columns, and both main diagonals to share a common magic sum `S`), distinctness of all 9
  entries, and perfect-square entries, and states `ExistsMagicSquareOfSquares` (positive squares)
  and `ExistsNonnegMagicSquareOfSquares` (allowing `0 = 0^2`). It proves that for any `3 × 3`
  magic square the magic sum equals `3 * M 1 1`, checks that the classical Lo Shu square is a
  `3 × 3` magic square with distinct entries (magic sum 15) but not all squares, and checks that
  the all-ones matrix is a magic square of squares that fails distinctness. It does not settle
  `ExistsMagicSquareOfSquares`.
-/

/-- A `3 × 3` matrix `M : Fin 3 → Fin 3 → ℕ` is a magic square with magic sum `S` if every row,
every column, and both main diagonals sum to `S`. -/
def IsMagicSquare3x3WithSum (M : Fin 3 → Fin 3 → ℕ) (S : ℕ) : Prop :=
  (∀ i : Fin 3, M i 0 + M i 1 + M i 2 = S) ∧
  (∀ j : Fin 3, M 0 j + M 1 j + M 2 j = S) ∧
  M 0 0 + M 1 1 + M 2 2 = S ∧
  M 0 2 + M 1 1 + M 2 0 = S

/-- `M` is a `3 × 3` magic square if it has some magic sum `S`. -/
def IsMagicSquare3x3 (M : Fin 3 → Fin 3 → ℕ) : Prop :=
  ∃ S : ℕ, IsMagicSquare3x3WithSum M S

/-- All 9 entries of `M` are pairwise distinct. -/
def HasDistinctEntries3x3 (M : Fin 3 → Fin 3 → ℕ) : Prop :=
  Function.Injective (Function.uncurry M)

/-- Every entry of `M` is a positive perfect square `k ^ 2` with `0 < k`. -/
def HasPositiveSquareEntries3x3 (M : Fin 3 → Fin 3 → ℕ) : Prop :=
  ∀ i j : Fin 3, ∃ k : ℕ, 0 < k ∧ M i j = k ^ 2

/-- Every entry of `M` is a nonnegative perfect square `k ^ 2`. -/
def HasNonnegSquareEntries3x3 (M : Fin 3 → Fin 3 → ℕ) : Prop :=
  ∀ i j : Fin 3, ∃ k : ℕ, M i j = k ^ 2

/-- The catalog question (MATH-10305), positive-square convention: does there exist a `3 × 3`
magic square of 9 distinct positive perfect squares? -/
def ExistsMagicSquareOfSquares : Prop :=
  ∃ M : Fin 3 → Fin 3 → ℕ,
    IsMagicSquare3x3 M ∧ HasDistinctEntries3x3 M ∧ HasPositiveSquareEntries3x3 M

/-- Variant allowing `0 = 0^2` as an entry. -/
def ExistsNonnegMagicSquareOfSquares : Prop :=
  ∃ M : Fin 3 → Fin 3 → ℕ,
    IsMagicSquare3x3 M ∧ HasDistinctEntries3x3 M ∧ HasNonnegSquareEntries3x3 M

/-- In any `3 × 3` magic square with magic sum `S`, the magic sum is three times the center
entry: `S = 3 * M 1 1`. -/
theorem magic_sum_eq_three_mul_center {M : Fin 3 → Fin 3 → ℕ} {S : ℕ}
    (h : IsMagicSquare3x3WithSum M S) : S = 3 * M 1 1 := by
  rcases h with ⟨hrow, hcol, hdiag1, hdiag2⟩
  have hr0 := hrow 0
  have hr1 := hrow 1
  have hr2 := hrow 2
  have hc1 := hcol 1
  omega

/-- Every positive-square solution is also a nonnegative-square solution. -/
theorem existsMagicSquareOfSquares_imp_nonneg :
    ExistsMagicSquareOfSquares → ExistsNonnegMagicSquareOfSquares := by
  rintro ⟨M, hm, hd, hp⟩
  refine ⟨M, hm, hd, fun i j => ?_⟩
  obtain ⟨k, -, hk⟩ := hp i j
  exact ⟨k, hk⟩

/-! ### Small checks -/

/-- The classical Lo Shu magic square. -/
def loShu : Fin 3 → Fin 3 → ℕ
  | 0, 0 => 8 | 0, 1 => 1 | 0, 2 => 6
  | 1, 0 => 3 | 1, 1 => 5 | 1, 2 => 7
  | 2, 0 => 4 | 2, 1 => 9 | 2, 2 => 2

theorem loShu_isMagic : IsMagicSquare3x3WithSum loShu 15 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro j; fin_cases j <;> decide
  · decide
  · decide

theorem loShu_distinct : HasDistinctEntries3x3 loShu := by
  intro ⟨i1, j1⟩ ⟨i2, j2⟩ h
  fin_cases i1 <;> fin_cases j1 <;> fin_cases i2 <;> fin_cases j2 <;> simp_all [loShu]

theorem loShu_not_all_squares : ¬ HasNonnegSquareEntries3x3 loShu := by
  intro h
  obtain ⟨k, hk⟩ := h 0 0
  have h8 : 8 = k ^ 2 := hk
  have hk3 : k < 3 := by nlinarith
  interval_cases k <;> omega

/-- The constant all-ones `3 × 3` matrix is a magic square of positive squares, showing why the
distinctness condition is essential. -/
theorem ones_magic_and_squares_not_distinct :
    IsMagicSquare3x3 (fun _ _ : Fin 3 => 1) ∧
    HasPositiveSquareEntries3x3 (fun _ _ : Fin 3 => 1) ∧
    ¬ HasDistinctEntries3x3 (fun _ _ : Fin 3 => 1) := by
  refine ⟨⟨3, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro _; rfl
  · intro _; rfl
  · rfl
  · rfl
  · intro _ _; exact ⟨1, by norm_num, by norm_num⟩
  · intro h
    have heq : ((0 : Fin 3), (0 : Fin 3)) = ((0 : Fin 3), (1 : Fin 3)) := h rfl
    exact absurd (congrArg Prod.snd heq) (by decide)
