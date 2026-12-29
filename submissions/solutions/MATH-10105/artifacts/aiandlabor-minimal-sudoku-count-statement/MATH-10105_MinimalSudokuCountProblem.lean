import Mathlib

/-!
# Counting minimal Sudoku puzzles
Problem ID: MATH-10105
Source: https://en.wikipedia.org/wiki/Mathematics_of_Sudoku
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/

/-- Sudoku grid coordinates. -/
abbrev SudokuCell := Fin 9 × Fin 9

/-- A Sudoku puzzle is a partial assignment of values to cells. -/
abbrev SudokuPuzzle := SudokuCell → Option (Fin 9)

/-- A full grid is a solution if no two cells in the same row, column, or block share a value. -/
def IsSudokuSolution (g : SudokuCell → Fin 9) : Prop :=
  ∀ c1 c2, c1 ≠ c2 → (c1.1 = c2.1 ∨ c1.2 = c2.2 ∨ (c1.1.val / 3 = c2.1.val / 3 ∧ c1.2.val / 3 = c2.2.val / 3)) → g c1 ≠ g c2

/-- A grid solves a puzzle if it matches all provided clues. -/
def SudokuSolves (p : SudokuPuzzle) (g : SudokuCell → Fin 9) : Prop :=
  ∀ c v, p c = some v → g c = v

/-- A puzzle is proper if it has exactly one solution. -/
def IsSudokuProper (p : SudokuPuzzle) : Prop :=
  ∃! g, IsSudokuSolution g ∧ SudokuSolves p g

/-- A puzzle is minimal if it is proper and removing any clue makes it not proper. -/
def IsSudokuMinimal (p : SudokuPuzzle) : Prop :=
  IsSudokuProper p ∧ ∀ c, p c ≠ none → ¬ IsSudokuProper (Function.update p c none)

/-- The count of minimal Sudoku puzzles. This counts labelled grids without symmetry quotienting. -/
noncomputable def MinimalSudokuCountProblem (N : ℕ) : Prop :=
  N = Nat.card {p : SudokuPuzzle // IsSudokuMinimal p}

/-- A minimal Sudoku puzzle has exactly one solution. -/
theorem minimalSudoku_isProper {p : SudokuPuzzle} (h : IsSudokuMinimal p) : IsSudokuProper p :=
  h.1

/-- Removing a clue preserves every solution of a Sudoku puzzle. -/
theorem sudokuSolves_remove {p : SudokuPuzzle} {g : SudokuCell → Fin 9} {c : SudokuCell}
    (h : SudokuSolves p g) : SudokuSolves (Function.update p c none) g := by
  intro d v hd
  by_cases hdc : d = c
  · subst hdc
    simp at hd
  · rw [Function.update_of_ne hdc] at hd
    exact h d v hd
