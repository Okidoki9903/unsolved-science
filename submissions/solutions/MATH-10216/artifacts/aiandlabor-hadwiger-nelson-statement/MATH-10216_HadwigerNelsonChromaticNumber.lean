import Mathlib

/-!
# Hadwiger–Nelson Problem
Problem ID: MATH-10216
Source: https://en.wikipedia.org/wiki/Hadwiger%E2%80%93Nelson_problem
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/

/-- The unit-distance graph on the Euclidean plane. -/
def HadwigerNelsonAdjacent (p q : ℝ × ℝ) : Prop :=
  (p.1 - q.1)^2 + (p.2 - q.2)^2 = 1 ∧ p ≠ q

/-- A coloring of the plane with k colors. -/
def IsValidColoring (k : ℕ) (c : ℝ × ℝ → Fin k) : Prop :=
  ∀ p q, HadwigerNelsonAdjacent p q → c p ≠ c q

/-- The Hadwiger–Nelson problem asks for the chromatic number χ(ℝ²).
This definition asserts that k is the smallest number of colors required. -/
noncomputable def HadwigerNelsonChromaticNumber (k : ℕ) : Prop :=
  (∃ c : ℝ × ℝ → Fin k, IsValidColoring k c) ∧
  (∀ m : ℕ, (∃ c : ℝ × ℝ → Fin m, IsValidColoring m c) → k ≤ m)

/-- A valid coloring remains valid when its colors are included in a larger palette. -/
theorem HadwigerNelsonMonotonicity (k : ℕ) (c : ℝ × ℝ → Fin k)
    (hc : IsValidColoring k c) :
    ∃ c' : ℝ × ℝ → Fin (k + 1), IsValidColoring (k + 1) c' := by
  refine ⟨fun p => (c p).castLE (Nat.le_succ k), ?_⟩
  intro p q h heq
  exact hc p q h (Fin.castLE_injective _ heq)

/-- The unit-distance graph of the plane is not 1-colorable. -/
theorem HadwigerNelsonNotOneColorable : ¬ ∃ c : ℝ × ℝ → Fin 1, IsValidColoring 1 c := by
  rintro ⟨c, hc⟩
  have h_adj : HadwigerNelsonAdjacent (0, 0) (1, 0) := by
    norm_num [HadwigerNelsonAdjacent]
  exact hc (0, 0) (1, 0) h_adj (Subsingleton.elim _ _)
