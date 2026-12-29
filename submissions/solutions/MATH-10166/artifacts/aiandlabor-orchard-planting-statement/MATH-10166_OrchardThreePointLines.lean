import Mathlib

/-!
# Orchard-planting problem
Problem ID: MATH-10166
Source: https://en.wikipedia.org/wiki/Orchard-planting_problem
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/

open Finset

/-- Collinearity condition for three points in ℝ × ℝ. -/
def AreCollinear (a b c : ℝ × ℝ) : Prop :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) = 0

/-- A triple of points is a 3-point line if they are collinear and no other point in P lies on the line. -/
def IsThreePointLine (P : Finset (ℝ × ℝ)) (t : Finset (ℝ × ℝ)) : Prop :=
  t.card = 3 ∧ t ⊆ P ∧ ∃ a b c, t = {a, b, c} ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
  AreCollinear a b c ∧ ∀ p ∈ P, AreCollinear a b p → p ∈ t

/-- The number of 3-point lines in a set P. -/
noncomputable def CountThreePointLines (P : Finset (ℝ × ℝ)) : ℕ :=
  haveI := Classical.decPred (IsThreePointLine P)
  (filter (IsThreePointLine P) (powersetCard 3 P)).card

/-- The Orchard-planting problem: find the maximum k for a given n. -/
def OrchardThreePointLines (n k : ℕ) : Prop :=
  (∃ P : Finset (ℝ × ℝ), P.card = n ∧ CountThreePointLines P = k) ∧
  (∀ P : Finset (ℝ × ℝ), P.card = n → CountThreePointLines P ≤ k)

/-- Fewer than 3 points cannot form a 3-point line. -/
theorem NoThreePointLineSmallSet (P : Finset (ℝ × ℝ)) (h : P.card < 3) :
    CountThreePointLines P = 0 := by
  unfold CountThreePointLines
  rw [Finset.powersetCard_eq_empty.mpr h]
  simp

/-- Collinearity is symmetric for any three points. -/
theorem AreCollinearSymmetric (a b c : ℝ × ℝ) :
    AreCollinear a b c ↔ AreCollinear b a c := by
  unfold AreCollinear
  ring_nf
  constructor <;> intro h <;> linarith [h]
