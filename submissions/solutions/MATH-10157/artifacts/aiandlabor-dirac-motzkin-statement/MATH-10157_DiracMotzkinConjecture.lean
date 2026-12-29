import Mathlib

/-!
# Dirac–Motzkin Conjecture
Problem ID: MATH-10157
Source: https://en.wikipedia.org/wiki/Ordinary_line
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/

open Finset

/-- Collinearity of three points in ℝ × ℝ using the determinant condition. -/
def collinear (a b c : ℝ × ℝ) : Prop :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) = 0

/-- An ordinary line is a pair of distinct points in P such that no other point in P is collinear. -/
def isOrdinary (P : Finset (ℝ × ℝ)) (a b : ℝ × ℝ) : Prop :=
  a ∈ P ∧ b ∈ P ∧ a ≠ b ∧ ∀ c ∈ P, collinear a b c → (c = a ∨ c = b)

/-- The set of all ordinary lines in P, represented as unordered pairs {a, b}. -/
noncomputable def ordinaryLines (P : Finset (ℝ × ℝ)) : Finset ((ℝ × ℝ) × (ℝ × ℝ)) := by
  classical
  exact ((P ×ˢ P).filter (fun q => q.1.1 < q.2.1 ∨ (q.1.1 = q.2.1 ∧ q.1.2 < q.2.2))).filter
    (fun q => isOrdinary P q.1 q.2)

/-- The Dirac–Motzkin conjecture states that for non-collinear sets, there are at least n/2 ordinary lines. -/
noncomputable def DiracMotzkinConjecture : Prop :=
  ∀ P : Finset (ℝ × ℝ), (¬ ∃ a b : ℝ × ℝ, a ∈ P ∧ b ∈ P ∧ a ≠ b ∧ ∀ c ∈ P, collinear a b c) →
    (P.card : ℝ) / 2 ≤ (ordinaryLines P).card

/-- Collinearity is symmetric in the first two arguments. -/
theorem collinear_symm (a b c : ℝ × ℝ) : collinear a b c ↔ collinear b a c := by
  unfold collinear; ring_nf; constructor <;> intro h <;> linarith

/-- A set of two points is always collinear. -/
theorem two_points_collinear (a b : ℝ × ℝ) : ∀ c ∈ ({a, b} : Finset (ℝ × ℝ)), collinear a b c := by
  intro c hc; simp only [mem_insert, mem_singleton] at hc
  rcases hc with rfl | rfl
  · unfold collinear; ring
  · unfold collinear; ring

/-- A point is collinear with itself and any other point. -/
theorem collinear_self_left (a c : ℝ × ℝ) : collinear a a c := by
  unfold collinear; ring
