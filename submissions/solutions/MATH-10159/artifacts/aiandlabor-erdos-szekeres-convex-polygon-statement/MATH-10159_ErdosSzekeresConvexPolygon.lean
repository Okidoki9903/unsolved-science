import Mathlib

/-!
# Happy ending problem (MATH-10159)

Source: https://en.wikipedia.org/wiki/Happy_ending_problem  
Author: AIandLabor  
Status: This is an open question; this file records the statement and does not settle it.
-/

open Set Finset

/-- Collinearity test for three points in the plane `ℝ × ℝ`. -/
def collinear (a b c : ℝ × ℝ) : Prop :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) = 0

/-- A finite set of points is in *general position* if no three distinct points are collinear. -/
def general_position (S : Finset (ℝ × ℝ)) : Prop :=
  ∀ {a b c},
    a ∈ S → b ∈ S → c ∈ S →
    a ≠ b → b ≠ c → a ≠ c →
    ¬ collinear a b c

/-- A finite set of points is in *convex position* if each point lies outside the convex hull of the others. -/
def convex_position (T : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ T,
    p ∉ convexHull ℝ ((T.erase p : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))

/-- The Erdős–Szekeres conjecture (happy ending problem).  
For `n ≥ 3` it asserts both the existence of a convex `n`‑gon in any sufficiently large
general‑position set and the optimality of the bound `2^(n-2)+1`. -/
def ErdosSzekeresConvexPolygon : Prop :=
  ∀ n : ℕ, n ≥ 3 →
  ((∀ S : Finset (ℝ × ℝ),
        S.card ≥ 2 ^ (n - 2) + 1 →
        general_position S →
        ∃ T ⊆ S, T.card = n ∧ convex_position T) ∧
   (∃ S : Finset (ℝ × ℝ),
        S.card = 2 ^ (n - 2) ∧
        general_position S ∧
        ∀ T ⊆ S, T.card = n → ¬ convex_position T))

/-- Any point coincides with itself, so the three points `a, a, b` are collinear. -/
theorem collinear_self (a b : ℝ × ℝ) : collinear a a b := by
  unfold collinear
  simp

/-- Subsets of a set in general position are again in general position. -/
theorem subset_general_position {S T : Finset (ℝ × ℝ)}
    (hS : general_position S) (hsub : T ⊆ S) : general_position T := by
  intro a b c ha hb hc hneab hnebc hneac
  have haS : a ∈ S := hsub ha
  have hbS : b ∈ S := hsub hb
  have hcS : c ∈ S := hsub hc
  exact hS haS hbS hcS hneab hnebc hneac

/-- From convex position we can read off the defining non‑membership condition for each point. -/
theorem point_not_in_hull_of_convex_position {T : Finset (ℝ × ℝ)}
    (hT : convex_position T) {p : ℝ × ℝ} (hp : p ∈ T) :
    p ∉ convexHull ℝ ((T.erase p : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) :=
  hT p hp
