import Mathlib

/-!
# Monochromatic unit squares in two-colorings of three-dimensional space (FORM-20694)

Problem ID: FORM-20694
Source: https://doi.org/10.1145/3767145.3767149 ; https://www.cs.umd.edu/~gasarch/open/MONOUNIT/monounit.pdf
Author: AIandLabor

Open Problem 6.16 of Gasarch, Gezalyan and Parker asks whether every two-coloring of Euclidean three-dimensional space contains a monochromatic unit square. It is known that some two-coloring of the plane avoids such a square and that every two-coloring of four-dimensional space contains one.

This is an open question; this file records the statement and does not settle it.
-/

/-- Four points, listed around the boundary, are the vertices of a unit square. -/
def IsUnitSquare {d : ℕ} (a b c e : EuclideanSpace ℝ (Fin d)) : Prop :=
  dist a b = 1 ∧ dist b c = 1 ∧ dist c e = 1 ∧ dist e a = 1 ∧
  dist a c = Real.sqrt 2 ∧ dist b e = Real.sqrt 2

/-- Every two-coloring of d-dimensional Euclidean space has a monochromatic unit square. -/
def ForcesMonochromaticUnitSquare (d : ℕ) : Prop :=
  ∀ col : EuclideanSpace ℝ (Fin d) → Bool,
    ∃ a b c e : EuclideanSpace ℝ (Fin d),
      IsUnitSquare a b c e ∧ col a = col b ∧ col a = col c ∧ col a = col e

/-- The Darling Problem: does every two-coloring of three-dimensional space force a
monochromatic unit square? -/
def MonochromaticUnitSquareInThreeSpace : Prop :=
  ForcesMonochromaticUnitSquare 3

/-- Traversing the vertices of a unit square in reverse order gives a unit square. -/
theorem isUnitSquare_reverse {d : ℕ} {a b c e : EuclideanSpace ℝ (Fin d)}
    (h : IsUnitSquare a b c e) : IsUnitSquare a e c b := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨by rwa [dist_comm], by rwa [dist_comm], by rwa [dist_comm],
    by rwa [dist_comm], h5, by rwa [dist_comm]⟩

/-- Exchanging the two colors does not change the existence of a monochromatic unit square. -/
theorem monochromaticUnitSquare_swap (d : ℕ) :
    ForcesMonochromaticUnitSquare d ↔
      ∀ col : EuclideanSpace ℝ (Fin d) → Bool,
        ∃ a b c e : EuclideanSpace ℝ (Fin d),
          IsUnitSquare a b c e ∧
          (!col a) = (!col b) ∧ (!col a) = (!col c) ∧ (!col a) = (!col e) := by
  have hinj : Function.Injective (fun x : Bool => !x) := by
    intro x y h
    cases x <;> cases y <;> simp_all
  constructor
  · intro h col
    obtain ⟨a, b, c, e, hs, h1, h2, h3⟩ := h col
    exact ⟨a, b, c, e, hs, congrArg _ h1, congrArg _ h2, congrArg _ h3⟩
  · intro h col
    obtain ⟨a, b, c, e, hs, h1, h2, h3⟩ := h col
    exact ⟨a, b, c, e, hs, hinj h1, hinj h2, hinj h3⟩
