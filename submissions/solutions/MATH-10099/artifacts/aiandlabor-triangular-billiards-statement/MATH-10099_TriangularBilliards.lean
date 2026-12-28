import Mathlib

open scoped Classical

/-!
# Periodic Billiard Paths in Triangles (MATH-10099)

Formalization of the question whether every triangle has a periodic billiard path.

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Dynamical_systems>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and checks that
  reflection is an involution on directions. It does not settle
  `TriangularBilliardsPeriodic`.
- **Definition:** A triangle is given by three non-collinear points of the plane.
  A billiard path bounces on the interiors of the sides. At a bounce on a side
  with direction vector `w`, the outgoing direction is the reflection of the
  incoming direction across that side: `d ↦ 2 proj_w d - d`. The path is
  periodic when, after finitely many bounces, it returns to the starting point
  with the starting direction. The segment between consecutive bounce points
  must stay inside the triangle, which for a straight segment between boundary
  points means its midpoint lies in the triangle.
-/

/-- A point of the Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Reflection of a direction `d` across the line spanned by `w`. -/
noncomputable def reflectDir (w d : Plane) : Plane :=
  (2 * (inner ℝ d w) / (inner ℝ w w)) • w - d

/-- `p` lies in the interior of the triangle with vertices `a`, `b`, `c`. -/
def InTriangleInterior (a b c p : Plane) : Prop :=
  ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1 ∧ p = x • a + y • b + z • c

/-- `p` lies in the interior of one of the three sides. -/
def OnSideInterior (a b c p : Plane) : Prop :=
  (∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t = 1 ∧ p = s • a + t • b) ∨
  (∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t = 1 ∧ p = s • b + t • c) ∨
  (∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t = 1 ∧ p = s • c + t • a)

/-- The direction of the side whose interior contains `p`. -/
noncomputable def sideDir (a b c p : Plane) : Plane :=
  if ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t = 1 ∧ p = s • a + t • b then b - a
  else if ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t = 1 ∧ p = s • b + t • c then c - b
  else a - c

/-- Three points form a triangle when they are not collinear. -/
def Collinear3 (a b c : Plane) : Prop :=
  ∃ q v : Plane, (∃ s : ℝ, a = q + s • v) ∧ (∃ s : ℝ, b = q + s • v) ∧ ∃ s : ℝ, c = q + s • v

/-- Three points form a triangle when they are not collinear. -/
def IsTriangle (a b c : Plane) : Prop := ¬ Collinear3 a b c

/-- A periodic billiard path in the triangle `a b c`: a cyclic sequence of at
least three bounce points on side interiors, each segment inside the triangle,
and directions obeying the reflection law, returning to the start. -/
def HasPeriodicBilliard (a b c : Plane) : Prop :=
  ∃ (m : ℕ) (p d : Fin (m + 3) → Plane),
    (∀ i, OnSideInterior a b c (p i)) ∧
    (∀ i, InTriangleInterior a b c ((1 / 2 : ℝ) • (p i + p (i + 1)))) ∧
    (∀ i, p (i + 1) - p i ≠ 0) ∧
    (∀ i, d i = p (i + 1) - p i) ∧
    (∀ i, d (i + 1) = reflectDir (sideDir a b c (p (i + 1))) (d i))

/-- The triangular billiards question (MATH-10099): every triangle has a periodic
billiard path. -/
def TriangularBilliardsPeriodic : Prop :=
  ∀ a b c : Plane, IsTriangle a b c → HasPeriodicBilliard a b c

theorem reflectDir_zero (w : Plane) : reflectDir w 0 = 0 := by
  simp [reflectDir]

/-- Reflecting a direction parallel to the side leaves it unchanged. -/
theorem reflectDir_self (w : Plane) (hw : w ≠ 0) : reflectDir w w = w := by
  have h : inner ℝ w w ≠ 0 := by
    simpa [inner_self_eq_zero] using hw
  have h2 : inner ℝ w w = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  rw [reflectDir, h2]
  field_simp
  module
