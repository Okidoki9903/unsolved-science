import Mathlib

/-!
# The convex aperiodic monotile problem (FORM-21584)

Croft, Falconer and Guy (Problem C18) asked whether there is an aperiodic set of two, or even one,
convex polygons with no matching rules. A December 2026 preprint reports an aperiodic set of two convex polygons. The remaining case
is a single convex polygon.

A convex polygon is the convex hull of a finite set of points in the Euclidean plane, with nonempty
interior. Congruent copies are images under arbitrary isometries of the plane, so both rotations
and reflections are allowed. A tiling covers the plane, and distinct tiles have disjoint interiors;
tiles need not meet edge to edge. No matching rules are imposed. The polygon is aperiodic if it
admits a tiling but no tiling by it is invariant under a nonzero translation.

This differs from the unrestricted Einstein problem (MATH-10511), which was solved by the
nonconvex hat tile.

* **Sources:**
  - H. T. Croft, K. J. Falconer, R. K. Guy, Unsolved Problems in Geometry, Springer (1991),
    Problem C18.
  - A. Bayly, An Aperiodic Set of Two Convex Polygons (December 2026):
    <https://arxiv.org/abs/2612.35182>
* **Author:** AIandLabor
* **Status:** Open problem. This file defines the statement and proves elementary properties.
  It does not settle the problem.
-/

namespace ConvexAperiodicMonotile

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A convex polygon with nonempty interior. -/
def IsConvexPolygon (P : Set Plane) : Prop :=
  (∃ V : Finset Plane, P = convexHull ℝ (V : Set Plane)) ∧ (interior P).Nonempty

/-- `Q` is a congruent copy of `P`, allowing rotations and reflections. -/
def IsCongruentCopy (P Q : Set Plane) : Prop :=
  ∃ f : Plane ≃ᵢ Plane, Q = f '' P

/-- A set of congruent copies of `P` covering the plane with pairwise disjoint interiors. -/
def IsTiling (P : Set Plane) (T : Set (Set Plane)) : Prop :=
  (∀ Q ∈ T, IsCongruentCopy P Q) ∧
  (∀ x : Plane, ∃ Q ∈ T, x ∈ Q) ∧
  (∀ Q ∈ T, ∀ R ∈ T, Q ≠ R → Disjoint (interior Q) (interior R))

/-- The tiling is invariant under translation by the vector `v`. -/
def HasTranslation (T : Set (Set Plane)) (v : Plane) : Prop :=
  (fun Q : Set Plane => (fun x : Plane => x + v) '' Q) '' T = T

/-- Does there exist a single convex polygon that tiles the plane, but only aperiodically? -/
def ConvexAperiodicMonotileProblem : Prop :=
  ∃ P : Set Plane, IsConvexPolygon P ∧
    (∃ T : Set (Set Plane), IsTiling P T) ∧
    ∀ T : Set (Set Plane), IsTiling P T →
      ∀ v : Plane, HasTranslation T v → v = 0

/-! ### Sanity checks -/

/-- Every set is a congruent copy of itself. -/
theorem congruentCopy_self (P : Set Plane) : IsCongruentCopy P P :=
  ⟨IsometryEquiv.refl Plane, by ext x; exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, he⟩ => he ▸ hy⟩⟩

/-- Congruence of copies is transitive. -/
theorem congruentCopy_trans {P Q R : Set Plane}
    (hPQ : IsCongruentCopy P Q) (hQR : IsCongruentCopy Q R) :
    IsCongruentCopy P R := by
  obtain ⟨f, rfl⟩ := hPQ
  obtain ⟨g, rfl⟩ := hQR
  refine ⟨f.trans g, ?_⟩
  rw [Set.image_image]
  rfl

/-- Every tiling is invariant under the zero translation. -/
theorem hasTranslation_zero (T : Set (Set Plane)) : HasTranslation T 0 := by
  simp [HasTranslation]

/-- A single point is not a convex polygon in the sense above. -/
theorem singleton_not_convexPolygon (x : Plane) : ¬ IsConvexPolygon {x} := by
  intro h
  have hi := h.2
  rw [interior_singleton] at hi
  exact Set.not_nonempty_empty hi

end ConvexAperiodicMonotile
