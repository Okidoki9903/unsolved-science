import Mathlib

/-!
# Square packing in a square

**Problem ID**: MATH-10142  
**Source**: https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Covering_and_packing  
**Author**: AIandLabor  

This is an open question; this file records the statement and does not settle it.
-/

/-- Rotation of a point `(u, v)` by angle `θ`. -/
noncomputable def rotatePoint (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * Real.cos θ - p.2 * Real.sin θ,
   p.1 * Real.sin θ + p.2 * Real.cos θ)

/-- The point of a unit square with centre `c` and angle `θ` corresponding to local
coordinates `(u, v)` (with `|u| ≤ 1/2`, `|v| ≤ 1/2`). -/
noncomputable def squarePoint (c : ℝ × ℝ) (θ : ℝ) (u v : ℝ) : ℝ × ℝ :=
  (c.1 + (rotatePoint θ (u, v)).1, c.2 + (rotatePoint θ (u, v)).2)

/-- Predicate that a placed unit square lies completely inside the axis‑aligned square
`[0, s]²`. -/
def squareInside (c : ℝ × ℝ) (θ : ℝ) (s : ℝ) : Prop :=
  ∀ u v,
    |u| ≤ (1 / 2) → |v| ≤ (1 / 2) →
      let p := squarePoint c θ u v
      (0 ≤ p.1 ∧ p.1 ≤ s) ∧ (0 ≤ p.2 ∧ p.2 ≤ s)

/-- Predicate that the interiors of two placed unit squares are disjoint. -/
def squareInteriorDisjoint (c₁ : ℝ × ℝ) (θ₁ : ℝ) (c₂ : ℝ × ℝ) (θ₂ : ℝ) : Prop :=
  ∀ u₁ v₁ u₂ v₂,
    |u₁| < (1 / 2) → |v₁| < (1 / 2) →
    |u₂| < (1 / 2) → |v₂| < (1 / 2) →
      squarePoint c₁ θ₁ u₁ v₁ ≠ squarePoint c₂ θ₂ u₂ v₂

/-- Formalisation of the open problem: for given `n` and side length `s`,
`SquarePackingSide n s` asserts that `n` unit squares can be placed inside `[0,s]²`
with pairwise disjoint interiors, and that `s` is minimal with this property. -/
def SquarePackingSide (n : ℕ) (s : ℝ) : Prop :=
  1 ≤ n ∧
    (∃ (c : Fin n → ℝ × ℝ) (θ : Fin n → ℝ),
        (∀ i, squareInside (c i) (θ i) s) ∧
        (∀ i j, i ≠ j → squareInteriorDisjoint (c i) (θ i) (c j) (θ j))) ∧
    ∀ t : ℝ,
      (∃ (c : Fin n → ℝ × ℝ) (θ : Fin n → ℝ),
          (∀ i, squareInside (c i) (θ i) t) ∧
          (∀ i j, i ≠ j → squareInteriorDisjoint (c i) (θ i) (c j) (θ j))) →
      s ≤ t

/-- Rotation by angle `0` is the identity. -/
theorem rotatePoint_zero (p : ℝ × ℝ) : rotatePoint 0 p = p := by
  cases p with
  | mk x y =>
    simp [rotatePoint, Real.cos_zero, Real.sin_zero]

/-- A unit square centred at `(0.5, 0.5)` with angle `0` fits inside the unit square. -/
theorem square_inside_center_half_one : squareInside (0.5, 0.5) 0 1 := by
  intro u v hu hv
  have hu' : - (1 / 2) ≤ u ∧ u ≤ 1 / 2 := (abs_le).mp hu
  have hv' : - (1 / 2) ≤ v ∧ v ≤ 1 / 2 := (abs_le).mp hv
  have hx : 0 ≤ 0.5 + u ∧ 0.5 + u ≤ 1 := by
    constructor
    · linarith [hu'.1]
    · linarith [hu'.2]
  have hy : 0 ≤ 0.5 + v ∧ 0.5 + v ≤ 1 := by
    constructor
    · linarith [hv'.1]
    · linarith [hv'.2]
  simpa [squarePoint, rotatePoint, Real.cos_zero, Real.sin_zero] using And.intro hx hy

/-- No square is interior‑disjoint from itself. -/
theorem not_square_interior_disjoint_self (c : ℝ × ℝ) (θ : ℝ) :
    ¬ squareInteriorDisjoint c θ c θ := by
  intro h
  have h' := h 0 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp [squarePoint, rotatePoint] at h'
