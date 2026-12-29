import Mathlib

/-!
# Danzer's Problem (MATH-10175)

Source: https://en.wikipedia.org/wiki/Danzer_set
Author: AIandLabor

This is an open question; this file records the statement and does not settle it.
-/

open MeasureTheory Metric Set

/-- A set Y is a Danzer set if every convex set of volume 1 contains a point of Y. -/
def IsDanzerSet {d : ℕ} (Y : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin d)), Convex ℝ K → volume K = 1 → (Y ∩ K).Nonempty

/-- Y has bounded density if the number of points in a ball of radius r grows at most as r^d. -/
def HasBoundedDensity {d : ℕ} (Y : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : EuclideanSpace ℝ (Fin d), ∀ r : ℝ, 1 ≤ r →
    ∃ h : (Y ∩ closedBall x r).Finite, (h.toFinset.card : ℝ) ≤ C * r ^ d

/-- Y has bounded separation if there is a minimum distance between distinct points. -/
def HasBoundedSeparation {d : ℕ} (Y : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ Y, ∀ q ∈ Y, p ≠ q → δ ≤ dist p q

/-- Danzer's problem: Does there exist a Danzer set with bounded density or bounded separation? -/
noncomputable def DanzerProblem : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ Y : Set (EuclideanSpace ℝ (Fin d)),
    IsDanzerSet Y ∧ (HasBoundedDensity Y ∨ HasBoundedSeparation Y)

/-- The whole space is a Danzer set. -/
theorem univ_isDanzerSet {d : ℕ} : IsDanzerSet (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := by
  intro K _ hvol
  have hK : K.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    simp at hvol
  obtain ⟨x, hx⟩ := hK
  exact ⟨x, Set.mem_univ x, hx⟩

/-- A subsingleton has bounded separation. -/
theorem subsingleton_hasBoundedSeparation {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (h : Y.Subsingleton) : HasBoundedSeparation Y :=
  ⟨1, one_pos, by
    intro p hp q hq hpq; exact absurd (h hp hq) hpq⟩

/-- The empty set has bounded density. -/
theorem empty_hasBoundedDensity {d : ℕ} :
    HasBoundedDensity (∅ : Set (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨1, one_pos, fun x r hr => ⟨Set.finite_empty.subset (by simp), ?_⟩⟩
  simp only [Set.toFinite_toFinset, Set.empty_inter, Set.toFinset_empty, Finset.card_empty,
    Nat.cast_zero, one_mul]
  exact pow_nonneg (zero_le_one.trans hr) d
