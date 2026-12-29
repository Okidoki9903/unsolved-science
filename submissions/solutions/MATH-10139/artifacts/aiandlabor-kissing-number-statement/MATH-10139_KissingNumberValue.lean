import Mathlib

/-!
# Kissing number problem
Problem ID: MATH-10139
Source: https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Covering_and_packing
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/

/-- `KissingAdmissible d s` means that `s` is a finite set of points on the sphere of radius 2
in `d`-dimensional Euclidean space whose pairwise distances are at least 2. -/
def KissingAdmissible (d : ℕ) (s : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ x ∈ s, ‖x‖ = 2) ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2 ≤ dist x y

/-- `k` is the kissing number in dimension `d`: the largest size of an admissible set. -/
def KissingNumberValue (d k : ℕ) : Prop :=
  1 ≤ d ∧ (∃ s, KissingAdmissible d s ∧ s.card = k) ∧
    ∀ s, KissingAdmissible d s → s.card ≤ k

/-- The empty set is admissible in every dimension. -/
theorem kissingAdmissible_empty (d : ℕ) : KissingAdmissible d ∅ := by
  simp [KissingAdmissible]

/-- The point with all coordinates zero is not on the sphere of radius 2. -/
theorem zero_not_on_sphere (d : ℕ) : ‖(0 : EuclideanSpace ℝ (Fin d))‖ ≠ 2 := by
  simp

/-- Admissibility is inherited by subsets. -/
theorem kissingAdmissible_subset {d : ℕ} {s t : Finset (EuclideanSpace ℝ (Fin d))}
    (hs : KissingAdmissible d s) (hts : t ⊆ s) : KissingAdmissible d t := by
  obtain ⟨h1, h2⟩ := hs
  exact ⟨fun x hx => h1 x (hts hx), fun x hx y hy hxy => h2 x (hts hx) y (hts hy) hxy⟩
