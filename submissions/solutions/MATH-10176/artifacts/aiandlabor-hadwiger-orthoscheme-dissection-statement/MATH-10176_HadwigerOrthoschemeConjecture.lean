import Mathlib

/-!
# Dissection into orthoschemes
Problem ID: MATH-10176
Source: https://en.wikipedia.org/wiki/Orthoscheme
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/

open EuclideanSpace Set Convex Topology

/-- An orthoscheme is a d-simplex with vertices v₀, ..., v_d such that the path edges 
v_{i+1} - v_i are pairwise orthogonal. -/
def IsOrthoscheme {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ v : Fin (d + 1) → EuclideanSpace ℝ (Fin d),
    AffineIndependent ℝ v ∧ P = convexHull ℝ (range v) ∧
    ∀ i j : Fin d, i ≠ j → inner ℝ (v i.succ - v i.castSucc) (v j.succ - v j.castSucc) = 0

/-- Hadwiger's conjecture states that every d-simplex can be dissected into a finite 
number of orthoschemes. -/
noncomputable def HadwigerOrthoschemeConjecture : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ v : Fin (d + 1) → EuclideanSpace ℝ (Fin d),
    AffineIndependent ℝ v → ∃ (m : ℕ) (P : Fin m → Set (EuclideanSpace ℝ (Fin d))),
      (∀ k, IsOrthoscheme (P k)) ∧ (⋃ k, P k = convexHull ℝ (range v)) ∧
      ∀ k l, k ≠ l → interior (P k) ∩ interior (P l) = ∅

/-- Every orthoscheme is a convex set. -/
theorem isOrthoscheme_convex {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))} (h : IsOrthoscheme P) :
    Convex ℝ P := by
  obtain ⟨v, _, hP, _⟩ := h
  rw [hP]
  exact convex_convexHull ℝ _

/-- Every orthoscheme is compact. -/
theorem isOrthoscheme_isCompact {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsOrthoscheme P) : IsCompact P := by
  obtain ⟨v, _, hP, _⟩ := h
  rw [hP]
  exact (Set.finite_range v).isCompact_convexHull ℝ
