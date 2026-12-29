import Mathlib

/-!
# McMullen's Problem (MATH-10164)
Source: https://en.wikipedia.org/wiki/McMullen_problem
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/

open Matrix Finset

/-- General position: every subset of size at most d+1 is affinely independent. -/
def McMullenGeneralPosition (d : ℕ) (P : Finset (Fin d → ℝ)) : Prop :=
  ∀ Q : Finset (Fin d → ℝ), Q ⊆ P → Q.card ≤ d + 1 → AffineIndependent ℝ (fun x : Q => (x : Fin d → ℝ))

/-- Admissible projective transformation mapping x to y. -/
def IsAdmissibleImage (d : ℕ) (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (x y : Fin d → ℝ) : Prop :=
  let v := A.mulVec (Fin.snoc x 1)
  v (Fin.last d) ≠ 0 ∧ y = fun i => v ((Fin.castSucc i)) / v (Fin.last d)

/-- P is in convex position if no point is in the convex hull of the others. -/
def IsConvexPosition (P : Finset (Fin d → ℝ)) : Prop :=
  ∀ x ∈ P, x ∉ convexHull ℝ ((P : Set (Fin d → ℝ)) \ {x})

/-- Property that any set of size n can be mapped to convex position. -/
def McMullenProperty (d n : ℕ) : Prop :=
  ∀ P : Finset (Fin d → ℝ), P.card = n → McMullenGeneralPosition d P →
    ∃ A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ, A.det ≠ 0 ∧
      let P' := P.image (fun x => (fun i => (A.mulVec (Fin.snoc x 1)) ((Fin.castSucc i)) / (A.mulVec (Fin.snoc x 1)) (Fin.last d)))
      (∀ x ∈ P, (A.mulVec (Fin.snoc x 1)) (Fin.last d) ≠ 0) ∧ IsConvexPosition P'

/-- The McMullen problem: determine the largest ν(d) for convex position. -/
noncomputable def McMullenProjectiveConvexProblem (ν : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, 2 ≤ d → McMullenProperty d (ν d) ∧ ∀ n : ℕ, McMullenProperty d n → n ≤ ν d

/-- Empty sets are in convex position. -/
theorem mcmullen_empty_convex_position {d : ℕ} : IsConvexPosition (∅ : Finset (Fin d → ℝ)) :=
  fun x h => False.elim (Finset.notMem_empty x h)

/-- Subsets of a set in convex position remain in convex position. -/
theorem mcmullen_convex_position_mono {d : ℕ} {P Q : Finset (Fin d → ℝ)}
    (hPQ : P ⊆ Q) (hQ : IsConvexPosition Q) : IsConvexPosition P := by
  intro x hx h
  apply hQ x (hPQ hx)
  apply convexHull_mono (𝕜 := ℝ) ?_ h
  intro y hy
  exact ⟨hPQ hy.1, hy.2⟩
