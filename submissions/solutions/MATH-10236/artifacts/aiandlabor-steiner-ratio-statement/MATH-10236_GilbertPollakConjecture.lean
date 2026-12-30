import Mathlib

/-!
# Gilbert–Pollak Steiner ratio conjecture (MATH-10236)

Problem ID: MATH-10236
Source: https://en.wikipedia.org/wiki/Steiner_tree_problem
Author: AIandLabor

The Gilbert–Pollak conjecture asserts that the Steiner ratio of the Euclidean plane, the greatest lower bound of the length of a Steiner tree divided by the length of a minimum spanning tree over finite point sets, is √3 / 2.

This is an open question; this file records the statement and does not settle it.
-/

/-- The Euclidean plane. -/
abbrev SteinerPlane := EuclideanSpace ℝ (Fin 2)

/-- The total Euclidean length of a finite set of straight segments. -/
noncomputable def segmentLength (E : Finset (SteinerPlane × SteinerPlane)) : ℝ :=
  ∑ e ∈ E, dist e.1 e.2

/-- `E` is a spanning tree on the terminals `P` together with extra Steiner points: it connects all of its vertices and has one fewer edge than vertices. -/
def IsTreeOn (P : Finset SteinerPlane) (E : Finset (SteinerPlane × SteinerPlane)) : Prop :=
  P ⊆ E.biUnion (fun e => {e.1, e.2}) ∧
    (∀ v ∈ E.biUnion (fun e => {e.1, e.2}), ∀ w ∈ E.biUnion (fun e => {e.1, e.2}),
      Relation.ReflTransGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) v w) ∧
    E.card + 1 = (E.biUnion (fun e => {e.1, e.2})).card

/-- `E` is a spanning tree whose vertices are exactly the terminals `P`. -/
def IsSpanningTreeOn (P : Finset SteinerPlane) (E : Finset (SteinerPlane × SteinerPlane)) : Prop :=
  IsTreeOn P E ∧ E.biUnion (fun e => {e.1, e.2}) = P

/-- The length of a minimum spanning tree of the finite set `P`. -/
noncomputable def mstLength (P : Finset SteinerPlane) : ℝ :=
  sInf {l : ℝ | ∃ E, IsSpanningTreeOn P E ∧ segmentLength E = l}

/-- The length of a shortest Steiner tree of the finite set `P`, allowing extra vertices. -/
noncomputable def steinerLength (P : Finset SteinerPlane) : ℝ :=
  sInf {l : ℝ | ∃ E, IsTreeOn P E ∧ segmentLength E = l}

/-- The Steiner ratio of the Euclidean plane. -/
noncomputable def steinerRatio : ℝ :=
  sInf {r : ℝ | ∃ P : Finset SteinerPlane, 2 ≤ P.card ∧ r = steinerLength P / mstLength P}

/-- The Gilbert–Pollak conjecture: the Steiner ratio of the Euclidean plane is `√3 / 2`. -/
def GilbertPollakConjecture : Prop :=
  steinerRatio = Real.sqrt 3 / 2

/-- The total length of the empty set of segments is zero. -/
theorem segmentLength_empty : segmentLength ∅ = 0 := by
  simp [segmentLength]

/-- Every segment length is nonnegative, so every total length is nonnegative. -/
theorem segmentLength_nonneg (E : Finset (SteinerPlane × SteinerPlane)) : 0 ≤ segmentLength E :=
  Finset.sum_nonneg fun _ _ => dist_nonneg

/-- A tree on a set of terminals uses every terminal as a vertex. -/
theorem isTreeOn_terminal_mem {P : Finset SteinerPlane} {E : Finset (SteinerPlane × SteinerPlane)}
    (h : IsTreeOn P E) {v : SteinerPlane} (hv : v ∈ P) : v ∈ E.biUnion (fun e => {e.1, e.2}) :=
  h.1 hv
