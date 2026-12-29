import Mathlib

/-!
# Graphs with representation number 3

**Problem ID**: MATH-10259  
**Source**: https://en.wikipedia.org/wiki/Word-representable_graph  
**Author**: AIandLabor  

This is an open question; this file records the statement and does not settle it.
-/

/-- Two distinct letters `a` and `b` *alternate* in a word `w` iff the sub‑list of `w`
containing only `a` and `b` has no two consecutive equal letters. -/
def Alternates {n : ℕ} (a b : Fin n) (w : List (Fin n)) : Prop :=
  List.IsChain (fun x y => x ≠ y) (w.filter fun x => decide (x = a ∨ x = b))

/-- A finite simple graph `G` on `Fin n` is *k‑representable* if there exists a word `w`
in which each vertex occurs exactly `k` times and adjacency coincides with alternation. -/
def IsKRepresentable {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ w : List (Fin n),
    (∀ v, w.count v = k) ∧
    (∀ {a b}, a ≠ b → (G.Adj a b ↔ Alternates a b w))

/-- `WordRepresentationNumberThree G` means that `G` is 3‑representable but not 2‑representable. -/
def WordRepresentationNumberThree {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  IsKRepresentable G 3 ∧ ¬ IsKRepresentable G 2

/-- Alternation is symmetric in its two letters. -/
theorem alternates_comm {n : ℕ} {a b : Fin n} {w : List (Fin n)} :
    Alternates a b w ↔ Alternates b a w := by
  unfold Alternates
  have h :
      (fun x : Fin n => decide (x = a ∨ x = b)) =
      (fun x : Fin n => decide (x = b ∨ x = a)) := by
    funext x
    simp [or_comm]
  rw [h]

/-- Graphs with representation number 3 are 3-representable. -/
theorem wordRepresentationNumberThree_split {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : WordRepresentationNumberThree G) :
    IsKRepresentable G 3 := h.1

/-- Two distinct letters alternate in the word consisting of one copy of each. -/
theorem alternates_pair {n : ℕ} {a b : Fin n} (hab : a ≠ b) : Alternates a b [a, b] := by
  simp [Alternates, hab]

/-- Repeating a letter immediately breaks alternation. -/
theorem not_alternates_repeated {n : ℕ} (a b : Fin n) : ¬ Alternates a b [a, a] := by
  simp [Alternates]

/-!
The open problem asks for a classification of graphs with representation number 3,
i.e. graphs satisfying WordRepresentationNumberThree. -/
