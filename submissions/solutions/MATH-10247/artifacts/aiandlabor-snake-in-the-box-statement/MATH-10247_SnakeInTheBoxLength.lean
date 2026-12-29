import Mathlib

/-!
# Snake-in-the-box problem
Problem ID: MATH-10247
Source: https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Subgraphs
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/

/-- Two vertices of the `n`-dimensional hypercube are adjacent when they differ in exactly one
coordinate. -/
def hypercubeAdjacent {n : ℕ} (u v : Fin n → Bool) : Prop :=
  (Finset.univ.filter (fun i => u i ≠ v i)).card = 1

/-- A list of vertices is a snake when it is a nonempty induced path in the hypercube: its
vertices are distinct, consecutive vertices are adjacent, and vertices two or more steps apart
are not adjacent. -/
def IsSnake {n : ℕ} (l : List (Fin n → Bool)) : Prop :=
  l ≠ [] ∧ l.Nodup ∧ l.IsChain (hypercubeAdjacent (n := n)) ∧
    ∀ i j : ℕ, i + 1 < j → ∀ hi : i < l.length, ∀ hj : j < l.length,
      ¬ hypercubeAdjacent (l[i]'hi) (l[j]'hj)

/-- `L` is the largest number of edges in a snake in the `n`-dimensional hypercube. -/
def SnakeInTheBoxLength (n L : ℕ) : Prop :=
  (∃ l : List (Fin n → Bool), IsSnake l ∧ l.length - 1 = L) ∧
    ∀ l : List (Fin n → Bool), IsSnake l → l.length - 1 ≤ L

/-- Hypercube adjacency is symmetric. -/
theorem hypercubeAdjacent_symm {n : ℕ} {u v : Fin n → Bool} (h : hypercubeAdjacent u v) :
    hypercubeAdjacent v u := by
  unfold hypercubeAdjacent at *
  have : (Finset.univ.filter (fun i => v i ≠ u i)) = Finset.univ.filter (fun i => u i ≠ v i) := by
    congr 1
    funext i
    exact propext ne_comm
  rw [this, h]

/-- A single vertex is a snake of length 0. -/
theorem singleton_isSnake {n : ℕ} (u : Fin n → Bool) : IsSnake [u] := by
  refine ⟨by simp, by simp, List.isChain_singleton _, ?_⟩
  intro i j hij hi hj
  simp only [List.length_singleton] at hi hj
  omega
