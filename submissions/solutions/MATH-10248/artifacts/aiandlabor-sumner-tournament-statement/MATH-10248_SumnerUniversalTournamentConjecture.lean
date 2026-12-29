import Mathlib

/-!
# Sumner's Universal Tournament Conjecture
Problem ID: MATH-10248
Source: https://en.wikipedia.org/wiki/Sumner%27s_conjecture
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/

open SimpleGraph

/-- A tournament on a type V is an irreflexive, total relation. -/
def IsTournament {V : Type*} (T : V → V → Prop) : Prop :=
  (∀ v, ¬T v v) ∧ (∀ u v, u ≠ v → (T u v ↔ ¬T v u))

/-- An oriented tree is an orientation of an undirected tree. -/
def IsOrientedTree {V : Type*} (R : V → V → Prop) : Prop :=
  (∀ u v, R u v → ¬R v u) ∧ IsTree (fromRel (fun u v => R u v ∨ R v u))

/-- Sumner's universal tournament conjecture states that every tournament on 2n-2 vertices
contains every oriented tree on n vertices as a subgraph. -/
noncomputable def SumnerUniversalTournamentConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ T : Fin (2 * n - 2) → Fin (2 * n - 2) → Prop,
    IsTournament T → ∀ R : Fin n → Fin n → Prop, IsOrientedTree R →
      ∃ f : Fin n → Fin (2 * n - 2), Function.Injective f ∧ ∀ u v, R u v → T (f u) (f v)

/-- A tournament has no cycles of length 2. -/
theorem tournament_no_two_cycles {V : Type*} {T : V → V → Prop} (h : IsTournament T) :
    ∀ u v, T u v → ¬T v u := by
  intro u v hTuv
  by_cases h_eq : u = v
  · subst h_eq; exact h.1 u
  · intro hvu
    exact (h.2 u v h_eq).mp hTuv hvu

/-- An oriented tree has no cycles of length 2. -/
theorem oriented_tree_no_two_cycles {V : Type*} {R : V → V → Prop} (h : IsOrientedTree R) :
    ∀ u v, R u v → ¬R v u :=
  h.1
