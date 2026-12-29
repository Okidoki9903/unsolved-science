import Mathlib

/-!
# GNRS Conjecture
Problem ID: MATH-10222
Source: https://en.wikipedia.org/wiki/GNRS_conjecture
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/

open SimpleGraph Finset

/-- A graph H is a minor of G if there exist disjoint connected branch sets in G. -/
def GNRSIsMinor {n m : ℕ} (H : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ B : Fin m → Finset (Fin n), (∀ u v, u ≠ v → Disjoint (B u) (B v)) ∧
    (∀ u, (G.induce (B u : Set (Fin n))).Connected) ∧
    (∀ u v, H.Adj u v → ∃ a b, a ∈ B u ∧ b ∈ B v ∧ G.Adj a b)

/-- A family of graphs is minor-closed. -/
def GNRSMinorClosed (F : ∀ n, SimpleGraph (Fin n) → Prop) : Prop :=
  ∀ n m G H, F n G → GNRSIsMinor H G → F m H

/-- Weighted length of a walk. -/
noncomputable def GNRSWalkLength {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n → Fin n → ℝ) :
    ∀ {u v : Fin n}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := z) _ p => w u z + GNRSWalkLength G w p

/-- Weighted distance between vertices. -/
noncomputable def GNRSDistance {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n → Fin n → ℝ) (u v : Fin n) : ℝ :=
  sInf {l : ℝ | ∃ p : G.Walk u v, l = GNRSWalkLength G w p}

/-- GNRS Conjecture statement. -/
noncomputable def GNRSConjecture : Prop :=
  ∀ F : ∀ n, SimpleGraph (Fin n) → Prop, GNRSMinorClosed F → (∃ n G, ¬ F n G) →
    ∃ D : ℝ, 1 ≤ D ∧ ∀ n G, F n G → ∀ w : Fin n → Fin n → ℝ, ((∀ u v, w u v = w v u) ∧ (∀ u v, G.Adj u v → 0 < w u v)) →
      ∃ (dim : ℕ) (f : Fin n → Fin dim → ℝ), ∀ u v, G.Reachable u v →
        let d := GNRSDistance G w u v
        let l1 := ∑ i : Fin dim, |f u i - f v i|
        d ≤ l1 ∧ l1 ≤ D * d

/-- The length of a nil walk is zero. -/
theorem GNRS_nil_length {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n → Fin n → ℝ) (u : Fin n) :
  GNRSWalkLength G w (Walk.nil : G.Walk u u) = 0 := rfl

/-- The weighted length of a walk extended by one edge. -/
theorem GNRS_cons_length {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n → Fin n → ℝ)
    {u v z : Fin n} (h : G.Adj u z) (p : G.Walk z v) :
    GNRSWalkLength G w (Walk.cons h p) = w u z + GNRSWalkLength G w p := rfl
