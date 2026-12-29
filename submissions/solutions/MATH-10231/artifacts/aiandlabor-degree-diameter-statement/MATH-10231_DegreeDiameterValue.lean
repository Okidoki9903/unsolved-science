import Mathlib

/-!
# Degree–diameter problem (MATH-10231)

Source: https://en.wikipedia.org/wiki/Degree_diameter_problem  
Author: AIandLabor  
Status: This is an open question; this file records the statement and does not settle it.
-/

/-- A graph on `n` vertices is *admissible* for degree bound `d` and diameter bound `k`
if every vertex has at most `d` neighbours and every pair of vertices is joined by a walk
of length at most `k`. -/
def GraphAdmissible (d k n : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n),
    (∀ v : Fin n, (G.neighborSet v).ncard ≤ d) ∧
    (∀ u v : Fin n, G.edist u v ≤ (k : ℕ∞))

/-- `DegreeDiameterValue d k n` asserts that `d ≥ 1`, `k ≥ 1`, there exists an admissible
graph on `n` vertices, and no admissible graph can have more than `n` vertices. -/
def DegreeDiameterValue (d k n : ℕ) : Prop :=
  1 ≤ d ∧ 1 ≤ k ∧ GraphAdmissible d k n ∧ ∀ m : ℕ, GraphAdmissible d k m → m ≤ n

/-- The empty graph on zero vertices is admissible for any degree and diameter bounds. -/
theorem admissible_empty (d k : ℕ) : GraphAdmissible d k 0 := by
  exact ⟨⊥, fun v => Fin.elim0 v, fun u => Fin.elim0 u⟩

/-- The edgeless graph on a single vertex is admissible for any degree and diameter bounds. -/
theorem admissible_one_vertex (d k : ℕ) : GraphAdmissible d k 1 := by
  refine ⟨⊥, ?_, ?_⟩
  · intro v
    have hn : (⊥ : SimpleGraph (Fin 1)).neighborSet v = ∅ := by
      ext w
      simp
    rw [hn, Set.ncard_empty]
    exact Nat.zero_le d
  · intro u v
    have h : u = v := Subsingleton.elim _ _
    subst h
    simp

/-- Increasing the degree or diameter bound preserves admissibility. -/
theorem admissible_mono {d k n d' k' : ℕ} (hd : d ≤ d') (hk : k ≤ k')
    (h : GraphAdmissible d k n) : GraphAdmissible d' k' n := by
  obtain ⟨G, hdeg, hdiam⟩ := h
  refine ⟨G, fun v => (hdeg v).trans hd, fun u v => (hdiam u v).trans ?_⟩
  exact_mod_cast hk
