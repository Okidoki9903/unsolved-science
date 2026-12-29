import Mathlib

/-!
# Tutte's 5-flow conjecture
Problem ID: MATH-10270
Source: https://en.wikipedia.org/wiki/Nowhere-zero_flow
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/

open SimpleGraph Finset

/-- A flow on a graph G is a function f: V × V → ℤ satisfying skew-symmetry, support on edges,
nowhere-zero property, and Kirchhoff's law. -/
def IsNowhereZeroFiveFlow {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → Fin n → ℤ) : Prop :=
  (∀ u v, f u v = -f v u) ∧
  (∀ u v, ¬G.Adj u v → f u v = 0) ∧
  (∀ u v, G.Adj u v → f u v ≠ 0 ∧ |f u v| < 5) ∧
  (∀ v, ∑ u : Fin n, f v u = 0)

/-- Tutte's 5-flow conjecture: Every bridgeless graph has a nowhere-zero 5-flow. -/
def TutteFiveFlowConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ u v, G.Adj u v → ¬G.IsBridge s(u, v)) →
    ∃ f : Fin n → Fin n → ℤ, IsNowhereZeroFiveFlow G f

/-- A flow f is skew-symmetric, so the flow from a vertex to itself must be zero. -/
theorem flow_self_zero {n : ℕ} {G : SimpleGraph (Fin n)} {f : Fin n → Fin n → ℤ}
    (h : IsNowhereZeroFiveFlow G f) (v : Fin n) : f v v = 0 := by
  have hv := h.1 v v
  omega

/-- If f is a flow, then -f is also a flow. -/
theorem neg_flow_is_flow {n : ℕ} {G : SimpleGraph (Fin n)} {f : Fin n → Fin n → ℤ}
    (h : IsNowhereZeroFiveFlow G f) : IsNowhereZeroFiveFlow G (fun u v => -f u v) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v
    simp only [neg_neg]
    have := h1 u v
    omega
  · intro u v huv
    simp [h2 u v huv]
  · intro u v huv
    simpa using h3 u v huv
  · intro v
    simp [Finset.sum_neg_distrib, h4 v]
