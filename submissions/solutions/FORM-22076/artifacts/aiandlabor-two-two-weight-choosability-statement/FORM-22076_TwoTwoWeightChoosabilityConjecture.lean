import Mathlib

/-!
# Total (2, 2)-weight choosability of finite graphs (FORM-22076)

Problem ID: FORM-22076
Source: https://arxiv.org/abs/1211.5122
Author: AIandLabor

The original 1-2-3 conjecture was proved by Keusch in 2024. This file records the first part of Wong and Zhu's Conjecture 5.5 in Seamone's survey: every finite simple graph is (2, 2)-weight choosable. Each vertex and each edge receives a list of two real numbers, and weights must be chosen from these lists so that adjacent vertices have different total weights.

This is an open question; this file records the statement and does not settle it.
-/

attribute [local instance] Classical.propDecidable

/-- The weight of a vertex plus the weights of all edges incident to it. -/
noncomputable def totalVertexWeight {n : ℕ} (G : SimpleGraph (Fin n))
    (wv : Fin n → ℝ) (we : Sym2 (Fin n) → ℝ) (v : Fin n) : ℝ :=
  wv v + ∑ u ∈ Finset.univ.filter (fun u => G.Adj v u), we s(v, u)

/-- Whenever every vertex and every edge has a list of two real numbers,
each can be assigned a weight from its list so that adjacent vertices receive
different total weights. -/
def IsTwoTwoWeightChoosable {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ (lv : Fin n → Finset ℝ) (le : Sym2 (Fin n) → Finset ℝ),
    (∀ v, (lv v).card = 2) →
    (∀ e ∈ G.edgeSet, (le e).card = 2) →
    ∃ (wv : Fin n → ℝ) (we : Sym2 (Fin n) → ℝ),
      (∀ v, wv v ∈ lv v) ∧
      (∀ e ∈ G.edgeSet, we e ∈ le e) ∧
      ∀ u v, G.Adj u v → totalVertexWeight G wv we u ≠ totalVertexWeight G wv we v

/-- Wong and Zhu's conjecture that every finite simple graph is (2, 2)-weight choosable. -/
def TwoTwoWeightChoosabilityConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsTwoTwoWeightChoosable G

/-- In a graph without edges, the total weight of a vertex is its own weight. -/
theorem totalVertexWeight_bot {n : ℕ} (wv : Fin n → ℝ)
    (we : Sym2 (Fin n) → ℝ) (v : Fin n) :
    totalVertexWeight (⊥ : SimpleGraph (Fin n)) wv we v = wv v := by
  simp [totalVertexWeight]

/-- Every finite graph without edges is (2, 2)-weight choosable. -/
theorem twoTwoWeightChoosable_bot (n : ℕ) :
    IsTwoTwoWeightChoosable (⊥ : SimpleGraph (Fin n)) := by
  intro lv le hlv _
  classical
  have h : ∀ v, ∃ x, x ∈ lv v := by
    intro v
    exact Finset.card_pos.mp (by rw [hlv v]; norm_num)
  choose wv hwv using h
  refine ⟨wv, fun _ => 0, hwv, ?_, ?_⟩
  · intro e he
    simp at he
  · intro u v huv
    simp at huv
