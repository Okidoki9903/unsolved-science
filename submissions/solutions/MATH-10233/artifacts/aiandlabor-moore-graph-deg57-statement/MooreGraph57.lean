import Mathlib

/-!
# Moore Graph of Girth 5 and Degree 57 (MATH-10233)

Formalization of the open existence problem for a Moore graph of girth 5 and degree 57
(equivalently, a strongly regular graph `srg(3250, 57, 0, 1)`).

- **Sources:**
  - Wikipedia, Hoffman–Singleton theorem:
    <https://en.wikipedia.org/wiki/Hoffman%E2%80%93Singleton_theorem>
  - Wikipedia, Moore graph: <https://en.wikipedia.org/wiki/Moore_graph>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
  - A. J. Hoffman and R. R. Singleton, "On Moore graphs with diameters 2 and 3",
    IBM J. Res. Dev. 4 (1960), 497–504.
- **Author:** AIandLabor
- **Status:** Open problem. This file records the exact combinatorial definition of a
  girth-5 Moore graph of degree `d`, states the `d = 57` existence problem on
  `Fin 3250`, proves that the `d = 2` case is realized by the 5-cycle `C_5` on `Fin 5`,
  and proves that every girth-5 Moore graph has no 4-cycles. It does not settle
  `ExistsMooreGraphDeg57`.
- **Definition:** A finite simple undirected graph `G` on `V` is a Moore graph of girth 5
  and degree `d` iff `|V| = d^2 + 1`, `G` is `d`-regular, `G` is triangle-free (no 3-cycle),
  and every pair of distinct non-adjacent vertices has a unique common neighbor (which
  simultaneously enforces diameter 2 and absence of 4-cycles). By the Hoffman–Singleton
  theorem, `d ∈ {2, 3, 7, 57}`; unique graphs exist for `d = 2, 3, 7`, and `d = 57`
  (`|V| = 3250`) is the sole open case.
-/

open SimpleGraph

/-- A finite simple undirected graph `G` on `V` is a Moore graph of girth 5 and degree `d`
when `|V| = d^2 + 1`, `G` is `d`-regular, triangle-free, and every pair of distinct
non-adjacent vertices has a unique common neighbor. -/
def IsMooreGraphGirth5 (V : Type*) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) : Prop :=
  Fintype.card V = d ^ 2 + 1 ∧
  G.IsRegularOfDegree d ∧
  (∀ u v w : V, G.Adj u v → G.Adj v w → ¬ G.Adj u w) ∧
  (∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃! w : V, G.Adj u w ∧ G.Adj v w)

/-- The catalog statement (MATH-10233): does there exist a Moore graph of girth 5 and
degree 57 (necessarily on `57^2 + 1 = 3250` vertices)? -/
def ExistsMooreGraphDeg57 : Prop :=
  ∃ (G : SimpleGraph (Fin 3250)) (_ : DecidableRel G.Adj), IsMooreGraphGirth5 (Fin 3250) G 57

/-- Any girth-5 Moore graph has no 4-cycles: if `u ≠ v` share two distinct common
neighbors `w₁ ≠ w₂`, then `u` and `v` cannot be adjacent (triangle-freeness) and cannot
be non-adjacent (unique common neighbor). -/
theorem no_four_cycle_of_isMooreGraphGirth5 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (h : IsMooreGraphGirth5 V G d)
    {u v w₁ w₂ : V} (huv : u ≠ v) (hw : w₁ ≠ w₂)
    (h1 : G.Adj u w₁) (h2 : G.Adj v w₁) (h3 : G.Adj u w₂) (h4 : G.Adj v w₂) : False := by
  rcases h with ⟨_, _, htri, huniq⟩
  by_cases hadj : G.Adj u v
  · exact htri u v w₁ hadj h2 h1
  · rcases huniq u v huv hadj with ⟨w, _, hw_uniq⟩
    have e1 : w₁ = w := hw_uniq w₁ ⟨h1, h2⟩
    have e2 : w₂ = w := hw_uniq w₂ ⟨h3, h4⟩
    exact hw (e1.trans e2.symm)

/-- The 5-cycle `C_5` on `Fin 5`: vertices `i` and `j` are adjacent iff `j = i + 1` or
`i = j + 1` in `Fin 5`. -/
def cycle5 : SimpleGraph (Fin 5) where
  Adj i j := j = i + 1 ∨ i = j + 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by fin_cases i <;> revert h <;> decide⟩

instance : DecidableRel cycle5.Adj := fun i j =>
  inferInstanceAs (Decidable (j = i + 1 ∨ i = j + 1))

/-- Sanity check: `C_5` is a Moore graph of girth 5 and degree 2 (on `2^2 + 1 = 5`
vertices), showing that `IsMooreGraphGirth5` is non-vacuous. -/
theorem cycle5_isMooreGraphGirth5 : IsMooreGraphGirth5 (Fin 5) cycle5 2 := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro v
    fin_cases v <;> decide
  · intro u v w
    fin_cases u <;> fin_cases v <;> fin_cases w <;> decide
  · intro u v huv hnad
    fin_cases u <;> fin_cases v <;>
      first
      | exact absurd rfl huv
      | exact absurd (by decide) hnad
      | (first
          | refine ⟨0, by decide, fun w hw => by fin_cases w <;> revert hw <;> decide⟩
          | refine ⟨1, by decide, fun w hw => by fin_cases w <;> revert hw <;> decide⟩
          | refine ⟨2, by decide, fun w hw => by fin_cases w <;> revert hw <;> decide⟩
          | refine ⟨3, by decide, fun w hw => by fin_cases w <;> revert hw <;> decide⟩
          | refine ⟨4, by decide, fun w hw => by fin_cases w <;> revert hw <;> decide⟩)
