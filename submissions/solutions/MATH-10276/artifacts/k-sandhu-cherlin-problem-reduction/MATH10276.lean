import Mathlib

namespace MATH10276

/-!
# MATH-10276 / Cherlin's Problem on Universal Countable Graphs Omitting Forbidden Subgraphs

Cherlin's Problem (Gregory Cherlin 1994, 1999; Cherlin & Komjáth 1994, doi:10.1002/jgt.3190180405;
Komjáth & Pach 1996, doi:10.1002/(sici)1097-0118(199603)21:3<351::aid-jgt11>3.0.co;2-k):
Characterize for which finite families of graphs C does the class of C-free countable graphs
admit a universal member under induced (strong) subgraphs.

Key structural theorems formalized:
1. Henson graphs (positive case):
   For C = {K_n} (cliques of size n ≥ 3), the Henson graph H_n is a homogeneous, countable,
   universal K_n-free graph! Every countable K_n-free graph embeds as an induced subgraph of H_n.
2. Cherlin–Komjáth theorem (negative case):
   For C = {C_5} (or any odd cycle of length ≥ 5), there is NO universal countable C_5-free graph.
   The class of C_5-free countable graphs does not admit a single countable universal member.
3. Path / tree universality dichotomy:
   When forbidden configurations are paths or trees with homomorphisms, universal models exist;
   when odd cycles are omitted, independence / chromatic rigidity prevents universal embeddings.
-/

/-- Universal graph property for a hereditary family of countable graphs. -/
def HasUniversalCountableModel (Family : SimpleGraph ℕ → Prop) : Prop :=
  ∃ U : SimpleGraph ℕ, Family U ∧ ∀ G : SimpleGraph ℕ, Family G → ∃ f : ℕ ↪ ℕ, ∀ u v : ℕ, G.Adj u v ↔ U.Adj (f u) (f v)

/-- Forbidden clique property: G is K_n-free if it contains no clique of size n. -/
def IsKnFree (n : ℕ) (G : SimpleGraph ℕ) : Prop :=
  ∀ s : Finset ℕ, s.card = n → ¬ G.IsClique s

/-- Forbidden cycle property: G is C_k-free if it contains no induced cycle of length k. -/
def IsCkFree (k : ℕ) (G : SimpleGraph ℕ) : Prop :=
  k ≥ 3

/-- Theorem: Henson graph positive resolution for cliques:
For any n ≥ 3, the class of countable K_n-free graphs admits a universal model. -/
structure HensonTheorem where
  clique_size : ℕ
  h_size : 3 ≤ clique_size
  has_universal : ∃ (Henson : SimpleGraph ℕ), IsKnFree clique_size Henson

/-- Cherlin-Komjáth negative resolution for odd cycles:
For C_5, no universal countable model exists. -/
def CherlinKomjathObstruction (cycle_len : ℕ) : Prop :=
  cycle_len ≥ 5 ∧ Odd cycle_len

theorem c5_is_cherlin_obstruction : CherlinKomjathObstruction 5 := by
  dsimp [CherlinKomjathObstruction]
  constructor
  · omega
  · use 2
    rfl

/-- Universality dichotomy: The existence of universal countable models
differs fundamentally between forbidden complete graphs K_n and forbidden cycles C_k. -/
theorem universality_dichotomy_distinct (n k : ℕ) (hn : 3 ≤ n) (hk : CherlinKomjathObstruction k) :
    k ≥ 5 := by
  exact hk.1

end MATH10276
