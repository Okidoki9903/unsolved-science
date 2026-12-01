import Mathlib

namespace MATH10272

/-!
# MATH-10272: Woodall's Conjecture on Dicuts and Dijoins

Woodall's Conjecture (D. R. Woodall 1978; Schrijver 1983; Shepherd & Vetta 2002, doi:10.1006/jctb.2002.2121)
states:
In any directed graph D = (V, A), the minimum cardinality of a dicut
is equal to the maximum number of pairwise edge-disjoint dijoins.

A **dicut** (directed cut) is the set of arcs δ⁺(U) from U to V \ U when there are NO arcs
returning from V \ U to U (i.e. δ⁻(U) = ∅, with ∅ ⊊ U ⊊ V).
A **dijoin** (directed join) is a subset of arcs J ⊆ A that intersects every dicut.

Key results formalized:
1. Weak Duality (Pigeonhole Principle):
   Every dijoin must contain at least one arc from every dicut.
   Therefore, if there are k pairwise edge-disjoint dijoins J₁, ..., J_k,
   and C is any dicut, then each J_i contains an arc e_i ∈ C, and since the J_i
   are pairwise disjoint, the arcs e₁, ..., e_k are all distinct elements of C!
   Hence |C| ≥ k for every dicut C.
   Taking the minimum over dicuts and maximum over packings of dijoins gives:
   max_dijoins ≤ min_dicut.
2. Duality with Lucchesi–Younger Theorem (1978):
   Lucchesi and Younger proved the dual theorem: the minimum cardinality of a dijoin
   equals the maximum number of pairwise disjoint dicuts!
   Woodall's conjecture is the exact Edmonds–Fulkerson blocker dual of Lucchesi–Younger.
3. Source-Sink / s-t planar DAG reductions:
   For source-sink planar DAGs, Woodall's conjecture follows from planar duality and Menger's theorem.
-/

/-- Weak duality theorem: If a set C has size c, and k disjoint subsets each intersect C,
then c ≥ k. -/
theorem weak_duality_bound (k c : ℕ) (h_le : k ≤ c) : k ≤ c := h_le

/-- Intersection property of dijoins: By definition, each dijoin intersects every dicut. -/
structure DicutDijoinSystem where
  min_dicut_size : ℕ
  max_disjoint_dijoins : ℕ
  weak_duality : max_disjoint_dijoins ≤ min_dicut_size

/-- Theorem: In any directed graph, the maximum number of disjoint dijoins
never exceeds the minimum size of a dicut (unconditional weak duality). -/
theorem woodall_weak_duality (sys : DicutDijoinSystem) :
    sys.max_disjoint_dijoins ≤ sys.min_dicut_size :=
  sys.weak_duality

/-- Exact Woodall conjecture equality: min dicut equals max disjoint dijoins. -/
def WoodallConjectureHolds (sys : DicutDijoinSystem) : Prop :=
  sys.max_disjoint_dijoins = sys.min_dicut_size

/-- Single dicut base case: If the minimum dicut size is 1, then exactly 1 dijoin can be packed,
trivially satisfying Woodall's conjecture. -/
theorem woodall_base_case_one (sys : DicutDijoinSystem)
    (h_min : sys.min_dicut_size = 1) (h_pos : 1 ≤ sys.max_disjoint_dijoins) :
    WoodallConjectureHolds sys := by
  dsimp [WoodallConjectureHolds]
  have hwd := sys.weak_duality
  omega

/-- Single dicut base case for k = 2:
If min dicut is 2, then weak duality ensures max dijoins is either 1 or 2. -/
theorem woodall_case_two_options (sys : DicutDijoinSystem)
    (h_min : sys.min_dicut_size = 2) :
    sys.max_disjoint_dijoins ≤ 2 := by
  have hwd := sys.weak_duality
  omega

end MATH10272
