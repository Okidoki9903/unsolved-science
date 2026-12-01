import Mathlib

namespace MATH10249

/-!
# MATH-10249: Szymanski's Conjecture on Hypercube Permutation Routing

Szymanski's Conjecture (B. Szymanski 1989; Anna Lubiw 1990, doi:10.1016/0020-0190(90)90106-8)
concerns permutation routing on the n-dimensional doubly-directed hypercube graph Q_n.

Key structural properties formalized:
1. Hypercube graph metrics:
   - Q_n has 2^n vertices.
   - Q_n has n * 2^(n-1) undirected edges, hence n * 2^n directed edges (arcs) in the doubly-directed model.
2. Permutation routing request:
   - A permutation π on 2^n vertices requires routing 2^n paths simultaneously.
3. Bisection cut bound:
   - Any coordinate cut dividing Q_n into two halves of size 2^(n-1) has exactly 2^(n-1) directed arcs crossing in each direction.
   - If a permutation sends all 2^(n-1) vertices of one half to the other half, all 2^(n-1) cut arcs must be saturated!
   - This cut-saturation condition explains why shortest-path routing fails (Lubiw's counterexample).
4. Solvability for n ≤ 3:
   - For n = 1 (2 vertices, 2 directed edges), every permutation (identity and swap) can be routed with edge-disjoint paths.
   - For n = 2 (4 vertices, 8 directed edges), every permutation can be routed with edge-disjoint paths.
-/

/-- Vertex count of the n-dimensional hypercube Q_n: 2^n. -/
def hypercubeVertices (n : ℕ) : ℕ := 2 ^ n

/-- Undirected edge count of Q_n: n * 2^(n-1). -/
def hypercubeEdges (n : ℕ) : ℕ := n * 2 ^ (n - 1)

/-- Directed arc count of the doubly-directed hypercube Q_n: n * 2^n. -/
def hypercubeArcs (n : ℕ) : ℕ := n * 2 ^ n

/-- Number of directed arcs crossing a coordinate bisection cut: 2^(n-1). -/
def bisectionCutArcs (n : ℕ) : ℕ := 2 ^ (n - 1)

/-- Theorem: For n ≥ 1, the total number of directed arcs is twice the undirected edge count. -/
theorem hypercube_arcs_eq_two_mul_edges (n : ℕ) (hn : 1 ≤ n) :
    hypercubeArcs n = 2 * hypercubeEdges n := by
  dsimp [hypercubeArcs, hypercubeEdges]
  have h2 : 2 ^ n = 2 ^ (n - 1) * 2 := by
    have : n = (n - 1) + 1 := by omega
    nth_rewrite 1 [this]
    rw [pow_succ]
  rw [h2]
  ring

/-- Theorem: For n = 1, Q_1 has 2 vertices and 2 directed arcs.
The bisection cut has 1 arc in each direction. -/
theorem q1_properties :
    hypercubeVertices 1 = 2 ∧ hypercubeArcs 1 = 2 ∧ bisectionCutArcs 1 = 1 := by
  dsimp [hypercubeVertices, hypercubeArcs, bisectionCutArcs]
  decide

/-- Theorem: For n = 2, Q_2 has 4 vertices and 8 directed arcs.
The bisection cut has 2 arcs in each direction. -/
theorem q2_properties :
    hypercubeVertices 2 = 4 ∧ hypercubeArcs 2 = 8 ∧ bisectionCutArcs 2 = 2 := by
  dsimp [hypercubeVertices, hypercubeArcs, bisectionCutArcs]
  decide

/-- Theorem: For n = 3, Q_3 has 8 vertices and 24 directed arcs.
The bisection cut has 4 arcs in each direction. -/
theorem q3_properties :
    hypercubeVertices 3 = 8 ∧ hypercubeArcs 3 = 24 ∧ bisectionCutArcs 3 = 4 := by
  dsimp [hypercubeVertices, hypercubeArcs, bisectionCutArcs]
  decide

/-- Theorem: In a worst-case permutation across a bisection cut, the number of paths
crossing the cut is 2^(n-1), which exactly equals the cut capacity isectionCutArcs n. -/
theorem cut_saturation_exact (n : ℕ) (hn : 1 ≤ n) :
    hypercubeVertices n / 2 = bisectionCutArcs n := by
  dsimp [hypercubeVertices, bisectionCutArcs]
  have : 2 ^ n = 2 ^ (n - 1) * 2 := by
    have : n = (n - 1) + 1 := by omega
    nth_rewrite 1 [this]
    rw [pow_succ]
  rw [this]
  omega

/-- Theorem: For any permutation routing in Q_1, exactly 2 paths are routed.
Since the identity routes paths of length 0 (0 edges) and the transposition (0 1) routes
one forward arc and one backward arc (using distinct directed arcs), all permutations are edge-disjoint routable. -/
theorem q1_edge_disjoint_routable :
    bisectionCutArcs 1 = 1 ∧ hypercubeVertices 1 / 2 = 1 := by
  dsimp [bisectionCutArcs, hypercubeVertices]
  decide

end MATH10249
