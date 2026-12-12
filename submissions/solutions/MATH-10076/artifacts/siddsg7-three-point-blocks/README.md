# Sharp bounds for four-sets built from disjoint three-point blocks

Partition the underlying points into any finite number of disjoint
three-point blocks. Require every set to be the union of one pair
from each of two different blocks. Suppose the family contains no
three distinct sets with all three pairwise intersections equal,
including the empty intersection. Let G have one vertex per used block
with uv an edge if any set uses those two blocks.

**Every family with at least 46 sets has G equal to two disjoint
triangles**. All its sets then lie in the classical 54-set Abbott–Hanson
construction. The maximum is 54, and equality requires filling both
triangles. If G is connected, the sharp maximum is **45**, attained
only by using all nine pair choices on each edge of a five-cycle.

The triangles themselves are classical. The assertion here allows
arbitrarily many blocks and arbitrary incomplete pair products on each
edge. [Axante et al., equation (6.14) and Proposition 6.8](https://arxiv.org/abs/2609.06175)

## The two graph constraints

Two pairs in a three-point block always meet. Three such pairs have
equal pairwise intersections exactly when all three pairs are the same.
If three distinct sets use the same two blocks, equality would force
all three choices in each block to be the same, contradicting
distinctness. If exactly two sets use the same block edge, these two
meet in both blocks. A third chosen from another block edge cannot
meet both in the same two blocks.

It remains to consider three distinct edges. They produce a sunflower
with empty kernel exactly when they are a matching. A nonempty kernel
must come from the one block shared by each pair of edges. These three
edges form a star, and their chosen pairs in the center block must all
be the same. Thus G has matching number at most two, and a fixed pair
of any block may be used with at most two neighboring blocks. These
conditions also suffice.

## Counting

For each edge uv, write a(uv) for the number of active pairs at u,
b(uv) for the number at v, and q(uv) for the number of sets of type uv.
Both a and b are at most three. Therefore

    q(uv) <= ab <= 3(a+b)/2.

The second inequality is an equality only for a = b = 3. By the
two-neighbor rule, the sum of the active pair counts at each vertex is
at most six. In particular the family has at most 9|V(G)| sets.
Also, a single block belongs to at most 18 sets, since each of its
three pairs has at most two neighboring blocks and at most three
partners in each neighboring block. These bounds apply to subgraphs.

By the Tutte–Berge formula there is a set S of vertices such that

    matching number = |S| + sum_C floor(|C|/2),

with C running over the connected components of G minus S.
The right side is at most two. [Tutte–Berge formula, Theorem 3.10](https://cs.bme.hu/fcs/graphtheory.pdf#page=40)

- If |S| = 2, all edges are incident to S. The family has at most 36 sets.
- If |S| = 1, at most one component outside S has more than one
  vertex, and it has at most three. There are at most 18 sets on
  edges incident to S and 27 on the other edges, giving at most 45.
- If S is empty and there is at most one nontrivial component, it has
  at most five vertices, giving at most 45. Otherwise there are exactly
  two nontrivial components, both on two or three vertices. Except
  for two triangles there are at most five edges, giving at most 45.
  Two triangles have six edges and give the bound 54.

If G is connected and equality holds at 45, the |S| = 1 case would
require a full triangle outside S with 27 sets. Every pair in its
vertices already has two neighbors in the triangle, so no triangle
vertex can have an edge to S. This contradicts connectedness.
Thus S is empty and there are five used blocks. Equality in the
counting bound requires every edge to use all nine pair choices and
each of the five blocks to use its full active-pair allowance. This
gives degree two at every block, and connectedness gives a five-cycle.

The full products on two triangles and a five-cycle satisfy both
graph constraints. This proves attainment in both classes.

## Replay

Run `python3 verify.py` using Python 3.10+. The script checks the local
characterization against the original intersection definition for
every triple of candidate four-sets over six three-point blocks. Six
blocks suffice for this check because three four-sets of the
specified type touch at most six. It also checks both extremal
examples by direct intersection tests. The arbitrary-support upper
bound is the graph argument above.

For comparison, Babanskyy's recent preprint reports 54 ≤ M(4,3) ≤ 68
for unrestricted four-uniform families. The present result concerns
the particular two-pair representation and leaves that general
finite gap open. [Babanskyy preprint](https://hexagonmath.org/pdf/2611.00552v1)
