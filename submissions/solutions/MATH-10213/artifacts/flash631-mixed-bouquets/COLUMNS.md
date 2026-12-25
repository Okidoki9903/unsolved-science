# One independently chosen cactus per column

For every integer \(N\ge 2^{40}\) there is a set of \(2N+1\) integer vertex labels and one partition into \(N\) triangle-difference triples realized by at least \(2^{3N/104}\) pairwise nonisomorphic triangular cacti. When \(N\equiv0,1\pmod4\), the differences cover \([1,3N]\). When \(N\equiv2,3\pmod4\), they cover \([1,3N-1]\cup\{3N+1\}\), and the vertex labels omit \(3N\). In either case the smallest vertex label is zero and the largest is the largest difference.

There are \(K\ge 3N/(416\log_2 N)\) large branches at a vertex determined by the unlabelled graph. Each branch can be assigned independently from a common collection of \(M\ge 3^{m-2}/2\) rooted types, where \(m=4\lceil\log_2 N\rceil+(N\bmod2)\). Every multiset of \(K\) types occurs, including every subset of \(K\) distinct types, each appearing once. The other branches are single triangles.

## Substitution in a fixed column

Consider ordinary gracefully labelled seeds with \(n\) triangles. Suppose each seed has the same literal vertex-label set \(F\subseteq[0,3n]\), with a common function \(c:F\to\{0,1,2,3\}\). Only label zero has color zero. Each triangle has three different colors. Suppose further that the triangles in every seed have a common indexing, with an ordering of their three vertices at each index. For each indexed ordered triangle, require both of the following quantities to be independent of the seed:

1. The ordered three endpoint colors.
2. The signed differences of successive endpoint labels.

The second condition fixes every directed difference in the triangle by addition or negation. Shared literal vertex labels may have different incident triangles in different seeds.

Let \(L\) four-mark integer rulers have their positive differences partition \([1,s]\), where \(s=6L\). Put \(K=2s+1\). For each ruler with marks \(X_0,\ldots,X_3\) and each even permutation \(\sigma\) of four positions, make one column with

\[
d_i=X_{\sigma(i)}-X_{\sigma(0)},\qquad i=0,1,2,3.
\]

Make one further column with all four digits zero. In any column choose any seed and replace its label \(f\) by \(Kf+d_{c(f)}\). Identify the \(K=12L+1\) copies of the zero vertex.

In a particular column the literal set \(\{Kf+d_{c(f)}:f\in F\}\) depends only on \(F,c\) and its four digits. The lifted difference from endpoint \(f\) to endpoint \(g\) is

\[
K(g-f)+d_{c(g)}-d_{c(f)}.
\]

At any fixed triangle and ordered edge its two terms are independent of the choice of seed. This proves equality of the complete vertex-label sets and indexed directed differences for arbitrary, independent substitutions.

For completeness, fix two distinct color positions \(i,j\). The pair \((\sigma(i),\sigma(j))\) runs once through the twelve ordered pairs of distinct ruler positions. Of the two extensions of each prescribed pair exactly one is even. Thus \(d_j-d_i\) runs once through that ruler's signed differences. Across the \(K\) columns it runs through \([-s,s]\). Taking \(i=0\) shows that for a fixed nonzero old label \(f\), the lifted vertex labels fill \([Kf-s,Kf+s]\) once. These intervals are disjoint for different \(f\). All copies of the old zero give just zero.

The same calculation applies to each indexed edge, oriented to make its old difference \(e\) positive. The common signed differences allow the same orientation in every column. The common endpoint colors select a fixed ordered pair of different color positions. Its lifted differences fill \([Ke-s,Ke+s]\), all positive. The seed has each \(e=1,\ldots,3n\) exactly once. Hence all seed copies together fill \([s+1,T]\), where \(T=3Kn+s\). Their nonzero vertex labels also lie in this interval. Each column retains its seed's incidence structure, and distinct columns meet only at zero. These arguments use a fixed color at each literal label and on each indexed endpoint. Equality of unordered triangle-difference partitions alone does not imply either condition.

## Color the switched fan seeds

Take a gracefully labelled \(m\)-triangle snake with \(m\ge4\) and \(m\equiv0,1\pmod4\). Root it at its label zero and choose a proper three-coloring with colors \(1,2,3\). This exists by assigning the other two colors as each triangle is attached to its parent. Use the ordinary \(k=4\) inner fan, with reserved offset triple \((1,5,6)\) and its fixed four-triangle windmill cap. Each inflated seed has \(n=25m+4\) triangles. Keep the old snake, its labeling, offset permutation, and cap fixed throughout. The switch construction preserves the literal label set and gives at least \(3^{m-2}/2\) distinct unlabelled shapes. [Moulton's snake theorem](https://combinatorialpress.com/ars/vol28/) · [Pinned switch construction and shape count](https://github.com/flash631/unsolved-science/blob/92b9ad6735ba029279245c071b3f8b33a4d4c05c/submissions/solutions/MATH-10213/artifacts/flash631-fan-inflation/LOCAL-TRADES.md)

Give every label in the cell \(25x+[-12,12]\) of a nonzero old vertex \(x\) the color of \(x\). These cells are pairwise disjoint. At the old zero the fan uses only zero itself, because the old zero never occurs as a child and no switch is allowed at that parent. Give zero its old color. Assign the other two colors to the two nonzero vertices of each inner cap triangle. Its nonzero labels lie in \([1,12]\), below every nonzero old vertex cell. This defines one color for each literal seed label. Every indexed fan row inherits the proper ordered colors of its old triangle. Even a switched row has one endpoint in each of the same three cells as before.

The unreflected maximum is \(3n=25(3m)+12\). The old label \(3m\) is a child of exactly one old triangle. Its incoming fan produces every offset of that cell once. In a switched row the two child offsets, both before and after the translation, belong to \(\{\pm1,\pm5,\pm6\}\). Parent offsets throughout are zero or among \(\{\pm4,\pm7,\pm11\}\). The maximum therefore belongs to the same single indexed row, in the same endpoint position, for every switch choice. Assign color zero to that maximum alone. This leaves every triangle properly colored and applies the same change to the same indexed endpoint in every seed.

Finally reflect the old seed labels by \(f\mapsto3n-f\), transporting the colors with the labels. The new zero is private, that is, it belongs to just one triangle. Index each fan row by its old triangle and input offset, and distinguish the four fixed cap rows. Order a fan row by its old parent and its two specified child positions. A switch translates all three labels in a row by the same integer, and the global reflection negates all directed differences. Thus both endpoint colors and directed differences agree at every index after reflection. The hypotheses of the substitution argument hold. Taking one rooted witness per distinct unlabelled shape gives at least the stated number \(M\) of rooted types.

## Order, caps and recovered shapes

Use the order parameters and two cap pairings in [the all-orders construction](MANY-BRANCHES.md#fitting-the-required-order). In particular, with \(u=\log_2 N\) we have \(n\le104u\), \(k\ge N/(8n)\), \(4\mid k\), \(L=k/2\), \(s=3k\), \(K=6k+1\), and \(N=Kn+k+2B\). There is a family of four-mark rulers of the required size \(L\). The inner \(k=4\) above is fixed; the outer \(k\) here grows with \(N\). [Four-mark difference families, Theorem 1.3](https://arxiv.org/pdf/2510.20446)

Use the reflected seeds in all \(K\) columns. Attach the fixed low and high caps at zero. For \(r=3B\), the low cap uses differences \([r+1,s]\) with its nonzero vertices in that interval. The high cap supplies \([1,r]\) and the top \(2r\) differences, with nonzero vertices above \(T\). In the ordinary case the top positions are \(T+1,\ldots,T+2r\). In the hooked case they are \(T+1,\ldots,T+2r-1,T+2r+1\), omitting \(T+2r=3N\). For \(B=0\) the high cap is empty. The caps add \(k+2B\) bare triangles. All their labels and triangle triples are fixed independently of the column choices. [Pairings and their arithmetic hypotheses](MANY-BRANCHES.md#full-branches-and-the-two-caps)

In the incidence tree, with one node per vertex and one per triangle, removing the common root leaves one component of \(3n\) nodes per seed (its root was private) and one of three nodes per cap triangle. Each component has fewer than half the \(3N+1\) nodes, so the common root is the unique centroid. The large components are distinguished by size. Appending the removed vertex at the incident triangle recovers each rooted seed. Consequently different multisets give nonisomorphic unlabelled graphs. The number of multisets is \(\binom{M+K-1}{K}\).

For the assertion about branches occurring once, restrict to the \(\binom{M}{K}\) subsets. The order bounds give \(K\ge 6N/(8n)\ge 3N/(416u)\). Also \(M\ge3^{4u}/18\ge N^6/18\ge N^5\), and \(K\le N\). Hence

\[
\binom{M}{K}\ \ge\ (M/K)^K\ \ge\ N^{4K}\ \ge\ 2^{3N/104}.
\]

The binomial inequality follows by multiplying \((M-j)/(K-j)\ge M/K\) for \(0\le j<K\). The branch count has the same order of growth as the universal upper bound \(9N/\log_2 N\) for distinct branches at any vertex. [Counting incidence trees](MANY-BRANCHES.md#how-many-different-branches-can-one-vertex-have)

## Literal examples

Run `python -I -B columns.py` beside this file. The script uses the Python standard library and prints the [saved replay](columns-replay.json). It includes the old five-triangle snake as explicit triples and verifies all its differences. The \(k=4\) switch permutation and caps implement the [pinned definitions](https://github.com/flash631/unsolved-science/blob/92b9ad6735ba029279245c071b3f8b33a4d4c05c/submissions/solutions/MATH-10213/artifacts/flash631-fan-inflation/check_trades.py). The four outer rulers come from the [local ruler fixture](examples.py). All pairings used in the examples are literal inputs in the [replay script](columns.py).

The 81 switch choices produced 81 different rooted seeds of order 129. The replay checks the common literal color map, proper colors on every triangle, the private zero, every indexed endpoint color and every directed difference. It uses exact rooted-tree encodings (sorted strings of balanced parentheses) to distinguish branch shapes.

| Outer order | Spectrum | Distinct seed types in mixed example | Seed branches per ruler | Extra seed in zero column | Bare branches |
|---:|---|---:|---:|---:|---:|
| 6,329 | Ordinary | 49 | 12 distinct | 1 | 8 |
| 6,331 | Hooked | 49 | 12 distinct | 1 | 10 |

For each order the replay also builds a control with the same seed in all 49 columns. It compares complete literal vertex sets and all indexed signed differences directly, then records digests. For both the mixed graph and the control, it verifies the incidence tree, exact edge spectrum, vertex-label inventory, unique centroid, and the multiset of branch shapes recovered from the final graph. The all-orders statement above follows from the proof.
