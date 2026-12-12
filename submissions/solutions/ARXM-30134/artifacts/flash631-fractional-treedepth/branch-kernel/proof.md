# Exact fractional packing with few branch vertices per block

For a finite simple graph, let $P_k^{\mathrm{list}}(G)$ mean that every assignment of $k$-element lists admits a distribution on proper colourings with each colour at each vertex having probability $1/k$. Define $P_k^{\mathrm{corr}}(G)$ in the same way for correspondence covers. A correspondence cover gives each vertex $k$ slots and each edge a matching of forbidden slot pairs. An ordinary list assignment gives the matching of equal colours on each edge. A branch vertex has degree at least three within its block.

**Theorem.** Suppose every block of $G$ has at most $b$ branch vertices. For $k=3$, the universal decision for each block reduces to an induced subgraph on at most $b+\binom{b}{2}$ vertices for lists and $b+4\binom{b}{2}$ vertices for correspondence covers. For $k\geq 4$, the induced graph on the branch vertices suffices for both decisions. The two fractional packing numbers are computable in $f(b)(|V(G)|+|E(G)|)$ time for a computable function $f$, for nonempty $G$.

## Extending across one degree-two vertex

Fix a law on proper colourings of an outside graph, with each vertex uniform on its $k$ choices. Let $X,Y$ be its choices at distinct neighbours $x,y$ of a new vertex $v$, and let $C$ be the set of choices at $v$. Each endpoint choice forbids at most one member of $C$. Write $A(X,Y)\subseteq C$ for the remaining choices. The outside law extends to a uniform law at $v$ exactly when every $S\subseteq C$ satisfies

$$
\Pr(A(X,Y)\cap S\ne\varnothing)\geq |S|/k.
$$

To see this, create a supply node for each endpoint pair with positive probability and one demand node for each middle choice. The supply equals the pair's probability and the demand equals $1/k$. An endpoint pair can send mass to its available middle choices. The max-flow min-cut conditions are the displayed inequalities. Dividing the feasible flow from each pair by its supply gives a conditional law at $v$. This construction preserves the law of the entire outside colouring.

Every set of at least three choices has availability probability one. A singleton has availability at least $1-2/k$ by the endpoint marginals. For a set of two choices, unavailability requires the endpoint pair to block both. The edge matchings give at most two such ordered endpoint pairs, one for each orientation of the two choices. Each pair has probability at most $1/k$. Thus $k\geq 4$ always permits extension, and for $k=3$ only the two-choice inequalities can fail.

### One representative for lists

Let $L(x)=A$, $L(y)=B$ and $L(v)=C$. For $k=3$, a set of two choices $\{a,b\}$ has the exact condition

$$
\Pr(X=a,Y=b)+\Pr(X=b,Y=a)\leq 1/3.
$$

It suffices to check distinct $a,b\in A\cap B\cap C$. If either colour is outside $A\cap B$, at most one orientation can have positive probability and the inequality follows from uniformity.

Consider an independent group of vertices with the same neighbours $x,y$. Keep one of them in the induced graph. Given any lists on the larger graph, test the induced graph with its original branch lists and with the representative's list set to $A=L(x)$. Its packing enforces every inequality on $A\cap B$. Restrict its law to the outside of all middle vertices. Every original middle list, including that of the representative, now admits a conditional choice under this outside law. This reduction uses the freedom to set the representative's test list in the universal problem.

### Four representatives for correspondence covers

Each partial matching between two equal-sized sets of slots extends to a perfect matching by pairing the unmatched slots. A packing of the completed cover is also a packing of the original cover. The universal decision can therefore use perfect matchings on every edge.

At $k=3$, fix an order of $x,y$ and identify each of their slot sets with $\{0,1,2\}$. Relabel the middle slots so that $x$'s slot $i$ forbids middle slot $i$. The other edge is then given by a permutation $\pi$ with middle slot $i$ matched to $y$'s slot $\pi(i)$. For the endpoint table $M[i,j]=\Pr(X=i,Y=j)$, the condition for middle slots $a,b$ is

$$
M[a,\pi(b)]+M[b,\pi(a)]\leq 1/3 \qquad (a\ne b).
$$

For each unordered neighbour pair, retain any four vertices in its group, or all of them if there are fewer than four. To prove the universal reduction, suppose a completed cover fails and consider one group at a time. Remove that group, but keep all other vertices and all edges between the endpoints $x,y$ in the outside graph. Let $O$ be the set of endpoint tables obtained from proper outside laws with all outside marginals uniform. This is a convex set. For each removed middle vertex, let $C_v$ be the convex set of uniform-marginal endpoint tables satisfying its three inequalities. A law for the full cover exists exactly when $O\cap\bigcap_v C_v$ is nonempty. Conditional on an outside colouring, sample the middle choices independently using their extension flows.

The affine space of $3\times3$ endpoint tables with both marginals uniform has dimension four. By finite Helly's theorem, an empty intersection among $O$ and the sets $C_v$ has an empty subintersection of at most five sets. The independent uniform endpoint table belongs to every $C_v$, so the subintersection must include $O$ and at most four middle sets. Copy their matchings to distinct retained vertices, filling any unused retained positions arbitrarily. Delete all other vertices of this group. The resulting cover still fails: otherwise its outside law would lie in the empty subintersection. Apply this replacement successively to each group to obtain a failing cover of the retained induced graph. If the outside set itself is empty, any retained decorations suffice. Conversely, any cover of the induced graph extends arbitrarily to the original graph, and a packing restricts to the induced graph. Together these implications prove the universal reduction.

**Four is sharp for arbitrary convex outside-law sets.** Write $D=3M$, so each row and column sums to one. Take the convex outside set $O$ defined by $D_{00}\geq 5/8$, within the nonnegative uniform-marginal tables. For each $(i,j)\in\{1,2\}^2$, choose a permutation whose pair inequality is $D_{00}+D_{ij}\leq1$; these are four distinct permutations. Since $\sum_{i,j=1}^2D_{ij}=1+D_{00}$, all four inequalities imply $1+D_{00}\leq4(1-D_{00})$, or $D_{00}\leq3/5$. Thus their intersection with $O$ is empty.

If the constraint indexed by $(1,1)$ is dropped, use

$$
D=\frac18\begin{pmatrix}5&1&2\\1&4&3\\2&3&3\end{pmatrix}.
$$

Its row and column sums are one, and the only pair of entries in different rows and columns with sum greater than one is $D_{00}+D_{11}=9/8$. Hence it satisfies the other three entire middle constraints. Swapping rows 1 and 2 and/or columns 1 and 2 gives a witness for dropping any other one. The checker verifies these four witnesses using integer-capacity flows. This sharpness claim allows arbitrary convex outside-law sets. Whether a graph cover realizes this outside set is a separate question.

**Six permutation types can be necessary for prescribed endpoint laws.** Consider

$$
M=\frac{1}{75}\begin{pmatrix}13&0&12\\0&13&12\\12&12&1\end{pmatrix}.
$$

All its row and column sums are $1/3$. The table gives the largest pair sum for each permutation in units of $1/75$. The threshold in these units is 25.

| Slots in permutation order | Largest pair sum |
| --- | ---: |
| (0,1,2) | 24 |
| (0,2,1) | 14 |
| (1,0,2) | 26 |
| (1,2,0) | 25 |
| (2,0,1) | 25 |
| (2,1,0) | 14 |

Only the swap of slots 0 and 1 fails. Permuting the columns relabels $y$'s slots and sends the unique failing permutation to any of the six types. Thus each type can exclude a prescribed endpoint law that the other five allow. The universal graph decision may choose its endpoint law.

## Reduction of the blocks

1. **Glue at cutvertices.** In each incident block the cutvertex has a uniform law on its choices. Sample a colouring of one block and then sample the next block conditionally on the common choice. This preserves both block laws. Repeat along the block-cut tree. Disconnected components may be sampled independently. Conversely, restriction preserves fractional packings and any assignment on a block extends to the whole graph.
2. **Remove paths of two or more degree-two vertices.** In a block with nonempty branch set $B$, the components after deleting $B$ consist only of degree-two vertices. They are paths, since a cycle component would have no edge to $B$. A path with at least two vertices has exactly one outside neighbour at each end. For the extension, fix $k\geq 3$ and sample an outside colouring from its law. If necessary, complete the two attachment matchings to perfect matchings. Delete the one forbidden choice at each path end. At each internal vertex sample a uniform $(k-1)$-subset of its list. All residual sets now have size $k-1\geq 2$. Across a path edge, the forbidden matching between the residual sets extends to a perfect matching, so a cyclic shift of that matching gives a bijection using only allowed pairs. Start with a uniform choice at one end and transport it along these bijections to give uniform residual marginals at every path vertex. Each original choice survives with probability $(k-1)/k$, including at each end by its outside neighbour's uniform marginal. The resulting marginal is $1/k$ for every original choice. This is the path case of the published extension lemma. For a cycle block, first colour one vertex uniformly and apply this extension to the remaining path, whose two ends have the same outside neighbour. Bridges pack for $k\geq 2$ by an allowed bijection. Single-vertex blocks always pack. [Cambie and Cames van Batenburg, Lemma 3.7](https://arxiv.org/pdf/2410.02695)
3. **Group the remaining middle vertices.** Each remaining degree-two vertex has two distinct neighbours in $B$. These middle vertices are independent. At $k=3$, keep one per pair for lists and up to four per pair for correspondence covers. At $k\geq 4$, delete every middle vertex. Edges within $B$ stay in all the induced graphs. First restore the middle choices by the preceding arguments, then restore the deleted paths. The construction preserves all previously established marginals.

## Exact decision and running time

For an induced graph on $h$ vertices, enumerate equality patterns on its $kh$ list positions, with distinct colours at each vertex. Every list assignment has one such pattern up to a relabelling of colours. For correspondence covers, enumerate the $k!$ perfect matchings separately on each edge. For each tested assignment, enumerate its proper colourings and solve a rational linear feasibility problem. There is one nonnegative mass variable per proper colouring, with total mass one and a marginal equation with right-hand side $1/k$ for every choice at each vertex. Rational feasibility is equivalent to real feasibility for this finite rational system. An empty induced graph has the single empty colouring.

The maximum-degree-plus-one bound for fractional correspondence packing also bounds fractional list packing. The induced graph at $k\geq 4$ has at most $b$ vertices, so trying $k\leq\max(4,b)$ suffices. Compute the blocks and their degrees by depth-first search. In each block index the branch vertices locally and group the isolated middle vertices by their pair of indices, using a table of size at most $b^2$. Each block takes linear time in its size plus a cost depending only on $b$, including the finite exact tests. The sum of block sizes and the number of blocks are $O(|V(G)|+|E(G)|)$. [Cambie, Cames van Batenburg and Zhu, Corollary 8.1](https://arxiv.org/pdf/2312.17233)

## Decisions at one and two

Both packing numbers are one for an edgeless graph. A graph with an edge fails the universal one-choice test by giving the ends the same colour. A forest packs for $k=2$ by choosing a uniform root slot in each tree and transporting it along allowed bijections. Every cyclic graph fails the two-list test. On an odd cycle give every vertex $\{1,2\}$. On an even cycle of length $n$, give the vertices in cyclic order $n-2$ copies of $A=\{1,2\}$, then $B=\{1,3\}$, then $C=\{2,3\}$. On an edge between two uniform binary choices, a forbidden ordered slot pair also forces its bitwise opposite to have zero probability, by the uniform marginals. In the sorted lists the binary state flips on each $A$–$A$, $A$–$B$ and $B$–$C$ edge and stays the same on $C$–$A$. The $n-1$ flips make a return to the initial state impossible. These lists extend arbitrarily off the cycle. Since list assignments are correspondence covers, they also witness failure of the universal two-slot correspondence test.

## Scope

Starting with $K_4$, add a long path and any number of two-edge paths between the same two original vertices, with distinct new internal vertices. The graph has four branch vertices and treewidth three. A tree decomposition can attach each added path to the $K_4$ bag using bags that contain one fixed attachment vertex and two consecutive vertices on the added path. The long path gives unbounded treedepth and successive added paths give unbounded cycle rank.

The third power of a path on $n\geq 4$ vertices has treewidth three, is a single block and has $n$ branch vertices. Bags of four consecutive vertices give the width bound, and deleting one vertex leaves the graph connected. The published long-path extension is an ingredient. Priority for the representative reduction and its parameterized consequence has not been established. The theorem leaves the general fractional bounded-treewidth question open. [Fractional question 7.3 and note added](https://arxiv.org/pdf/2410.02695) · [Integral algorithm](https://arxiv.org/abs/2603.26187)

## Exact finite checks

Run the standard-library checker from this directory.

    python -B check.py

For lists, the checker enumerates all endpoint overlap sizes, integer endpoint tables with row and column sum $d=1,2,3$, and all middle lists drawn from the endpoint palette plus three fresh colours. It scales the tables by $1/(3d)$ and compares the pair inequalities with an augmenting-path matching on integer atoms. For correspondence it uses a separate integer-capacity flow over the endpoint table. It tests every relative permutation at three slots for the same $d$ values, all pairs of partial matchings at three slots for $d=1,2$, and every relative permutation at four slots for $d=1,2$.

| Check | Observed result |
| --- | ---: |
| Three-list comparisons | 15,990 matched, including 221 infeasible cases |
| Cases with feasible list representative | 14,755, all extended |
| Complete three-slot correspondence comparisons | 492 matched, including 234 infeasible cases |
| Partial three-slot correspondence comparisons | 31,212 matched, with all 22,410 cases having a feasible completion extending |
| Prescribed-law witnesses with a unique failing permutation | All 6 found |
| Convex outside-set obstruction: one middle constraint omitted | All 4 witnesses verified |
| Four-slot correspondence cases | All 7,344 extended |
| Cutvertex gluings of two denominator-six laws | All 441 preserved the two local laws |
| Endpoint atoms on a three-edge path | All 9 had a proper residual matching |
| Single vertex and single edge at one slot | The vertex passed and the edge failed |
| Two-slot covers of a single edge or two-edge path | All 56 had complementary proper colourings |
| Two-list cycle witnesses of lengths 3 to 8 | All 6 lacked complementary proper colourings |
| Full three-slot triangle and square covers up to path relabelling | All 12 had exactly uniform marginals |

The binary tests use complementary colourings. In any balanced binary law, the opposite of every forbidden edge pair also has zero probability, so the bitwise complement of any supported colouring is proper. Conversely, two complementary proper colourings give a balanced law. The finite checks verify the stated grids. The proof applies to arbitrary real endpoint laws.
