# Fractional list packing on graphs of bounded treedepth

## Statement

For finite, simple, nonempty graphs there is a uniform algorithm computing the fractional list packing number in time $f(d)(|V|+|E|)$, where $d$ is the treedepth and $f$ is computable. The same holds for the fractional correspondence packing number. The algorithm below gives a bounded induced subgraph as a decision kernel for each list size $k$. Its size bound grows rapidly with $d$.

Cambie and Cames van Batenburg ask about the computational complexity of fractional list packing for bounded treewidth, and explicitly ask the same question for treedepth or pathwidth after Question 7.3. The result here treats the treedepth variant. For the integral invariant, Kashima, Maezawa and Zhu have already proved a linear-time algorithm for each fixed treewidth. [Question 7.3 and note added](https://arxiv.org/pdf/2410.02695), [integral treewidth theorem](https://arxiv.org/abs/2603.26187)

A $k$-list assignment gives each vertex a set of exactly $k$ colours. A fractional packing is a probability distribution on the proper list colourings of the whole graph in which each of a vertex's $k$ colours has probability $1/k$. The number sought is the least positive $k$ for which every $k$-list assignment admits such a distribution. In the correspondence version, each vertex has $k$ named slots. For each edge, a matching between its two slot sets specifies the forbidden pairs of chosen slots.

## Bounding the palette

Use a rooted forest of height $h$, counting vertices on a longest root-to-leaf path, in whose closure $G$ lies. Each edge has comparable ends. Encode the graph by recording, at each vertex, the depths of the strict ancestors adjacent to it. These records and the rooted forest determine all edges.

Every $k$-list assignment can be replaced by an equivalent one on $q=kh$ names. Along each branch, maintain an injection from the union of the lists of the current strict ancestors to $[q]$. Extend it to the current vertex's list with fresh unused names. The union encountered at this step has at most $kh$ colours. Children inherit their parent's injection, and different branches may reuse names. The local bijections preserve equality and inequality for every pair of endpoint colours of every graph edge. Applying them pointwise therefore gives a bijection between the proper colourings before and after renaming, preserving every slot probability. Palette compression for ordinary list choosability on tree decompositions goes back to Fellows and coauthors. Here an ancestor chain supplies the smaller structure needed by the proof. [Fellows et al., Lemma 1](https://orbit.dtu.dk/files/5275033/195.Fellows%20et%20al.pdf)

## How many pieces can witness failure?

Fix the entire assignment for now. Let $S$ be a set of $t$ vertices. Split the rest into pieces with no edges between different pieces. For each piece consider all distributions on its proper colourings together with $S$, using the prescribed uniform marginals on every vertex. Project this set of distributions onto the joint law of the slots on $S$. Edges within $S$ may be assigned to one piece or imposed separately. Each projected set is convex, since mixtures preserve propriety and all marginal equations.

The instance packs exactly when these sets intersect. A global distribution restricts to a common law. Conversely, sample the slots on $S$ according to a common law, then independently sample each piece from a witnessing distribution conditional on those slots. Only boundary outcomes of positive probability require conditional choices. Every piece recovers its chosen joint distribution, and every edge is checked.

Write $H_k(t)=k^t-t(k-1)$. The $k^t$ boundary probabilities have one normalization equation and $t(k-1)$ independent marginal equations. To check independence, evaluate a linear combination of the constant and slot indicators first on the all-last-slot tuple and then on each tuple differing from it in just one coordinate. Thus the ambient affine dimension is $H_k(t)-1$.

**Separator lemma.** If no packing exists, at most $H_k(t)$ sets already have empty intersection. Indeed, take a minimal empty subfamily. For each of its sets choose a point satisfying all the others, using any point of the ambient space if this is a singleton subfamily. These points are affinely independent. Otherwise the positive and negative parts of a nonzero affine dependence, divided by their common mass, give the same convex combination on two disjoint index sets. For every constraint at least one of these combinations avoids its index. Its value would satisfy all constraints. This proves the finite Helly bound here.

Now fix a group of mutually isomorphic pieces with the same edges to each individual vertex of $S$. Treat everything else as one outside piece, including the edges within $S$. For the universal question retain any $H_k(t)$ copies, or the entire group if smaller. If the full graph has a failing assignment, move the witness copies selected by the lemma to distinct retained positions, transporting lists or matchings by their isomorphisms. Leave the outside assignment in place and fill spare copies arbitrarily. Every packing on the smaller graph would satisfy the empty subfamily, a contradiction. The reverse implication follows by extending a failing assignment arbitrarily to a larger graph. The chosen vertex set depends only on the graph and $k$. The argument works even if the pieces are themselves large. If the copy constraints alone always have a common law, the outside set must be in the witness, saving one more copy whenever the group is nonempty.

**An obstruction bound without isomorphisms.** Suppose $F$ fails the universal test, but every proper induced subgraph passes it. For any $S$, the graph $F-S$ has at most $H_k(|S|)$ components. Otherwise apply the separator lemma to a failing assignment with one piece per component, imposing the edges in $S$ in each piece. Restriction to $S$ and just the witness components would still fail. In particular $F$ is connected. In a height-$d$ elimination forest of $F$, remove the vertices of a root-to-node path of $i$ vertices. Distinct child subtrees of the last node belong to distinct remaining components because all their outside neighbours have been removed. Thus this node has at most $H_k(i)$ children and

$$
 |V(F)|\le 1+\sum_{j=1}^{d-1}\prod_{i=1}^j H_k(i)
 \le d\,k^{d(d-1)/2}.
$$

For instance, at $k=3$ and depth four the first bound is $1+1+5+105=112$. It bounds the size of a minimal failing subgraph. A kernel preserving both answers can use more vertices. After the kernel below is built, one may minimize a failing kernel by deleting vertices while failure persists.

## Applying the separator lemma to treedepth

Group sibling subtrees by rooted-tree isomorphism preserving all ancestor-adjacency records. Their boundary is the set of strict ancestors touched by edges from any vertex of a copy. The records identify this set pointwise. Its size $t$ is at most $h-1$. Apply the separator lemma to each group, recalculating the boundary after deleting lower siblings. The reference program stores ancestor depths as bits. It takes the union of the root's record and all child boundaries, then removes the bit for the root itself. This includes an ancestor even when only a descendant of the root is adjacent to it.

## A separate deletion proof by copying

The following alternative bound uses only finitely many decorations. It is the version covered by the Lean lemmas. The program uses the separator lemma above.

Call two sibling subtrees equivalent if there is a rooted-tree isomorphism preserving all ancestor-adjacency records. In particular the isomorphism respects adjacency to each individual common ancestor. Suppose $r$ siblings have the same type and each has $s$ vertices. Fix an isomorphism from each copy to a common reference copy. The number of possible patterns of $k$-lists on that reference copy is at most

    A(s) = binom(q,k)^s.

If $r>A(s)$, retain any $A(s)$ of these siblings and delete the rest. This choice uses only the graph, $h$ and $k$. It preserves the property that every list assignment admits a fractional packing.

In one direction, the property is hereditary under induced subgraphs. Extend any assignment arbitrarily to the discarded vertices and then restrict the resulting distribution. For the other direction suppose the smaller graph has the property, and fix any assignment on the larger graph. Normalize it to $[q]$. Permute the whole sibling copies so that one occurrence of every list pattern is among the retained copies. This permutation is a graph automorphism fixing the shared ancestors and every vertex outside the sibling group. Restrict the permuted assignment to the smaller graph and take a fractional packing there. In each sampled proper colouring, fill each deleted subtree by copying the selected colours from a retained subtree with the same pattern using the fixed isomorphisms. Distinct sibling subtrees have no edges between them. Every edge leaving a deleted subtree goes to a fixed strict ancestor, and the representative has exactly the same adjacency and endpoint lists. Thus each extended colouring is proper. Each copied colour has probability $1/k$, including when several deleted subtrees copy the same representative. Undo the initial permutation and palette renaming. This supplies the required distribution for the original assignment.

For correspondence covers, number the $k$ slots at every vertex arbitrarily. If partial edge matchings are allowed, there are

    M(k) = sum_{i=0}^k binom(k,i)^2 i!

possibilities for one edge matching. At each vertex record the matching to each adjacent strict ancestor, in order of ancestor depth, with the slot at the lower end listed first. At most $h-1$ such matchings occur per vertex. Delete excess copies using $A(s)=M(k)^{(h-1)s}$. A pattern now includes every matching on internal edges and on edges from the copy to its strict ancestors. The slot-copying proof applies without a palette, and in particular respects the fixed slot numbering at the ancestors. The bound remains valid if the cover definition uses only perfect matchings.

## Size, construction and exact decision

Add one artificial common parent to all roots purely for grouping them. It has no graph vertex, list or incident graph edge. Process siblings from the leaves up, recomputing their rooted types after deleting lower copies. At every step apply the preceding equivalence to the current graph. Every step preserves the universal property, including the grouping step at the artificial parent.

For an explicit bound let $b=2^h$, take $s_1=1, u_1=b$, and iterate up to $j=h-1$. Here $s_j$ bounds the size of a retained subtree of height at most $j$, and $u_j$ bounds the number of possible unassigned rooted types at its given depth. A node has at most $b$ possible ancestor records. Its children have at most $u_j$ types, each repeated at most $C=H_k(h-1)$ times since $H_k(t+1)-H_k(t)=(k-1)(k^t-1)\ge0$. At the artificial parent each type needs just one copy. Consequently the following bounds suffice.

    s[j+1] = 1 + u_j C s_j
    u[j+1] = b (C+1)^u_j
    |V(kernel)| <= u_h s_h.

At a fixed depth each type can be stored as its ancestor record and a vector of capped child-type counts. Reading the input children once suffices to retain the first allowed representatives. Finite tables or a deterministic trie on these bounded vectors assign type identifiers. Thus all bookkeeping costs at most a computable function of $h,k$ times input size. This bound is for existence and complexity. It does not suggest constructing a table with an entry for every possible type in advance.

On the kernel enumerate its $k$-list assignments over $[q]$, or its edge matchings for the correspondence version. For each assignment enumerate every proper colouring $\sigma$. Solve the following rational feasibility problem, with one variable $p_\sigma$ per colouring.

    p_sigma >= 0,   sum_sigma p_sigma = 1,
    sum_{sigma: sigma(v)=a} p_sigma = 1/k   for every vertex v and each allowed a.

All sets and arithmetic data here have computably bounded size in $k,h$. A rational linear-programming algorithm suffices. Alternatively, enumerate affinely independent subsets of colouring incidence vectors and test membership of the uniform vector in their convex hull by rational elimination. The universal test passes exactly when every enumerated assignment passes. The cut-off for the scan over $k$ follows from the published fact that the fractional correspondence packing number is at most $d$, which also bounds the ordinary fractional list invariant. [Cambie and Cames van Batenburg, Theorem 2.2](https://doi.org/10.1002/jgt.70048)

An elimination forest need not be part of the input. An ordinary undirected depth-first search gives a forest with all graph edges going between ancestors and descendants. Its height $h$ is at most $2^d-1$, because every tree path from a search root to a descendant is a simple path in $G$. In any height-$d$ elimination forest a simple graph path either stays in one child subtree or meets the root and visits at most two child subtrees. Induction bounds its vertex count by $2(2^{d-1}-1)+1=2^d-1$. Also $d \le h$ by definition. Scan all $1 \le k \le h$ in order and return the least passing value. This needs neither the exact value of $d$ nor an assumption about monotonicity. On nonempty edgeless graphs it returns 1.

Hereditary properties on graphs of bounded treedepth already have finite sets of forbidden induced subgraphs, by well-quasi-ordering. For each separately fixed depth this implies a polynomial decision procedure with the forbidden graphs hard-coded. The deletion bounds above specify a uniform computable kernel, including how to test it. The proof gives no analogous bound in terms of treewidth or pathwidth alone, because graphs of bounded pathwidth can contain arbitrarily long paths. [Distributed Model Checking on Graphs of Bounded Treedepth](https://link.springer.com/article/10.1007/s00453-025-01349-1)

There is also a constructive route through earlier work. Nešetřil and Ossona de Mendez studied small cores at bounded treedepth. Madelaine's Theorem 3.4 gives a size bound for a colour-preserving retract of a structure that already carries its colours. Once the palette has been bounded, encode each list as a vertex type, or each finite matching as an edge type. Pulling back a packing along such a retract shows that a failing decoration already fails on a bounded induced subgraph. This supplies another route to an obstruction search. The sibling rule above instead selects a particular induced subgraph directly from the input graph. The selected vertices preserve the universal yes-or-no answer at the tested size. They need not preserve the answer for each unchanged assignment restricted to them. For example, the checker constructs a two-list assignment on $K_{2,8}$ whose retained restriction packs while the full assignment does not. The separating argument permits moving a failing set of copies onto the retained positions. The recurrence states how many copies suffice. [Nešetřil and Ossona de Mendez](https://iti.mff.cuni.cz/series/2004/179.pdf) · [Madelaine, Theorem 3.4](https://arxiv.org/pdf/0904.2521#page=14)
