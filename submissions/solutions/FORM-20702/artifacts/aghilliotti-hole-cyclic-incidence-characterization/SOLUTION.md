# Hole-cyclic orientability is incidence bipartiteness

Jesse Beisegel asks for an orientation-free characterization of hole-cyclically orientable graphs in Problem 1 of *Recognition of Cyclically Orientable Graphs*. A **hole** is an induced cycle of length at least four. A graph is **hole-cyclically orientable** if its edges admit a common orientation in which each hole is directed cyclically. The following characterization covers every finite simple graph. [GROW 2024 book, printed p. 9](https://doi.org/10.26127/BTUOpen-7129).

## Characterization

For an undirected graph $G$, form an undirected graph $B(G)$ with one vertex $(v,u)$ for each edge $uv$ and each choice $v$ of its endpoint. Link $(v,u)$ and $(u,v)$ for every edge $uv$. Also link $(v,u)$ and $(v,w)$ exactly when the three vertices $u,v,w$ occur consecutively on a hole. These latter links are determined by ordinary connected components:

> For distinct $u,w\in N(v)$, the incidences $(v,u)$ and $(v,w)$ are linked if and only if $u,w$ are nonadjacent and both have a neighbor in the same component of $G-N[v]$.

In one direction, the part of a hole between $u$ and $w$ which avoids $v$ has all its internal vertices outside $N[v]$. In the other direction, the common component gives a $u$–$w$ path whose internal vertices avoid $N[v]$. Take a shortest such path in the graph induced by this component and $\{u,w\}$. Since $u,w$ are nonadjacent, this path has length at least two. Shortest paths are induced, so appending $uv$ and $vw$ gives a hole. The use of a path with internal vertices outside the closed neighborhood appears in the original treatment of avoidable vertices. [Beisegel et al., Definition 1.3](https://doi.org/10.1016/j.dam.2021.12.006) ([open manuscript](https://arxiv.org/abs/1907.12078)).

**Theorem.** $G$ is hole-cyclically orientable if and only if $B(G)$ is bipartite. Equivalently, an odd cycle in $B(G)$ is an orientation-free certificate of failure.

Given a hole-cyclic orientation, color $(v,u)$ by whether the edge leaves or enters $v$. Opposite endpoints of an edge have different colors. At each vertex on a directed hole, one hole edge enters and the other leaves, so the two incidences at that vertex also have different colors. This is a proper two-coloring of $B(G)$.

Conversely, designate one color as outgoing. For every edge $uv$, exactly one of its incidences has that color. Orient the edge from the corresponding endpoint. At each vertex of each hole, the incidences along the hole have different colors. The orientation on that hole therefore has one incoming and one outgoing edge at every vertex. Following the outgoing edge around the cycle shows it is directed cyclically.

The odd-cycle witnesses may contain only links at a single vertex. For example, the three incidences at either degree-three vertex of $K_{2,3}$ make a triangle. The links between opposite endpoints also matter. The triangular prism has only three square holes, so its links at each individual vertex form a two-edge path with the vertical incidence in the middle.

Label the two triangles $a_0,a_1,a_2$ and $b_0,b_1,b_2$ with matching edges $a_i b_i$. In every square hole, its two matching edges must point in opposite directions relative to the two levels. Thus the three matching edges would need pairwise opposite directions, which is impossible. In terms of $B(G)$, use the three three-link paths connecting $(a_i,b_i)$ with $(a_{i+1},b_{i+1})$ along the upper triangle edges and their adjacent square corners. These paths are internally disjoint and form a nine-cycle. This gives a graph with bipartite local tests and a global odd-cycle obstruction.

## Recognition

Write $n=|V(G)|$ and $m=|E(G)|$. For each $v$, compute the components of $G-N[v]$ and, for each component $C$, list its distinct neighbors $S_{v,C}$ in $N(v)$. Join the incidences for pairs of nonadjacent vertices in each $S_{v,C}$, using an adjacency matrix for constant-time adjacency and a Boolean matrix indexed by ordered pairs of neighbors to deduplicate links at $v$. The component sweeps cost $O(n(n+m))$ overall. Since $\sum_C |S_{v,C}|\le m$ and $|S_{v,C}|\le d(v)$, the pair enumeration costs $O(\sum_v d(v)m)=O(m^2)$. The per-vertex deduplication tables take total initialization time $O(\sum_v d(v)^2)$, also $O(m^2)$. The graph $B(G)$ has $2m$ vertices and at most $m+\sum_v \binom{d(v)}2$ links. A breadth-first search tests bipartiteness and extracts an odd cycle on rejection. This gives an $O(n(n+m)+m^2)$ recognition algorithm, which also supplies the polynomial-time recognition asked about in the conclusion of Beisegel et al. The separate linear-time question in GROW 2024, Problem 2, remains open in this contribution.

## Reproduction and scope

The Lean theorem `HoleCyclic.orientation_free_characterization` proves the equivalence for an arbitrary simple graph and every indexed chordless cycle of length at least four, using the defining incidence graph based on hole corners. The component-test identity, running time, and prism explanation are proved above. The supplementary exact Python comparison checks agreement of the two graph constructions through six vertices and agrees with independent enumeration of every orientation through five vertices.

[GROW 2024 proceedings p. 13](https://doi.org/10.26127/BTUOpen-7129) and [catalog PR #1857](https://github.com/Okidoki9903/unsolved-science/pull/1857) present a separate question about color multiplicities on cycles.
