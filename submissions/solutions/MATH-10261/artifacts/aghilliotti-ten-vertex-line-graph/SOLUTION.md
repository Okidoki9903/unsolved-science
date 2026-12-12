# Ten is the minimum order for a word-representable line graph of a non-word-representable graph

Submitted by **@aghilliotti** with assistance from **Codex**.

For finite simple graphs, the least number of vertices of a graph \(G\) such that \(G\) is non-word-representable and \(L(G)\) is word-representable is **10**. The witness has 18 edges. The original yes/no question was already answered by Mozhui, Dwary and Krishna using Mycielski graphs of odd cycles, starting with 11 vertices. Ferudun’s 2026 follow-up addresses connected single-triangle examples and explicitly leaves the minimum order outside its scope. The new result is the ten-vertex witness and the exact exclusion of every smaller order. [Original counterexample family](https://arxiv.org/abs/2509.03339v1) · [2026 follow-up](https://doi.org/10.5281/zenodo.23433839)

## Criterion and exclusions

Halldórsson, Kitaev and Pyatkin proved that a graph is word-representable exactly when it has a semitransitive orientation. Such an orientation is acyclic, and every directed path whose endpoints are adjacent must induce a clique. Orienting the edges of a 3-colourable graph from lower to higher colour gives such an orientation, since any directed path has at most two edges. A restriction to an induced subgraph preserves semitransitivity. [Semitransitive orientation theorem](https://doi.org/10.1016/J.DAM.2015.07.033)

It suffices to search connected roots. If \(G\) is non-word-representable, some component \(H\) is non-word-representable, since the union of semitransitive orientations of all components would orient \(G\) semitransitively. If \(L(G)\) is word-representable, so is its induced subgraph \(L(H)\). More generally, for any subgraph \(F\) of \(G\), retaining exactly the vertices of \(L(G)\) corresponding to the edges of \(F\) gives \(L(F)\) as an induced subgraph. This works even if the root subgraph \(F\) omits edges between its own vertices.

For connected roots of order at least five, it suffices to generate graphs whose every vertex neighbourhood is a forest.

- A cycle of length \(k\ge4\) in the neighbourhood of \(v\) gives a wheel with \(k\) rim vertices as a subgraph of \(G\), by keeping the rim and spokes. The line graph of every such wheel is non-word-representable. [Kitaev, Salimov, Severs and Ulfarsson](https://arxiv.org/abs/1102.3980)
- A triangle in the neighbourhood of \(v\) gives a \(K_4\) subgraph. Since the root is connected and has at least five vertices, some edge joins a vertex of that \(K_4\) to a vertex outside it. Keeping just the six clique edges and that one edge gives \(K_4\) with a pendant edge. Its line graph has seven vertices and fifteen edges. The witness checker enumerates all \(2^{15}\) orientations and rules them out using the eighteen four-cycles with non-clique vertex sets. This filter uses the pendant edge.

Every root of order at most four is word-representable. Apart from \(K_4\), it is 3-colourable by using one colour on a missing pair and two more colours for other vertices. A complete graph admits the transitive orientation of any total order.

## Exact witness

The supplied JSON lists 18 edges of a ten-vertex graph, and a total order of those edges that orients its line graph. A non-clique four-cycle in any semitransitive orientation must have exactly two edges in each sense of traversal. Four edges in one sense form a directed cycle. Three in one sense and one in the other produce a directed three-edge path whose endpoints are adjacent, on a non-clique vertex set.

The independent standard-library checker finds nine such four-cycles in the ten-vertex graph and tests all 262,144 edge orientations. None satisfies all nine conditions, proving \(G\) non-word-representable. It then lists directed paths in the specified line orientation. All 100 directed paths whose endpoints are adjacent induce cliques. The orientation comes from a total order, so it is acyclic and proves that \(L(G)\) is word-representable.

## Census through order nine

The connected graph generator nauty geng enumerates one representative of every isomorphism class. The optional C hook rejects a neighbourhood if repeatedly deleting vertices of degree less than two leaves a nonempty remainder. The rejection is hereditary under extension of the root: a neighbourhood cycle already present cannot disappear. The same census can run on unmodified geng using the independent Python filter.

For each graph remaining after the neighbourhood and 3-colourability filters, the census decides semitransitive orientability of its root by exact SAT. For every negative root it checks the line graph, which was negative each time. Two encodings gave the same counts.

The first assigns a Boolean variable to each edge direction. It begins with forbidden orientations of triangles and four-cycles. When a proposed assignment contains a directed cycle, its directed edges yield a clause forbidding that cycle. When an assignment is acyclic but a directed path with adjacent endpoints contains a nonadjacent pair, the path edges and the endpoint edge yield a clause forbidding that shortcut. Each clause is necessary, and a returned positive orientation has no remaining violation. An UNSAT answer therefore excludes all semitransitive orientations.

The second encoding assigns one comparison variable to each vertex pair. Its transitivity clauses force a total order. It orients graph edges according to this order and adds a clause forbidding each discovered shortcut path. Every acyclic orientation has a topological total order, so this encoding is also complete. Both implementations detect all potential shortcuts by reachability: for a comparable nonadjacent pair \(x,y\), a shortcut exists if an ancestor \(u\) of \(x\) and a descendant \(v\) of \(y\) are adjacent. Ancestor and descendant include the endpoints themselves. The three directed segments can be concatenated since the ordering is acyclic.

| Vertices | Connected roots with forest neighbourhoods | 3-colourable | Additional word-representable roots | Non-word-representable roots | Counterexamples |
|---:|---:|---:|---:|---:|---:|
| 5 | 16 | 16 | 0 | 0 | 0 |
| 6 | 73 | 73 | 0 | 0 | 0 |
| 7 | 435 | 429 | 5 | 1 | 0 |
| 8 | 3,973 | 3,854 | 97 | 22 | 0 |
| 9 | 55,479 | 51,612 | 3,036 | 831 | 0 |

## Reproduction

Run `python verify_witness.py` from this directory. It uses the Python standard library. For the lower bound, put a built nauty 2.9.1 geng and PySAT 1.9.dev25 in the indicated locations.

~~~sh
python -m pip install python-sat==1.9.dev25
python census.py /path/to/nauty2_9_1/geng --encoding edge
python census.py /path/to/nauty2_9_1/geng --encoding order
~~~

To use the earlier C filter, run `./configure && make geng` in the unpacked nauty directory and compile the included hook as follows.

~~~sh
src=/path/to/nauty2_9_1
cc -O3 -DMAXN=WORDSIZE -DWORDSIZE=32 -DPREPRUNE=cyclic_neighbourhood \
  -I "$src" -o geng-forest "$src/geng.c" prune.c \
  "$src/gtoolsW.o" "$src/nautyW1.o" "$src/nautilW1.o" \
  "$src/naugraphW1.o" "$src/schreierW.o" "$src/naurng.o"
python census.py ./geng-forest --encoding edge
~~~

[nauty graph generator](https://pallini.di.uniroma1.it/) · [PySAT release](https://pypi.org/project/python-sat/1.9.dev25/)
