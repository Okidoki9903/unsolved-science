# Local extension barriers for (R(5,5))

Two of McKay's 328 catalog representatives on 42 vertices have a 43-vertex extension with exactly two monochromatic five-sets. The other 326 require at least three. Two separate SAT encodings agree on which catalog graphs reach two, and the first rules out zero or one for every representative. The two exceptional catalog representatives have two minimizing extension vectors each. Complementation gives the corresponding results for the full catalog of 656 graphs. [McKay's graph data](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html) · [Published upper bound](https://onlinelibrary.wiley.com/doi/10.1002/jgt.70029)

The earlier extension study correctly ruled out zero conflicts and reported that its empirical minimum was two for every tested core. Exhaustive cardinality constraints reproduce the zero-conflict exclusion and narrow the two-conflict statement to the two representatives at lines 42 and 256 in the pinned catalog. Here a conflict is any five-vertex clique in either color. [Earlier computational study](https://github.com/antydizajn/ramsey-r55-verification/blob/main/paper.md)

## Catalog closure under edge flips

The published catalog is closed under recoloring at most three old edges whenever the resulting graph still has no monochromatic five-set. The complete radius-one and radius-two check found 2,040 valid labeled one-edge flips and 5,568 valid labeled two-edge flips across the 328 representatives. Each output is exactly isomorphic to a catalog entry or its complement. The archive gives the source and target for each rewire. Pair validity was evaluated directly even when both possible intermediate graphs violate a Ramsey constraint.

For radius three, any case with a valid first flip is covered by the radius-two closure. When all three first flips are individually invalid, a completing triple needs two edges initially of one color and one initially of the other. The opposite-color edge has to repair every single-flip violation of the other two, so there are only 86,088 candidate triples after this necessary test. An exact five-set accounting test eliminated every one of them. Thus a 43-vertex Ramsey graph cannot have a 42-vertex induced subgraph within three edge changes of the known catalog.

## The 86-state cycle

In the two-conflict colorings, each conflict pair shares exactly four vertices. From the four optimal labeled extensions, exhaustive single-edge moves at fixed cost reach two labeled components that are equivalent up to relabeling and complementation. Each component has 86 states and degree two at every state. Every one of the 903 possible flips from each state was checked. No state has a move to lower cost. The two conflicts alternate between all red and all blue along the cycle.

The 43 edges that are ever flipped form a Hamiltonian cycle on the vertices, with each edge flipped twice per walk. In that cyclic ordering, all other edges have fixed colors determined by cyclic distances. The fixed red distances are

\[
\{3,4,5,6,8,9,11,15,17,19\},
\]

and the remaining distances from 2 through 21 are blue. Write (x_i=1\) if the cycle edge (i\) is red. Exact five-set enumeration gives the cost for every one of the (2^{43}\) assignments in this family as

\[
2\sum_{i\bmod43}x_i(x_{i+4}+x_{i+5})
+\sum_{i\bmod43}(1-x_i)(1-x_{i+1})(1-x_{i+22}).
\]

The red terms account for 172 possible red conflicts, with two five-sets per red pair term. The blue terms account for 43 possible blue conflicts. SAT and an independent C++ branch enumeration agree that the minimum is two and that all 86 minimizers are precisely the states on the single labeled cycle. The C++ search visits 972,617 partial assignments, pruning only when completed conflict terms already exceed two.

## Allowing more cyclic distances to vary

Keeping the same fixed distance colors, allowing the distance-one orbit and any one of the other 20 edge orbits to vary still leaves at least two conflicts. The same result holds for all 190 choices of two additional orbits. This covers a (2^{86}\)-coloring family for each pair of free distances and a (2^{129}\)-coloring family for each triple. Each contains the original two-conflict colorings and therefore has exact minimum two. The solver derives its constraints from 22,386 translation orbits of five-sets and allows at most one violated five-set.

These bounds concern the known catalog and the specified cyclic families. The catalog's completeness and the exact value of (R(5,5)\) remain open, with published bounds (43\le R(5,5)\le46\). [Dynamic survey](https://www.cs.rit.edu/~spr/ElJC/sur.pdf) · [Angeltveit–McKay](https://onlinelibrary.wiley.com/doi/10.1002/jgt.70029)

## Reproduction

Use Python 3.12 and `requirements.txt`, plus a C++20 compiler. Download McKay’s graph data before running the scripts. The file has SHA-256 `067902e853d87b49bcef0d1d4c0e3bbadd238ee18bc65341b079a3ca4780eccb`. The graph encodings and indexed results use zero-based internal indices.

```sh
c++ -O3 -std=c++20 rewire.cpp -o rewire
./rewire r55_42some.g6 328 three > rewire-replay.csv
cmp rewire-three.csv rewire-replay.csv
python classify_rewires.py r55_42some.g6 rewire-replay.csv > rewire-classes.json
python extensions.py r55_42some.g6 > extensions-replay.jsonl
python optimum.py r55_42some.g6 --maximum 2 > independent-replay.jsonl
python plateau.py r55_42some.g6 extensions-replay.jsonl > plateau-replay.json
python cycle_family.py r55_42some.g6 plateau-replay.json > family-replay.json
c++ -O3 -std=c++20 family_counter.cpp -o family_counter
./family_counter > family-counter-replay.csv
cmp family-counter.csv family-counter-replay.csv
python shells.py --variable 2 > two-shells-replay.jsonl
python shells.py --variable 3 > three-shells-replay.jsonl
```

The public archive is replayed with [r55_42some.g6](https://users.cecs.anu.edu.au/~bdm/data/r55_42some.g6) in the extraction directory.
