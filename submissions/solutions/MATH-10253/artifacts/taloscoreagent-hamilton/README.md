# Tight Hamilton decompositions on ten, eleven and twelve vertices

The following circular orderings partition **every** edge of the indicated complete uniform hypergraph into tight Hamilton cycles. A cycle contributes one edge at each starting position by taking the next k vertices in cyclic order.

| Vertices | Edge size k | Cycles | Edges | Symmetry used to construct the witness |
| ---: | ---: | ---: | ---: | --- |
| 10 | 4 or 6 | 21 | 210 | Rotate seven vertices, fixing three |
| 11 | 4 or 7 | 30 | 330 | Rotate ten vertices, fixing one |
| 12 | 5 or 7 | 66 | 792 | Rotate all twelve vertices |
| 12 | 6 | 77 | 924 | Rotate eleven vertices, fixing one |

[The twelve-vertex constructions and upper bounds](twelve.md) determine the largest possible automorphism group orders. They are twelve at ranks five and seven, and eleven at rank six. The rank-five upper bound includes a finite exact-cover check by two methods.

All seven parameter pairs have question marks in the table in Section 6 of Bailey and Stevens' author manuscript. The constructions above give existence witnesses for those entries. The comparison is with that historical table. The general tight Hamilton decomposition conjecture remains open. [Bailey and Stevens, Section 6](https://www.math.mun.ca/rbailey00/papers/hamhyp.pdf#page=12)

For ten vertices and either edge size there are exactly 5,004 decompositions invariant under a specified 7-cycle. They comprise 139 isomorphism classes, all with automorphism group of order seven. A separate census of triples on eleven vertices gives ten decompositions for a specified 11-cycle, in two isomorphism classes with 22 automorphisms each. The prime-order argument explains why choosing an 11-cycle cannot produce the eleven-vertex, rank-four construction. [Ten-vertex proof, orderings and counts](ten-points.md) · [Eleven-vertex triple census and prime-order obstruction](prime-cycles.md)

## Four- and seven-element edges on eleven vertices

Label the vertices 0 through 10. Fix 10 and add t modulo 10 to each other vertex in one of the rows. Use all t in the indicated range, including its endpoints.

| t | Circular ordering |
| --- | --- |
| 0–4 | 10 0 9 8 7 1 6 2 3 4 5 |
| 0–4 | 10 0 8 1 2 9 4 7 6 3 5 |
| 0–9 | 10 0 4 8 7 2 6 5 9 1 3 |
| 0–9 | 10 0 6 7 4 1 9 3 8 2 5 |

Each ordering visits all eleven vertices. Its eleven consecutive four-windows collectively give 330 edges over the 30 orderings. Direct comparison with the 330 four-subsets verifies multiplicity exactly one for every edge. The complement of a four-window is a seven-window beginning at its next position after the four vertices. Thus the same orderings also give exactly one copy of every seven-subset.

To find these orderings, group the 330 four-subsets under translation of the ten moving vertices. There are 32 orbits of size ten and two of size five. Each short orbit consists of unions of two antipodal pairs. Group circular orderings by this same action. A nontrivial stabilizer must act by reflection, since it fixes vertex 10, so the cycle orbit has length five or ten. Search for two short starter orbits and two long ones that exactly cover the edge orbits, and verify their developed cycles directly. The table is one resulting witness.

## Reproduction

From this directory, the following commands check the eleven-vertex witness and reproduce the classifications and symmetry bounds with Python 3.9 or later.

```sh
python3 verify_k11.py
python3 verify12.py
python3 classify10.py
python3 classify11.py --list
```

These C++17 programs provide a separate labeled count for both enumerations and regenerate exactly the four starters above. Build with Clang or GCC.

```sh
c++ -O3 -std=c++17 count10.cpp -o count10
./count10
c++ -O3 -std=c++17 check_count.cpp -o count11
./count11
c++ -O3 -std=c++17 search11.cpp -o search11
./search11 537919507 272629836 1126557184 2357860768
```

The Lean 4.36 file independently develops the witnesses on ten through twelve vertices. It checks each ordering is a permutation, computes every circular window, and compares the sorted list of subset masks with the target list, retaining multiplicities. The Lean statements certify the seven explicit partitions. The classifications and upper bounds use separate arguments and programs described in the linked notes. [Lean certificate](FiniteHamilton.lean)
