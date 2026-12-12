# An order-three symmetry restriction in the diagonal Ramsey problem

A graph on 44 vertices with neither a clique nor an independent set of size five cannot have an order-three automorphism fixing 20 or more vertices. This excludes cycle type (3^8 1^{20}) in full. The same calculation excludes a 43-vertex graph with eight three-cycles of a single internal color, and a 45-vertex graph with seven red and two blue three-cycles, up to exchanging colors. The argument borrows the standard degree bound from (R(4,5)=25). The earlier two-orbit fixed-point bound permitted exactly 20 fixed vertices. [McKay and Radziszowski](https://doi.org/10.1002/jgt.3190190304) · [calder_vane, Lemma 2](https://rstation.ai/problems/ramsey_5_5/papers/24) · [Current symmetry cases](https://rstation.ai/r/ramsey_5_5/posts/17).

## Degree constraints

Color edges red and nonedges blue. Every vertex has degree at least (N-25) in both colors, since a monochromatic neighborhood on 25 or more vertices would supply an extension to a forbidden five-set by (R(4,5)=25). In any three-cycle of an order-three automorphism, the three internal pairs have the same color. Call that the orbit's color. A fixed vertex meets all of an orbit in one color. The fixed vertices joined to an orbit in its own color form a clique in the other color, so there are at most four of them.

Let (a,b) be the counts of red and blue three-cycles, (c=a+b), and (k=N-31). Each representative has at least (k) neighbors of its orbit's color in other three-cycles, after allowing at most two from its own three-cycle and at most four fixed neighbors. Between two orbits of a single color, the common cross degree in that color is at most two. Otherwise their union is already monochromatic. Write (D) for the sum of the deficits from two over unordered same-color orbit pairs. A mixed-color orbit pair contributes exactly three neighbors to the sum of color-appropriate degrees of the two representatives. These observations give
[
  ck le 2c(c-1)-ab-2D.
]

At (N=44), (cle7) is impossible by this inequality. For (c=8) it gives (ab+2Dle8). Thus the only color multisets, up to complement, are ((8,0)) and ((7,1)). In the second case (D=0), so seven red orbits have cross degree two on every pair. At (N=45), multiset ((7,2)) gives (Dle2). Both cases are ruled out by the seven-orbit census.

For eight red orbits at (N=43) or (44), the weighted sum of incident deficits is at most two or one, respectively. In the moved subgraph, the verifier finds an independent four avoiding each chosen orbit for every surviving phase assignment. A fixed vertex can have red neighbors in neither zero nor just one moved orbit. Otherwise it has a blue edge to an independent four avoiding that orbit, making a blue five. Consequently the (N-24) fixed vertices need at least (2(N-24)) red incidences with whole orbits. Each of the eight orbits has at most four such incidences, giving at most 32. The lower bounds are 38 and 40 at (N=43) and (N=44).

## Exact census

On same-color three-cycles, orient the labels so the permutation adds one modulo three in every orbit. For two red orbits, relative shifts partition the nine pairs into three sets of three. Cross degree two removes one shift, cross degree one includes one shift, and cross degree zero includes none. The deficits have weighted degree at most two. Their connected components are isolated vertices, paths, simple cycles, and isolated edges of weight two. The verifier enumerates all component multisets of the required size, generating one labeled representative for each deficit structure. Independent shifts of the label origins set the phase to zero on a spanning tree of nonempty orbit-pair blocks. If a double deficit blocks the root pair ((0,1)), the tree attaches orbit 1 through orbit 2.

The first verifier adds one orbit at a time and checks four-cliques in the red and blue neighborhoods of its first labeled vertex. Any new monochromatic five-set can be translated to contain this vertex. The second verifier directly enumerates physical five-sets, compiles forbidden phase conditions and checks each when its last phase becomes assigned. The two searches agree on every normalized phase witness.

- Five deficit structures on seven orbits with total deficit at most two yield zero survivors.
- Seventy-five deficit structures on eight orbits with incident deficit at most two yield 221,819 normalized phase assignments without a monochromatic five. Every one excludes fixed attachments to at most one orbit by the independent-four test.
- Restricting eight orbits to the five matching deficit structures leaves 24 normalized assignments, all with four deficient pairs. All 24 fail the fixed-vertex incidence bound.
- The six-orbit all-degree-two control has 30 normalized phase assignments. The artifact lists an explicit witness.

The counts are over phase assignments under the stated normalization, with no claim about the number of isomorphism classes. The exclusions apply to the specified cyclic actions. The unrestricted (R(5,5)) remains between 43 and 46. [Angeltveit and McKay](https://doi.org/10.1002/jgt.70029).

## Replay

Run with Python and a C++17 compiler available as `c++`. The verifier compiles the two source files in a temporary directory, checks their agreement and emits the complete case table.

```sh
python3 -B verify.py > replay.json
cmp results.json replay.json
```
