# A sharp 32-cycle bound for abelian lifts above small covers of the Petersen graph

**Theorem.** Let Y be any connected one-, two-, or three-sheeted cover of the Petersen graph. Every abelian voltage lift of Y contains a simple cycle of length 4, 8, 16, or 32. The upper endpoint 32 is attained already by a connected cyclic lift of a two-sheeted cover.

Consequently the same four lengths suffice for every connected regular Petersen cover whose deck group contains an abelian subgroup of index at most three. The subgroup can be nonnormal. This is a restriction on counterexamples to Erdős problem 64. The full minimum-degree-three conjecture remains open. [Problem 64](https://www.erdosproblems.com/64)

## Why this covers nonabelian groups

Let X be a connected regular cover with deck group G and A an abelian subgroup. Taking the quotient by the free action of A gives the cover X/A of the Petersen graph with [G:A] sheets. Over X/A, the original graph is a regular abelian cover, hence is described by abelian edge voltages after choosing fiber origins. Apply the theorem to X/A. More generally, if this criterion holds for G/N with N a finite normal 2-subgroup, then the original G-cover still contains a power-of-two cycle: lift the guaranteed simple cycle from X/N. It closes after a number of laps equal to the order of its N-voltage, a power of two, and it is simple until that last return. This last extension does not preserve the bound of 32.

## Exhaustion of quotient graphs

Use the outer pentagon numbered 0 through 4, its five spokes to vertices 5 through 9, and the inner pentagram. Orient edges in increasing vertex order. Choose the tree of all spokes and the path 0,1,2,3,4. The other six edges in lexicographic order are the chords. For a d-sheeted cover, relabel the fibers along the tree so that every tree permutation is the identity. The chord permutations can now be any ordered six elements of the symmetric group on d letters. Connectedness is equivalent to transitivity of the generated permutation group.

The file `census.py` enumerates these tuples. It groups them under base automorphisms and simultaneous renumbering of sheets. The base automorphisms are found by a bijection search testing adjacency. After each base automorphism the code normalizes the tree again by multiplying the edge permutations along root paths. Each reduction step is an explicit cover isomorphism. Extra abstract graph isomorphisms are unnecessary. The final counts can also be checked before symmetry reduction. All but the zero assignment are transitive for two sheets. Among the 6⁶ assignments for three sheets, an intransitive action fixes a point; inclusion-exclusion gives 3·2⁶−2 such assignments.

| Sheets | Connected chord assignments | Representatives | Proof nodes | Leaves | Maximum depth |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 1 | 31 | 21 | 3 |
| 2 | 63 | 5 | 86 | 59 | 5 |
| 3 | 46,466 | 133 | 1,759 | 1,217 | 5 |

## The certificate checked for each representative

Assign arbitrary elements of an abelian group to the oriented quotient edges, reversing sign on reversal. The oriented incidence vector of a path evaluates to its voltage. A zero-voltage simple quotient cycle lifts to a simple cycle of the same length.

Suppose a theta consists of three internally disjoint paths A,B,C from s to t whose lengths sum to 8 or 16. Write a,b,c for their voltages. If these are pairwise distinct, the lifted walk

    A B⁻¹ C A⁻¹ B C⁻¹

is a simple 16- or 32-cycle. It closes by commutativity. At s its three sheet coordinates before closure are 0, a−b and c−b; at t they are a, a−b+c and c. Both triples have distinct entries. The two traversals of each path, oriented in the same direction, differ by a fixed nonzero translation, and different paths have disjoint interiors. This proves simplicity.

To avoid that cycle, at least one of three simple quotient cycles must have zero voltage, corresponding to a−b, a−c or b−c. Each internal proof node branches on these three equalities. At a leaf the audit exhibits a quotient cycle of length 4, 8 or 16 whose oriented incidence vector is an integer signed sum of the assumed zero vectors. Its voltage is zero. The proof uses coefficients from {−1,0,1} and no division, and thus works for arbitrary abelian groups including torsion.

The generator uses packed integers to index possible witnesses. The audit decodes every incidence vector actually used into ordinary integer coordinates, checks that each leaf is a directed simple cycle, checks that each branch consists of exactly the three cycles of a theta with the stated length, and verifies every leaf identity coordinate by coordinate. An incomplete search for candidate thetas would not invalidate a completed tree of this form.

## Why 32 cannot be replaced by 16

Take the connected two-sheeted quotient whose chord flips are (1,1,0,1,0,1). Number each lifted vertex 2u+j with j=0,1. Assign the 30 voltages in `sharpness.json` to the lexicographically ordered edges, oriented from smaller to larger endpoint, modulo 193. The resulting cyclic lift has 3,860 vertices. The checker verifies connectivity and prints a certificate with a specific simple 32-cycle.

To exclude every shorter power-of-two cycle, enumerate the oriented, based, cyclically nonbacktracking closed walks of lengths 4, 8 and 16 in the two-sheeted quotient. There are respectively 0, 480 and 139,680. Up to reversing the overall sign their voltage vectors give 3,860 distinct integer forms, every one nonzero modulo 193 for the specified edge labels. Thus no such walk closes in the cyclic lift. A simple cycle in a cover always projects to a cyclically nonbacktracking closed walk of the same length.

Sharpness also holds inside the **regular** deck-group statement. Take the regular monodromy cover of the Petersen graph associated with this 3,860-vertex tower. Its monodromy acts on two blocks of 193 fiber positions. Each individual edge permutation swaps or preserves the two blocks and acts on the cyclic coordinate by a translation depending on the original block. The kernel of the block action therefore embeds in the abelian group (ℤ/193ℤ)² and has index two. Direct enumeration of the six normalized chord permutations gives monodromy order 74,498, so its regular Petersen cover has 744,980 vertices. The regular monodromy cover maps to the tower. Since the tower has no cyclically nonbacktracking closed walks of the three excluded lengths, the regular cover cannot have them either. The upper-bound theorem forces a 32-cycle there.

## Reproduce

Run these commands from this directory with standard Python 3.

```sh
python3 audit.py
python3 sharpness.py
```

The first command reads the three supplied certificate trees and checks every class. The second reconstructs the explicit example and verifies the four cycle statements. To regenerate the trees in a fresh copy, remove the corresponding `certificates-D.json` files in that copy and run `python3 certificates.py D` for D = 1, 2, 3.

The earlier Petersen abelian-cover result established lengths 8 or 16 on the Petersen base. Exoo's work uses the shortest balanced voltages to bound abelian-lift girth; a girth bound on its own does not specify a power-of-two cycle. The computation here changes the base by exhausting its low-degree covers and provides a sharpness construction. Ducoffe and Dumitru studied bounded graph orders, whereas this bound applies to unbounded graph orders with the indicated covering structure. [Prior Petersen result](https://github.com/Okidoki9903/unsolved-science/pull/3353) · [Exoo](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v11i1n2/pdf) · [Ducoffe and Dumitru](https://arxiv.org/abs/2609.28594)
