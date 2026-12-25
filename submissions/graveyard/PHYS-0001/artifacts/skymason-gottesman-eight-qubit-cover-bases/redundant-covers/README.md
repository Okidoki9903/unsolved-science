# Redundant Gottesman checks give a connected distance-five family

For every integer $m\geq5$, the six check roles below define a binary stabilizer code with parameters `[[8m, 2m+1, 5]]`. Each check acts on six qubits. Each qubit appears in at most six checks. The smallest member is `[[40,11,5]]`. A five-site logical keeps the distance constant as the number of sheets grows. PHYS-0001 asks for growing distance and a circuit-level threshold. This construction leaves those conditions open. At 40 qubits even independent local Clifford conjugations and qubit permutations cannot convert the stabilizer into CSS form.

The seed is the established eight-qubit Gottesman code. The generator order in the census follows the display in equation (1) of its [Error Correction Zoo entry](https://errorcorrectionzoo.org/c/stab_8_3_3). See also [Gottesman's 1996 paper](https://arxiv.org/abs/quant-ph/9604038).

## Construction

Number base qubits from 0 through 7 and sheets from 0 through $m-1$. Physical qubit `m*q+t` denotes $(q,t)$. In check $(i,t)$, put the Pauli from row $i$, column $q$, on $(q,t+v_{iq}\bmod m)$. A dot marks an absent incidence.

| Pauli row | q0 | q1 | q2 | q3 | q4 | q5 | q6 | q7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| XYYXZIIZ | 0 | 0 | 0 | 0 | 0 | . | . | 0 |
| ZXIZXIZZ | 0 | 1 | . | 1 | 0 | . | 0 | 2 |
| YZXIZZIY | 0 | 2 | 0 | . | 1 | 0 | . | 2 |
| XZIYXYIX | 0 | -1 | . | -1 | 2 | 1 | . | 2 |
| ZYZIYIYY | 0 | -1 | 0 | . | -2 | . | -4 | -2 |
| YXIIYXXX | 0 | -1 | . | . | 0 | -1 | -3 | -1 |

For every base check pair, `family.py` lists the integer differences of the voltages at its locally anticommuting sites. Each difference occurs an even number of times. Reducing modulo $m$ therefore gives commuting checks at all sheets. Zero-voltage incidences form a connected spanning subgraph and an additional incidence has voltage 1. Its fundamental cycle generates the full sheet group. The incidence graph is connected for every $m$.

### Logical dimension

Write the six rows as a $6\times16$ symplectic matrix over the Laurent polynomial ring `GF$2$[x,x^-1]`, ordered by the eight X coordinates and then the eight Z coordinates. Every nonzero binary coordinate becomes the monomial with its incidence voltage as exponent. Multiply each row by a power of $x$ so its smallest exponent is zero. At $x=1$ the matrix has rank five, so every maximal minor is divisible by $x+1$. Its minor on zero-based columns `[0,1,2,3,6,7]` is exactly $x^6(1+x)$. The Laurent Smith factors are therefore five units and $x+1$. In the quotient by $x^m-1$, multiplication by $x+1$ has one-dimensional kernel for every $m$, including even $m$. Thus there are $6m-1$ independent checks and $k=2m+1$.

### Distance

A five-site logical on the integer cover has Pauli letters $X,Y,X,Y,Z$ at $(0,0),(2,0),(2,1),(3,1),(6,-3)$ respectively. Direct integer-sheet parity checks verify that it commutes with every check. Summing the Pauli labels at each base site gives `XIZYIIZI`, outside the base stabilizer. Every lifted stabilizer projects into the base stabilizer, so the reduction of this word remains logical for every $m$.

For $5\leq m\leq17$, the direct checker enumerates the syndrome of every error of weight zero, one, or two. They are all distinct. Every nonidentity Pauli of weight at most four is a product of two such errors, so none can commute with all checks. At $m=5$ the count is 7,141 distinct syndromes. At $m=17$ it is 83,029.

The same lower bound holds for every $m>16$. Take any nonzero commuting Pauli of weight at most four. At each physical check, pair its locally anticommuting incidences. These pairs form edges of a graph on its support. Each connected component commutes separately. Choose one nonempty component. Along any edge the two sheet labels differ by a specified integer of absolute value at most four, the maximum span in a check role. Assign integer labels along a spanning tree. A remaining edge gives a discrepancy divisible by $m$, with absolute value at most four times the number of vertices, at most 16. Every discrepancy vanishes. Distinct physical sites with a common base qubit remain distinct upon reduction to 17 sheets since their sheet difference along a tree path has absolute value at most 12. The paired incidences then give a nonzero commuting Pauli of weight at most four at $m=17$, contradicting its exhaustive syndrome check.

At $m=1,2,3,4$ the distances of this particular assignment are $3,3,3,4$. The exact parameters for $m\geq5$ establish constant rate above 25% and bounded distance.

### Test for local Clifford equivalence to CSS

Let $S$ be the stabilizer as a binary vector space. For every physical qubit let $L_q\subset S^*$ be the span of the two coordinate functionals extracting its Pauli X and Z components. Here every such space is two-dimensional. A local Clifford transformation changes the basis of this line, and a physical permutation reorders the lines. For a CSS presentation, the dual stabilizer splits into the two dual subspaces corresponding to X and Z checks. Projection onto one summand preserves every $L_q$ and has rank one on it. At $m=5$, solving the binary linear equations $T(L_q)\subseteq L_q$ on 29-by-29 endomorphisms gives rank 840 on 841 variables. The only solutions are zero and the identity. This excludes a CSS presentation under independent local Cliffords and permutations for the 40-qubit instance.

## Six-row cover census

There are 28 distinct weight-six elements in the base stabilizer. Exactly 299,264 unordered six-element subsets span it. The group of binary linear maps permuting the eight site syndrome lines has order 168 and partitions the spanning subsets into 1,808 orbits. Each map permutes physical qubits and acts by an invertible two-coordinate map on each local Pauli space, hence by a local Clifford action. The code enumerates this group by the images of a five-element vector basis, then counts the orbits.

Every source triple that commutes with the base checks is a logical. The 56 such triples have three different base sites. Every physical weight-three logical projects to one of them. A projection of weight one or two would contradict the base distance and the absence of base stabilizers below six. At zero projection, a pair of equal letters on different sheets of one site is detected individually by any check role locally anticommuting with that letter. Three distinct physical sites with zero projection must all lie over the same base site with X, Y and Z, and a check role touching that site detects its two locally anticommuting letters on distinct sheets. The same argument excludes physical weight one and two. Each base row therefore pairs zero or two of the three relevant incidences. A triple lifts exactly when these pair constraints give consistent sheet differences around every cycle. The physical projection of such a lift certifies its logical status.

For connected double covers, fixing voltages to zero on a spanning tree leaves 23 binary variables. For each pair of check roles, the sum of relative voltages over their locally anticommuting sites is zero. This is necessary and sufficient because the number of overlaps at each of the two possible relative sheets must be even. On every spanning presentation these linear equations leave nine free variables, hence 511 connected voltages. Across all 152,923,904 presentation/voltage pairs, exactly 84 have distance four. These are one orbit of 84 presentations with a single voltage on each, all yielding `[[16,5,4]]`. The remaining 152,923,820 have distance three. This count is for presentations and voltages, which can represent equivalent codes.

For odd prime sheet counts, the relative shifts at a pair of check roles must have even multiplicity at every residue. Two locally anticommuting sites impose one equality. Four sites allow three pairings. The C++ replay enumerates all these choices, prunes a branch only if its linear conditions already force a weight-three logical, solves the remaining linear systems, and deduplicates nonzero voltages up to global multiplication by a unit on the sheets. A nonzero gauge-fixed prime voltage gives a connected cover. The displayed odd-sheet counts use one representative presentation per orbit and projective voltages.

| Sheets | Projective voltages surviving weight three | Exact distance four | Exact distance five |
|---:|---:|---:|---:|
| 3 | 500 | 500 | 0 |
| 5 | 5,679 | 5,675 | 4 |
| 7 | 15,552 | 15,535 | 17 |

All 500 three-sheet survivors encode seven qubits. All 5,679 five-sheet survivors encode eleven. The 17 seven-sheet distance-five survivors encode fifteen. For seven sheets, a four-site source logical witnesses distance four for 15,535 survivors. The other 17 receive direct physical checks. Larger sheet counts, general nonabelian covers and other redundant presentations remain separate questions.

## Replay

Python 3.10 or newer suffices for the family and the 40-qubit certificate. The full census also uses a C++17 compiler named `c++`, configurable through `CXX`. All generators, row ranks and distance checks use binary arithmetic. Pauli phases are immaterial.

```sh
python3 verify_instance.py phys0001_40_11_5.json
python3 family.py
python3 run_census.py
```

The instance JSON provides zero-based X and Z index lists, Pauli-string checks, and a five-site logical. `verify_instance.py` starts from those index lists. `family_results.json` contains the rank minors, the fixed logical and all finite checks used in the proof. `census_summary.json` gives the expected full replay totals. To generate a separate instance, run `python3 family.py instance 5` with the desired sheet count in place of 5. Some larger instances require more memory for the optional local Clifford test.
