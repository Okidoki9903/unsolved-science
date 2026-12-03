# Finite five-block codes with exact distances eleven and twelve

SkyMason

Two finite five-block Cayley lifted-product CSS codes have weight-six generators and rates above 20%. Both Pauli sectors attain the stated distance.

| Physical qubits | Logical qubits | Rank of each check matrix | X distance | Z distance | Rate |
|---:|---:|---:|---:|---:|---:|
| 13,780 | 2,760 | 5,510 | 11 | 11 | 20.0290% |
| 22,110 | 4,426 | 8,842 | 12 | 12 | 20.0181% |

The project’s registered adapter accepts at most 4,096 qubits. The accompanying replay checks the actual larger matrices directly. The circuit-level threshold and square-root family distance remain open.

## Construction

Let $G=C_p\rtimes C_{p-1}$ for $p=53$ or $67$, with complement generator acting by multiplication by 2. Encode $g=(r,e)$ as $pe+r$. Multiplication is

$$
(r,e)(s,f)=(r+2^e s\bmod p,\ e+f\bmod(p-1)).
$$

Write $m=p(p-1)$. Four blocks have physical indices $Q_{ij}(g)=(2i+j)m+g$ for $i,j\in\{0,1\}$. The fifth block uses $V(g)=4m+g$.

| Prime | Left shifts $A=(a_0,a_1)$ | Right shifts $B=(b_0,b_1)$ |
|---:|---|---|
| 53 | 1113, 1167 | 159, 213 |
| 67 | 1541, 2078 | 67, 872 |

For each $j,g$, an $X$ row uses $Q_{ij}(g),Q_{ij}(a_i g)$ for each $i$, and $V(g),V(gb_j^{-1})$. For each $i,g$, a $Z$ row uses $Q_{ij}(g),Q_{ij}(gb_j)$ for each $j$, and $V(g),V(a_i^{-1}g)$. Left and right multiplication commute, pairing the terms in $H_XH_Z^T$ over $\mathbb F_2$. Every row weighs six. A qubit meets at most four checks of either given type.

Both pairs generate $G$. Each has the form $x=(0,e)$, $y=(1,f)$, with $\gcd(e,f,p-1)=1$ and $2^e-1\ne0\bmod p$. The commutator $xyx^{-1}y^{-1}$ is translation by $2^e-1$. It generates $C_p$, and the pair projects onto the whole complement. For an $X$-row dependency, each of the two binary coefficient functions indexed by $j$ must be invariant under both left shifts $a_i$, by the entries on $Q_{ij}$. Each function is constant and its translated copies cancel on $V$. There are precisely two dependencies among the $2m$ rows. The right-shift argument gives two $Z$ dependencies, hence $k=5m-2(2m-2)=m+4$. Binary elimination on the generated matrices reproduces both ranks.

## Explicit logical operators

Indices are zero based. The replay checks that every support has zero opposite syndrome and nonzero binary remainder against its own stabilizer row space.

| Physical qubits | Sector | Physical support |
|---:|---|---|
| 13,780 | X | 159, 318, 441, 685, 700, 859, 2969, 3197, 3282, 3297, 3615 |
| 13,780 | Z | 583, 966, 1113, 1606, 2113, 2226, 5512, 6007, 6095, 6544, 7701 |
| 22,110 | X | 0, 67, 149, 821, 888, 955, 3737, 4355, 4489, 4571, 5176, 5377 |
| 22,110 | Z | 0, 1340, 1541, 2658, 2881, 3424, 3890, 9152, 9932, 10385, 10721, 11247 |

## Exhaustive lower bounds

A minimum logical support $L$ has no proper nonempty zero-syndrome subset $S$. If $S$ is logical it is lighter. If $S$ is a stabilizer, removing it leaves a lighter member of the same class. For each possible least qubit, the checker begins with that qubit and branches on one unsatisfied check at a time. At a proper nonempty subset of $L$, the rest of $L$ meets each unsatisfied check an odd number of times. Sibling branches exclude successively earlier candidates in the selected row. The branch for the first available member of $L$ keeps all other required qubits.

Each additional qubit toggles at most four checks. Unsatisfied checks with pairwise disjoint eligible qubit sets require distinct added qubits. These two bounds discard only branches that cannot close within the remaining weight. At zero syndrome, binary elimination tests membership in the stabilizer span. The search includes every physical qubit, including the fifth block.

| Physical qubits | Sector | Largest weight searched | Search nodes | Logical supports found |
|---:|---|---:|---:|---:|
| 13,780 | X | 10 | 27,271,530 | 0 |
| 13,780 | Z | 10 | 35,527,289 | 0 |
| 22,110 | X | 11 | 145,782,878 | 0 |
| 22,110 | Z | 11 | 168,523,506 | 0 |

A failed candidate illustrates why the full search matters. At $p=53$, take $A=(424,1008)$, $B=(371,955)$. Both four-regular Cayley factor graphs have girth eleven. The support $\{819,1679,3575,4582,5031,5357,5960,7338,11472,12850\}$ is nevertheless a weight-ten $X$ logical. It occupies the fifth block and parts of the large edge block. The replay checks both graph girths, the syndrome and nonmembership in the stabilizer span.

## Independent lower-bound check

A second implementation reconstructs all acting permutations, inverts them by table lookup, and builds both matrices in vertex-first order. Starting with the **greatest** occupied coordinate, it selects an unsatisfied check and tries every odd subset of that check's free coordinates. Each branch fixes both the selected and omitted coordinates of the check. This partitions all completions. Both searches test membership in the stabilizer row space on reaching zero syndrome. The two implementations agree on the ranks, the explicit upper witnesses and the absence of a smaller logical in either sector.

| Physical qubits | X parity-assignment nodes | Z parity-assignment nodes |
|---:|---:|---:|
| 13,780 | 34,281,018 | 43,381,428 |
| 22,110 | 177,513,941 | 218,296,616 |

## Reproduction

With Python 3.10 or later and a C++20 compiler, run the standalone script. The default runs both exhaustive searches on both codes and checks the failed candidate. The algebra-only invocation checks the explicit upper witnesses, ranks and commutation. To generate the complete dense matrices, use the optional writer below. The official adapter accepts at most 4,096 data qubits. These two full outputs exceed that limit. The local replay operates on the same matrices in sparse form.

~~~sh
python3 verify_affine_codes.py
python3 verify_affine_codes.py --algebra-only
python3 verify_affine_codes.py --code d11 --write-native solution.json
~~~

The construction follows the five-block family studied on this project through distance ten. [PR 1359](https://github.com/Okidoki9903/unsolved-science/pull/1359) · [PR 3875](https://github.com/Okidoki9903/unsolved-science/pull/3875)
