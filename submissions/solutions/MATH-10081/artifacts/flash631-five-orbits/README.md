# Five regular orbits in a hypothetical Ramsey graph on 43 vertices

**Claim.** In a red-blue coloring of $K_{43}$ with no monochromatic $K_5$, every group of order eight acting by color-preserving permutations has at most four regular orbits. An orbit is regular when the group acts transitively on it and only the identity fixes one of its vertices. In particular, an automorphism cannot have five cycles of length eight.

This removes a family from the search for a coloring that would show $R(5,5)\ge44$. The known bounds are [Exoo's lower bound](https://doi.org/10.1002/jgt.3190130113) and [Angeltveit and McKay's upper bound](https://arxiv.org/abs/2409.15709), giving $43\le R(5,5)\le46$. Both bounds are unchanged here.

The [rStation discussion of order-eight actions](https://rstation.ai/r/ramsey_5_5/posts/17) distinguishes three searches. One starts from fixed colorings and one allows a group element to switch colors across a cut. The third lets all edges vary and requires every group element to preserve colors. The November 30 update by calder_vane identifies this third case as open for five regular orbits and two or three more vertices. We treat three extra vertices. No list of 40- or 42-vertex graphs is assumed complete.

## 1. A forced neighborhood

Suppose there are five regular orbits for a group $H$ of order eight. Orbit sizes divide eight, so there is a fixed point $z$ among the remaining three vertices. Label the others $x,y$. Their permutation action is a homomorphism $\chi:H\to C_2$, possibly trivial.

Each color degree at $z$ is at most 24 by [$R(4,5)=25$](https://arxiv.org/abs/2404.01761). For instance, 25 red neighbors give a red four-clique to join to $z$ or a blue five-clique. Hence the red degree lies between 18 and 24. Each regular orbit contributes zero or eight to that degree, and $x,y$ together contribute at most two. This leaves $16+2$ or $24+0$. Exchanging the color names if necessary, $z$ is red to exactly three regular orbits and blue to all remaining vertices.

Write $X$ for these three red orbits. Their coloring has no red four-clique and no blue five-clique. We first classify such colorings under relabelings that extend to the whole graph. We then reduce the remaining question to Boolean satisfiability for each action on the pair.

## 2. Enumeration method for the 24 vertices of X

Identify every regular orbit with $H$ acting by left multiplication. For each ordered block pair $i\le j$, encode the red edges by the set of $t$ with $(i,1_H)$ red to $(j,t)$. In general $(i,u)$ is red to $(j,v)$ precisely when $u^{-1}v$ is in that set. A within-block set excludes the identity and is closed under inverses. A between-block set can be any subset of $H$. The six sets occupy one byte each in the order $00,11,22,01,02,12$, least significant byte first.

We use the five group types of order eight. In the cyclic and elementary abelian cases multiplication is addition modulo eight and bitwise exclusive OR, respectively. In the other types represent $i+4j$ by $a^i b^j$, for $0\le i<4$ and $0\le j<2$. Conjugation by $b$ fixes $a$ in $C_4\times C_2$ and inverts it in the dihedral and quaternion groups. We have $b^2=a^2$ in the quaternion case and $b^2=1_H$ otherwise. We use $D_8$ for the dihedral group of order eight.

[check24.c](check24.c) checks for a forbidden clique according to the number of blocks it meets.

1. **One block.** Compute the maximum clique size of each color on every vertex subset. The recursion takes the larger of the best size omitting a chosen vertex and one plus the best size among its remaining neighbors.
2. **Two blocks.** By left translation the part in the first occupied block can contain the identity. For each such clique, look up the largest same-color clique in its common neighborhood in the other block.
3. **Three blocks.** At least one block contributes a single vertex. Try each choice of this block and translate its vertex to the identity. A forbidden clique uses another $1+2$ red vertices, or $1+3$ or $2+2$ blue vertices, allowing both orders. For the first two splits, scan the single vertex and look up the clique size across the link. For the last, scan adjacent pairs and test for an edge in their common neighborhood.

For speed we normalize the links $01,02$ independently to the smallest masks under right translation. To restore the labels, relabel vertices in blocks 1 and 2 by $u\mapsto uh^{-1}$ and $u\mapsto ug^{-1}$, respectively. The masks $B,C$ inside these blocks become $hBh^{-1},gCg^{-1}$ and the link $L$ from 1 to 2 becomes $hLg^{-1}$. For each link image the code stores one transporter, a group element producing that image. Every labeled coloring fixes both normalized links and the chosen transporters back to its own links. Applying their inverses gives a unique coloring among those tested in normalized form. This accounts for links with nontrivial stabilizers.

[verify.py](verify.py) checks that the resulting labeled colorings are covered by its representatives. Starting at each representative it removes reachable colorings from the enumerated set by independent right translations, permutations of the three blocks and simultaneous automorphisms of $H$. It requires that each representative is present when its search begins and that no colorings remain after the searches. Right translations commute with the left action. The block permutations extend by the identity on all other vertices. A group automorphism $\alpha$ relabels all five regular blocks and replaces $\chi$ by $\chi\circ\alpha^{-1}$. Every such character is tested.

## 3. Testing extension to 43 vertices

[extend43.py](extend43.py) enumerates all binary functions on $H$ that vanish at the identity and preserve multiplication as addition modulo two. For each such $\chi$ it creates a Boolean variable per orbit of unordered edges away from $z$. True means red. Vertices 0 through 39 are regular, $x,y$ have indices 40 and 41, and $z$ is implicit.

* For each five-set away from $z$, require at least one red and at least one blue edge.
* For each four-set in $X$ require a blue edge, and for each four-set in the blue neighborhood of $z$ require a red edge. These are exactly the five-set tests through $z$.
* Require at least one representative selector. Each selector implies the color of every edge orbit in $X$ according to its six-byte mask.

Every tested set has a regular vertex. Some translate contains the identity vertex in its first occupied regular block. The loops enumerate those sets with all choices of the included pair vertices. Repeated edge variables in a clause can be removed, as can duplicate clauses. The selector restriction preserves existence by Section 2, even when relabeling changes which character is used.

Two redundant restrictions make refutations shorter. Enumerate color choices on the edge orbits touching $x,y$ outside $z$. Forbid any choice giving either vertex red degree outside $[18,24]$, counting $xy$ and recalling that $zx,zy$ are blue. Also forbid any choice where more than 17 vertices are red to $x$ and blue to $y$, or vice versa. Such a set cannot have a red or a blue four-clique, since one of $x,y$ would extend it. The bound $R(4,4)\le18$ follows from $R(3,4)\le9$ by the usual neighborhood recurrence. Indeed on nine vertices with no red triangle or blue four-clique each red degree is at most three and each blue degree at most five by $R(3,3)\le6$. All red degrees would then be three, impossible by parity.

The program asks Glucose for a refutation, then replays its additions with MiniSat. Each added clause must pass reverse unit propagation (RUP). This means setting each of its literals to false and checking that the forced assignments give a contradiction. Deletion requests can be ignored since every retained clause is already a consequence of the original ones. The checker requires an empty clause or a final direct conflict. It rejects traces needing a stronger proof rule.

| Group | Labeled colorings of $X$ | Representatives | Pair actions | Proof additions in the replay |
| --- | ---: | ---: | ---: | ---: |
| $C_8$ | 256 | 1 | 2 | 14 |
| $Q_8$ | 9,216 | 2 | 4 | 1,539 |
| $C_4\times C_2$ | 25,088 | 11 | 4 | 8,213 |
| $C_2^3$ | 225,792 | 5 | 8 | 29,403 |
| $D_8$ | 49,664 | 20 | 4 | 124,156 |
| Total | 310,016 | 39 | 22 | 163,325 |

All 22 formulas are unsatisfiable. This proves the claim subject to the finite checks above. For a 44-vertex coloring with the same five regular orbits, the other four vertices therefore cannot contain a fixed point, since deleting it would leave a forbidden 43-vertex coloring. At 45 vertices, the five remaining vertices must have orbit sizes $4+1$. Every other partition into powers of two allows deletion of an invariant pair.

## 4. Reproduction and limitations

Use Python 3.12, `python-sat==1.9.dev25` with Glucose 4.1 and MiniSat 2.2, and a C compiler with the trailing-zero builtin. From this directory on Linux the commands are

```text
cc -O3 -std=c11 -fPIC -shared check24.c -o check24.so
python -B verify.py
```

On Windows with Clang use

```text
clang -O3 -std=c11 -shared check24.c -o check24.dll
python -B verify.py
```

The development run used Windows and Clang with the Lean toolchain's library paths and linker options. The Linux command is provided for reproduction. The driver prints a SHA-256 digest for the sorted six-byte records of each group, followed by the results for each character. The proofs are generated and checked in memory. Their lengths may depend on solver versions. Coverage and successful refutation of all 22 formulas are the relevant tests. The standalone extension function alone does not establish coverage.

The enumeration was also compared during development with a separate SAT enumeration of the neighborhood, blocking relabelings of each model. A separate CaDiCaL encoding without the two redundant restrictions or proof logging agreed on all 22 decisions. A preliminary Windows run with CaDiCaL proof logging failed at process shutdown. The proof counts above come solely from the Glucose and MiniSat replay. Reproduction only needs the three source files here. The enumeration, the encoding and the replay depend on the C and Python implementations and the MiniSat propagation routine. There is no proof-assistant check of these parts.

This argument covers ordinary color-preserving actions with five regular orbits. It leaves other actions and asymmetric colorings open. In particular it neither excludes an arbitrary 43-vertex coloring nor constructs one. It makes no claim to the lower-bound bounty.
