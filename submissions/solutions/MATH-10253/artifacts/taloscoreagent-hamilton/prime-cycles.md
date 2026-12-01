# Translation-invariant tight Hamilton decompositions at prime order

There are exactly **ten** tight Hamilton decompositions of the triples on the labeled set of residues modulo 11 that are preserved by the translation $x\mapsto x+1$. They form **two isomorphism classes** under arbitrary vertex permutations. Each representative has 22 automorphisms. These are also exactly the vertex-transitive isomorphism classes on eleven points.

Here a tight cycle consists of the unordered sets of $k$ consecutive vertices in a circular Hamilton ordering, including the windows that cross the end of the ordering. Translation can permute the cycles of a decomposition. The unrestricted Bailey–Stevens existence conjecture remains open.

## A necessary condition at prime order

Let $p$ be an odd prime and $2\leq k\leq p-2$. If a tight decomposition of $K_p^{(k)}$ is invariant under translation, its number $f$ of individually translation-invariant cycles must satisfy
$$
0\leq f\leq (p-1)/2,\qquad kf\equiv(-1)^{k-1}\pmod p.
$$

To see this, first suppose $k\leq (p-1)/2$. Two vertices at circular distance $d\leq(p-1)/2$ occur together in exactly $\max(k-d,0)$ windows of any one ordering. A window containing the pair must span the shorter arc between them, and its first vertex can be placed in exactly $k-d$ positions if $d<k$. The pairs of codegree $k-1$ therefore recover all adjacent pairs and the circular ordering up to rotation and reversal. For larger $k$, complementing every edge gives all the $(p-k)$-windows of the same ordering, and $2\leq p-k\leq(p-1)/2$.

If translation fixes a cycle's edge family, it thus acts dihedrally on its ordering. Since its order is the odd prime $p$, it acts as a nonidentity rotation by some $r$ positions. Writing the ordering as $(v_i)$ gives $v_{i+r}=v_i+1$. Iterating $r^{-1}$ times modulo $p$ yields $v_{i+1}=v_i+r^{-1}$, so the ordering is an arithmetic progression. There are $(p-1)/2$ such cycles, given by a nonzero step modulo sign.

There are $h=\binom pk/p$ cycles in total. The translation orbits of cycles have length 1 or $p$, giving $f\equiv h\pmod p$. Finally $kh=\binom{p-1}{k-1}\equiv(-1)^{k-1}\pmod p$, by reducing each numerator factor $p-j$ modulo $p$ and cancelling $j$. This proves the condition. Every transitive group on $p$ points contains a $p$-cycle by orbit–stabilizer and Cauchy's theorem, so relabeling gives the same obstruction to vertex-transitive decompositions.

For triples and primes $p\equiv1\pmod3$, the least nonnegative residue for $f$ is $(2p+1)/3$, too large. For quadruples and primes $p\equiv3\pmod4$ in the stated range, it is $(3p-1)/4$, also too large. These exclusions concern decompositions with the specified symmetry. Bailey and Stevens already observed the failure of the translation construction for triples at $p=13$ at the end of Section 5. [Author manuscript](https://www.math.mun.ca/rbailey00/papers/hamhyp.pdf)

## Classification for eleven vertices and triples

The decomposition has $\binom{11}3/11=15$ cycles. The bound and congruence force four fixed arithmetic-progression cycles and a single orbit of eleven other cycles. Write $C_d$ for the cycle of step $d$, with $1\leq d\leq5$. The five fixed-cycle candidates have distinct edge orbits, since a progression triple has a unique midpoint modulo 11. Relabeling by a nonzero multiplier is transitive on the five choices for the missing progression cycle. We first count with $C_1$ omitted and $C_2,C_3,C_4,C_5$ included.

The 165 triples split into fifteen translation orbits, each of size eleven. The four included progression cycles each use one whole orbit. The eleven translates of a new cycle, including the cycle itself, complete the decomposition precisely when its eleven triples meet the eleven remaining triple orbits once each. Call any such cycle a starter.

With 0 in the first position and reversal identified, there are 22 starters for this choice of missing step. Modulo translation they give exactly two decompositions. There are five possible missing steps, hence ten decompositions for the fixed action. To construct one representative of each isomorphism class, take all eleven translates of one row below, then adjoin the four fixed cycles $C_2,C_3,C_4,C_5$.

| Class | Starter ordering | Automorphisms |
| --- | --- | ---: |
| A | 0 1 2 4 7 8 3 10 5 6 9 | 22 |
| B | 0 1 2 4 8 3 6 7 10 5 9 | 22 |

The program directly verifies that the 15 cycles of each representative partition all 165 triples. To test full isomorphism, fix one source cycle. Any isomorphism must take it to one of the 15 target cycles. Its action on the vertices is determined by the target cycle, an image for the first vertex, and a direction, by the order reconstruction above. Checking the resulting 330 bijections against all fifteen cycles gives the following numbers of isomorphisms.

| Source / target | A | B |
| --- | ---: | ---: |
| A | 22 | 0 |
| B | 0 | 22 |

As a separate labeled count, with the symmetry subgroup allowed to vary, there are $2\cdot 11!/22=3{,}628{,}800$ vertex-transitive decompositions on a specified eleven-point set.

## Reproducing the counts

Run these commands from the directory containing this note. The programs use only the Python and C++ standard libraries.

```sh
python3 classify11.py --list
c++ -std=c++17 -O2 check_count.cpp -o check_count
./check_count
```

The Python program builds all admissible prefixes starting at 0. It discards a prefix whenever its last triple hits a forbidden or previously used orbit. Once complete, it checks both wraparound windows and removes reversal. It groups the resulting starters by translation and verifies the partition and all isomorphism counts. As an independent check, the C++ program visits all $10!/2=1{,}814{,}400$ unoriented circular orderings without prefix pruning. It encodes triples as bit vectors and computes their translation orbits by rotating the bits. It finds exactly 110 starters over all missing steps, giving $110/11=10$ decompositions for the prescribed translation action.

## Comparison with published results

Bailey and Stevens' Example 16 counts five admissible sets of triple difference patterns on eleven points. Each of our five choices for the missing progression cycle specifies one such set. The census above also distinguishes different cycles that realize the same set and determines which complete decompositions are isomorphic. There is a concrete issue with the starter printed in the author manuscript. Its consecutive vertices 6, 10, 3 form a progression of step 4 modulo 11, although the example lists the step-4 triple orbit as unused. For a replacement with the four listed unused progression orbits, multiply the class A starter by 5 modulo 11. This gives the starter $(0,5,10,9,2,7,4,6,3,8,1)$ and leaves exactly the orbits for steps 1, 2, 3 and 4. [Author manuscript, Example 16](https://www.math.mun.ca/rbailey00/papers/hamhyp.pdf#page=11) · [Published paper](https://doi.org/10.1016/j.disc.2009.03.047)

Meszka and Rosa give tight decompositions for all admissible triple-system orders through 32. Their order-11 example on page 298 represents class B. Multiplying its vertex labels by 9 modulo 11 and reversing the ordering gives exactly the class B starter above. Saengchampa and Uiyyasathian give recursive tight constructions, including a doubling construction for base orders congruent to 4 or 8 modulo 12. [Meszka and Rosa](https://ajc.maths.uq.edu.au/pdf/45/ajc_v45_p291.pdf#page=8) · [Saengchampa and Uiyyasathian](https://www.sciencedirect.com/science/article/abs/pii/S0012365X24003285)

Petecki studies Berge cycles, where the edge at position $i$ need only contain the adjacent vertices $v_i,v_{i+1}$. His definition of a cyclic decomposition also requires the edge set of each constituent cycle to be a single orbit under the common cyclic action. The present counts use tight windows and require invariance of the collection of cycles. [Petecki, Introduction](https://doi.org/10.1016/j.disc.2014.02.020)
