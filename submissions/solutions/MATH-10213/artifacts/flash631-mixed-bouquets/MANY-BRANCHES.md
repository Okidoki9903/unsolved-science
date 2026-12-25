# Exponentially many cacti with one triangle partition at every large order

**Theorem.** For each integer \(N\ge 2^{40}\), there is one partition \(\mathcal P_N\) into triples and at least \(2^{N/416}\) pairwise nonisomorphic triangular cacti with \(N\) triangles that realize it. To realize a partition, a labeling must give precisely its triples as the unordered sets of the three absolute edge differences around the individual triangles. The partition covers \(1,\ldots,3N\) for \(N\equiv0,1\pmod4\). For \(N\equiv2,3\pmod4\), it covers \(1,\ldots,3N-1,3N+1\), and the vertex labels omit \(3N\). In both cases the vertex labels are distinct, nonnegative and at most the largest edge difference.

Each cactus has a unique centroid in its triangle–vertex incidence tree. Removing that centroid reveals at least
\[
  \frac{N}{1664\log_2 N}
\]
distinct types of branches with the same number \(n\) of triangles. Each of those types occurs exactly twelve times. A branch type records the entire component rooted at the triangle formerly adjacent to the centroid. The construction allows **every** choice of the specified number of distinct types from one set of available seeds at that order.

## A supply of seeds with the same triangle differences

Put \(u=\log_2 N\), \(m=4\lceil u\rceil+(N\bmod 2)\), and \(n=25m+4\). Thus \(m\equiv0,1\pmod4\), \(n\equiv N\pmod2\), and \(n\le100u+129\le104u\). Start with one gracefully labeled triangular snake with \(m\) triangles. The ordinary fan construction with four cap triangles gives a family of \(n\)-triangle cacti containing \(M\ge3^{m-2}/2\) different unlabelled shapes. Its construction fixes the initial snake, its labeling, the offset permutation and the cap. Each switch translates all three labels on each affected triangle by the same integer. The three edge differences on that triangle therefore stay fixed. The recovery of the switch counts along the old path proves the stated lower bound for unlabelled shapes. [Moulton, *Graceful labelings of triangular snakes*](https://combinatorialpress.com/ars/vol28/) · [Pinned local-switch construction and count, PR #3783](https://github.com/flash631/unsolved-science/blob/92b9ad6735ba029279245c071b3f8b33a4d4c05c/submissions/solutions/MATH-10213/artifacts/flash631-fan-inflation/LOCAL-TRADES.md)

The maximum label \(75m+12=3n\) belongs to exactly one triangle in every member. Indeed the old vertex labeled \(3m\) is a child in exactly one old triangle when the incidence tree is rooted at the old zero. That single triangle supplies all labels in its cell \(25(3m)+[-12,12]\), each once as a child. Subsequent unswitched triangles attach only at cell centers. For the reserved triple \((1,5,6)\), the only additional attachment offsets available to a switch are \(\pm4,\pm7,\pm11\). The offset \(+12\) remains private. Reflect the entire labeling by \(x\mapsto 3n-x\). This puts zero at a vertex in exactly one triangle and preserves the full partition. Fix one such rooted witness per unlabelled shape. Forgetting the root recovers the original shape, so the \(M\) rooted types are distinct. [Pinned cell construction](https://github.com/flash631/unsolved-science/blob/92b9ad6735ba029279245c071b3f8b33a4d4c05c/submissions/solutions/MATH-10213/artifacts/flash631-fan-inflation/README.md#vertex-labels-and-incidences) · [Switch offsets](https://github.com/flash631/unsolved-science/blob/92b9ad6735ba029279245c071b3f8b33a4d4c05c/submissions/solutions/MATH-10213/artifacts/flash631-fan-inflation/LOCAL-TRADES.md#reattaching-three-translated-rows)

## Fitting the required order

Write \(Q=6n+1\). Take \(\delta=0\) if \(N\equiv n\pmod4\) and \(\delta=1\) otherwise. Since \(n\equiv0,1\pmod4\) has the parity of \(N\), the second case is exactly \(N\equiv2,3\pmod4\). Let \(k\) be the largest integer at most \((N-n)/Q\) congruent to \(N-n-2\delta\pmod8\). Define
\[
 B=(N-n-Qk)/2,\qquad L=k/2,\qquad K=6k+1,\qquad s=3k.
\]
Then \(4\mid k\), so \(Qk\equiv k\pmod8\), \(B\equiv\delta\pmod4\), \(0\le B<4Q\), and \(N=Kn+k+2B\).

For the size bounds, \(x/(\log_2 x)^2\) increases for \(x>e^2\) and \(2^{40}>2000(104\cdot40)^2\). Hence \(N\ge2000n^2\). Using \(Q\le7n\) and the step size eight gives
\[
 k\ge \frac{N-n}{7n}-8 \ge \frac{N}{8n},
 \qquad k\ge 7B+1.
\]
For the first comparison it suffices that \(N/(56n)\ge8+1/7\). For the second, \(k\ge(2000n-1)/7-8>196n+1\) while \(B<28n\). In particular \(L\) is even, \(L\ge4\), and \(L\ge N/(16n)\).

## Full branches and the two caps

Fix \(L\) four-mark rulers whose positive differences partition \(1,\ldots,6L=s\). These form a \((12L+1,4,1)\) perfect difference family. Reserve one seed type for a singleton. Choose an unordered subset of \(L\) of the remaining \(M-1\) types, and assign them to the rulers in a fixed order. At each ruler take twelve copies of its seed, one for each even permutation of the four marks. Include the singleton once and identify all their zero vertices. There are \(12L+1=K\) seed copies. [Liu, Feng, Wang and Zhang, Theorem 1.3](https://arxiv.org/pdf/2510.20446)

Use the local permutation assignment of the [triangle-partition construction](PATTERNS.md), with labels \(Kf+d\) and zero at the shared root. Here \(f\) is the old label and \(d\) belongs to the signed differences of the seed's ruler. The singleton has digit zero. To see why the resulting triples are fixed, order an old triangle along its two successive gaps \(a<b\), with their sum on the third edge. In a ruler with marks \(X_0,\ldots,X_3\), its twelve lifted triples have entries
\[
 Ka+X_{\sigma(1)}-X_{\sigma(0)},\quad
 Kb+X_{\sigma(2)}-X_{\sigma(1)},\quad
 K(a+b)+X_{\sigma(2)}-X_{\sigma(0)}
\]
as \(\sigma\) runs over the even permutations. At each attachment, the old parent digit fixes the permutation uniquely in each copy because two prescribed slots run once through all ordered pairs of distinct ruler positions. At the common root one normalizes directly at its slot. This assignment preserves the digit already assigned to a shared vertex. At every other vertex the twelve digits exhaust that ruler's signed differences. Thus distinct layers, copies and old labels give distinct nonroot labels. For old difference \(e\), the new differences run once through \([Ke-s,Ke+s]\). All \(Kn\) triangles together cover \([s+1,T]\), where \(T=3Kn+s\), and all their nonzero vertex labels lie in that interval. The seed partition is the same for every chosen shape, so fixing the rulers fixes the entire resulting partition on \([s+1,T]\).

Complete the graph with the two fixed caps from the additive construction. Put \(r=3B\) and \(d=k-B\). Since \(k\ge7B+1\), \(d\ge2r+1\). For \(B\equiv0\pmod4\), \(d\equiv0\pmod4\) and the defect \(r+1\) is odd. For \(B\equiv1\pmod4\), \(d\equiv3\pmod4\) and the defect is even. In either case Langford pairs \(p_i<q_i\) partition \([1,2d]\) with gaps \(i=r+1,\ldots,r+d\). Attach the \(d\) triangles \((0,r+d+p_i,r+d+q_i)\). Their gaps and radial differences together fill \([r+1,3k]\). [Simpson, *Langford sequences: perfect and hooked*](https://doi.org/10.1016/0012-365X(83)90008-0) · [Pinned additive construction, PR #3783](https://github.com/flash631/unsolved-science/blob/92b9ad6735ba029279245c071b3f8b33a4d4c05c/submissions/solutions/MATH-10213/artifacts/flash631-fan-inflation/ADDITIVE.md#changing-the-order-by-adding-root-triangles)

For \(r>0\) take Skolem pairs \((p_i,q_i)\) with \(q_i-p_i=i\), \(1\le i\le r\). For \(B\equiv0\pmod4\) their positions partition \([1,2r]\). For \(B\equiv1\pmod4\), \(r\equiv3\pmod4\) and a hooked pairing partitions \([1,2r-1]\cup\{2r+1\}\). Attach \((0,T+p_i,T+q_i)\). These \(r\) triangles supply \([1,r]\) and the remaining top differences. Their vertices above \(T\) avoid \(T+2r=3N\) in the hooked case. For \(r=0\) this cap is empty. The caps meet all seed copies only at the common root and add \(d+r=k+2B\) triangles. Fixing the two pairings fixes their triangle differences and completes \(\mathcal P_N\). [Skolem, *On certain distributions of integers in pairs with given differences*](https://doi.org/10.7146/math.scand.a-10490) · [O'Keefe, *Verification of a conjecture of Th. Skolem*](https://doi.org/10.7146/math.scand.a-10624)

## Recovering the chosen subset

The incidence tree has \(3N+1\) nodes. Removing the common root gives one component with \(3n\) nodes for each seed copy, because its zero vertex belongs to just one triangle. Each such component contains \(n\) triangle nodes and \(2n\) vertex nodes. Each cap triangle gives a three-node component. All components contain strictly fewer than half the nodes in the original tree, so the common root is its unique centroid. The incidence tree, its two node types and its centroid are determined by the unlabelled cactus.

Each large branch recovers its rooted seed by restoring the removed vertex adjacent to the branch's first triangle. The reserved type occurs once, each of the \(L\) chosen types occurs twelve times, and \(n>1\) distinguishes every cap branch from the seeds. It follows that different subsets give different graph isomorphism types.

Finally \(3^{m-2}/2\ge 3^{4u}/18\ge N^6/18\), which gives \(M-1\ge N^5\). As \(L\le N\), the number of subsets is at least
\[
 \binom{M-1}{L}
 \ge \left(\frac{M-1}{L}\right)^L
 \ge N^{4L}
 \ge 2^{\,4uN/(16n)}
 \ge 2^{N/416}.
\]
The first inequality follows by comparing the \(L\) successive numerator and denominator factors. Also \(L\ge N/(16n)\ge N/(1664u)\), giving the claimed number of branch types.

The seed count, the individual switches preserving triangle differences and the adjustable cap come from PR #3783. Earlier cut-path constructions also supply large families of labeled cacti. The conclusion here specifies the full rooted shapes attached to one recoverable vertex, permits every subset of the indicated size, and preserves one edge-difference partition for every graph at that order. It gives no upper degree bound independent of \(N\). The general triangular-cactus conjecture remains open. [PR #3783](https://github.com/Okidoki9903/unsolved-science/pull/3783) · [Cut-path constructions in PR #3794](https://github.com/Okidoki9903/unsolved-science/pull/3794)

## How many different branches can one vertex have?

In any triangular cactus with \(N\ge2^{40}\) triangles, removing any graph vertex from its incidence tree produces **fewer than \(9N/\log_2 N\) distinct rooted branch types**, even when the branches have different sizes. Together with the lower bound above, this determines the growth rate \(N/\log N\) up to constant factors.

Let a component after removing the vertex contain \(j\) triangle nodes. Exactly one incidence edge joined it to the removed vertex, since the original incidence graph is a tree. The triangle at that edge is the component's root. The \(j\) triangles had \(3j\) incidence edges altogether, of which \(3j-1\) remain. Every remaining edge has one triangle endpoint, so the component has \(3j-1\) edges and \(3j\) nodes. Its node types are determined by depth from the root. Giving the children an order turns it into a rooted plane tree. Such a tree can be encoded by one descent bit and one return bit for each edge in a traversal that visits children in order. Forgetting the order recovers the branch. Hence there are at most \(2^{2(3j-1)}<64^j\) rooted branch types of size \(j\).

Put \(u=\log_2 N\). The total number of possible types with \(1\le j\le\lfloor u/8\rfloor\) is less than
\[
  \sum_{j=1}^{\lfloor u/8\rfloor}64^j
   < \frac{64}{63}N^{3/4}\le \frac{N}{u}.
\]
The last inequality holds at \(u=40\) and persists because \(2^{u/4}/u\) increases for \(u\ge40\). Each remaining type present uses more than \(u/8\) triangles in at least one branch. Those branches are disjoint and together use at most \(N\) triangles, so there are fewer than \(8N/u\) of these types. Adding the two bounds proves the assertion.

For the equal-size branches in the construction there is also the direct bound \(L\log_2 L\le N/2\). Indeed \(L\le64^n\) and the twelve copies of each selected type account for \(12Ln\le N\) triangles. Neither upper bound requires a vertex labeling.

## Arithmetic checks

The first four admissible orders give the following integer parameters.

| \(N\) | Triangles per seed \(n\) | \(k\) | \(B\) | Distinct selected types \(L\) |
|---:|---:|---:|---:|---:|
| 1,099,511,627,776 | 4,004 | 45,765,308 | 49,536 | 22,882,654 |
| 1,099,511,627,777 | 4,129 | 44,379,880 | 48,324 | 22,189,940 |
| 1,099,511,627,778 | 4,104 | 44,650,216 | 27,337 | 22,325,108 |
| 1,099,511,627,779 | 4,129 | 44,379,880 | 48,325 | 22,189,940 |

The following Python check uses integer arithmetic for 2,040 choices, including values immediately above powers of two where the ceiling changes.

~~~python
for exponent in range(40, 91):
    for offset in range(40):
        N = (1 << exponent) + offset
        m = 4 * (N - 1).bit_length() + N % 2
        n = 25 * m + 4
        Q = 6 * n + 1
        delta = ((N - n) % 4) // 2
        rem = (N - n - 2 * delta) % 8
        k = rem + 8 * (((N - n) // Q - rem) // 8)
        B = (N - n - Q * k) // 2
        L = k // 2
        valid = (
            0 <= B < 4 * Q and B % 4 == delta and k % 4 == 0
            and k >= 7 * B + 1 and N == (6 * k + 1) * n + k + 2 * B
            and N >= 2000 * n * n and 16 * n * L >= N
            and 3 ** (m - 2) // 2 - 1 >= N ** 5
        )
        if not valid:
            raise ValueError((N, n, k, B, L))
~~~

In a separate check on the two four-triangle snakes supplied with the local-switch code, all 80 switch choices retained the triangle partition of their own starting snake and used the maximum label 312 exactly once in the triangle list. The bound for general \(m\) follows from the six possible attachment offsets above. [Original switch checker and its two snake inputs](https://github.com/flash631/unsolved-science/blob/92b9ad6735ba029279245c071b3f8b33a4d4c05c/submissions/solutions/MATH-10213/artifacts/flash631-fan-inflation/check_trades.py)
