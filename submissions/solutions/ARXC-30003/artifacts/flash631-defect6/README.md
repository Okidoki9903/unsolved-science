# Compressing a set missing six states in at most 21 letters

## Statement and scope

Let a complete deterministic automaton on $Q$ be strongly connected and synchronizing, with $n=|Q|$. Words act on the right. Write $c(S)$ for the least length of a word $w$ with $|Sw|<|S|$.

**Claim.** If $n\ge16$ and $|S|=n-6$, then $c(S)\le21$. This includes sets which need not be images of the whole automaton.

For $\varnothing\ne A\subsetneq S$, write $r=|A|$ and $q=n-r$. In Open Problem 4 of [1] a word can also succeed by missing a member of $A$. For the extrema of [2] over reachable $S$ we obtain, for all admissible $n,r$,

$$
\min(q,17)\le \mathsf F_{\rm bin}(n,n-6,r)
\le \mathsf F(n,n-6,r)\le\min(q,21).
$$

The lower bound and the upper bound $q$ are from [2, Sections 2, 3 and 7]. The latter suffices when $n<16$. The general Frankl–Pin term in [2, equation (1)] gives 28 at this defect. The improvement applies when $q\ge22$. Conjecture 13 of [2] predicts 17 for $q\ge18$.

## Method

We use the short-pair graphs and image ranks of Wang and Dong [2]. When several letters occur in the same automaton, their forced early merges must fit in a common sequence of pair graphs. They must also act consistently on the same short images. We first determine which rows could persist for several steps under a common alphabet. We then branch on letters that must exist for the pair graph and the underlying automaton to have the required reachability.

### 1. Rank and support

Suppose $n\ge16$ and $c(S)\ge22$. Write $P_h$ for the simple graph of pairs merged by a word of length at most $h$. Layers $P_i\setminus P_{i-1}$ are nonempty for $1\le i\le14$. Indeed, follow a shortest word merging any pair in $S$. The remaining suffix at each step is shortest for the current pair.

Let $D_j$ consist of characteristic rows of $Sw$ for $|w|\le j$. Through depth 7 these are independent sets in $P_{14}$ of size $n-6$, since a short merge after $w$ would compress $S$ within 21 letters. Their union is $Q$ by depth 6. A proper union grows at the next step by strong connectivity.

The real rank of $D_j$ is at least $j+1$ for $j\le7$. Count trajectories with multiplicity until taking the span. If the span stops growing it is invariant under all letter matrices. A reset word followed by paths to all states then gives all coordinate directions. Through depth 7 these trajectory rows are characteristic rows.

We have $\alpha(P_{14})=n-6$, where $\alpha$ is the maximum independent set size. Indeed, by the arbitrary-subset bound $c(R)\le14$ for $|R|=n-5$ in [2, Section 6.2], no such $R$ can be independent. Let $K$ consist of the $k$ nonisolated vertices, $G=P_{14}[K]$, $M=|E(G)|$, $J=Q\setminus K$ and $s=k-6$. Every row through depth 7 is maximum, includes $J$ and picks $s=\alpha(G)>0$ vertices of $K$. Deleting the columns for $J$ preserves rank since their constant value is recovered from the sum on $K$. Since $J$ is present from depth zero, the projected rows of $D_h$ cover at least $s+h$ vertices for $0\le h\le6$. Through depth 6 every vertex of $K$ occurs and none occurs in every row, since its neighbors occur too.

The graph $G$ has a spanning family of disjoint edges and odd cycles. Here are details. Any independent $X\subseteq K$ has $|N(X)|\ge |X|$ for the open neighborhood $N$. Otherwise take a smallest counterexample and a maximum independent set $I$ containing a neighbor of $X$, possible by coverage. Then $I\cap X$ is a proper subset of $X$ and $|N(X)\setminus I|\ge |N(I\cap X)|\ge |I\cap X|$. Replacing $I\cap N(X)$ by $X\setminus I$ increases $|I|$, a contradiction. For any $U\subseteq K$, apply this to $X=U\setminus N(U)$, since $N(X)\subseteq N(U)\setminus U$. This gives Hall's condition on two copies of $K$ linked by adjacency. A perfect matching gives a permutation along edges. Split each even cycle into disjoint edges.

Thus $k-6\le k/2$, so $k\le12$. At $k=12$ there must be six edges in the spanning family and each row picks one endpoint per edge. Rank is at most 7. The rank of $D_7$ is at least 8, so $8\le k\le11$.

### 2. Letters entering the core

Call a letter $f$ mixing if $V=Jf\cap K$ is nonempty. At least one is mixing by strong connectivity since $J$ is nonempty. Set $t=|V|$ and $d(f)=n-|Qf|$. The first layer has at least $d(f)$ edges, by counting pairs inside each fiber. Thus $d(f)\le M-13$. No neighbor of a vertex in $V$ belongs to $Qf$. Every state occurs in some row of $D_6$ and each such row maps to an independent set containing $V$.

Each letter is injective on $J$ and $Jf$ is disjoint from $Kf$ since no pair touching $J$ merges in one step. Thus $t$ isolates are missing from $Jf$. Each has a fiber $B_i\subseteq K$ meeting every row of $D_6$ exactly once, since the image row contains that isolate and has no collision. These fibers are disjoint cliques of size at least two, because no vertex in $K$ occurs in all the rows. The remaining vertices map into $K\setminus V$.

We have $t\le k-7$. Indeed, if the fibers cover $K$, then $t=s$. Every independent $s$-set chooses one vertex in each clique. The equal sums give $s-1$ independent constraints even on $D_7$, leaving rank at most 7, a contradiction. Otherwise the $t$ vectors $s\mathbf1_{B_i}-\mathbf1_K$ are independent by comparing a coordinate outside the fibers with one in each. All annihilate $D_6$ restricted to $K$, which has rank at least 7.

### 3. Generating the graphs

We only keep graphs whose independent $s$-sets cover $K$ and span rank at least 8. Adding edges only removes rows. For ten and eleven vertices we start with spanning subgraphs and try every possible edge addition at every step, so isomorphic intermediate graphs need only be expanded once.

**Eleven vertices.** The spanning family in Section 1 has exactly one odd cycle since $s=5$. Every component contributes its maximum possible size. With $p$ components the rank is at most $k-p+1$ by the fixed sums, so $p\le4$. The cycle has length 5, 7, 9 or 11, with the remaining vertices paired.

**Ten vertices.** Delete edges until any further deletion would increase $\alpha=4$. The resulting graph is called $\alpha$-critical. Its components contribute fixed sizes to every row of $D_7$, so there are at most three. It has no isolate by absence of a common vertex. The spanning family argument applies again, since the original rows are still maximum and cover every vertex. Thus each component $T$ has nonnegative defect $|T|-2\alpha(T)$, and these defects sum to 2.

A connected critical component of defect zero is an edge. A component of defect one is an odd cycle. In each case its spanning family already has the required independence number, so criticality forbids any extra edge. By Andrásfai's theorem [3, Theorem 8], a connected critical component of defect two is a subdivision of $K_4$ with an even number of internal vertices on each edge. Thus the seeds are as follows.

* Two odd cycles of lengths 3 and 7 or 5 and 5, or cycles of lengths 3 and 5 together with an edge.
* One subdivision on 6, 8 or 10 vertices with the remaining vertices paired. Distribute one, two or three pairs of internal vertices on the edges of $K_4$. Two occupied edges can be adjacent or opposite. Three distinct occupied edges form a star, triangle or path.

**Eight and nine vertices.** From the [NetworkX graph atlas](https://networkx.org/documentation/networkx-3.6.1/reference/generated/networkx.generators.atlas.graph_atlas_g.html) on seven vertices, keep those with no independent four-set. Extend by one vertex of minimum degree in all possible ways, retaining graphs with at least 11 edges and still no independent four-set. This includes every possible eight-vertex target and every graph obtained by deleting a minimum-degree vertex from a nine-vertex target. Indeed, deleting that vertex leaves at least $M-\lfloor 2M/9\rfloor\ge11$ edges. On this intermediate list test the eight-vertex conditions, including absence of an independent triple. For nine vertices extend the **whole** intermediate list once more by a minimum-degree vertex, again excluding independent four-sets. At each target size require no isolates, at least 14 edges, rank at least 8 and coverage by the independent $s$-sets.

On an extension, if the new vertex has degree $d$, all older vertices of degree less than $d$ must be its neighbors and none can have old degree below $d-1$. A new independent four-set would consist of the added vertex and an old independent triple with no neighbor of the added vertex. These tests implement the minimum-degree and independence conditions. Isomorphism tests use vertex degrees, row occurrence counts and neighbor data as invariants. A matching invariant alone never removes a graph.

### 4. Enumerating a letter

Work on the labeled core of each graph, inventing a distinct symbol outside $K$ for the image of each fiber. The other information needed about $J$ is just the entering set $V$. On a row in $D_6$ the projected output consists of $V$ together with the images in $K$ of its other members. For $t=0$ this is the ordinary action on $K$.

The program lists the cliques of Section 2 in increasing mask order to avoid repetitions. It retains possible input rows that meet each clique once. There must be enough such rows to cover $K$ and span rank at least 7. For each $V$ of size $t$, consider the pool of independent $s$-sets containing $V$. This pool contains the projected images of $D_6$.

* Its rank is at least $7-(M-13)$. The full letter matrix has rank $n-d(f)$, so multiplication loses at most $d(f)$ dimensions. Projecting away the constant columns preserves the image rank.
* At most $M-13$ vertices of $K$ lie outside the pool's union, since every vertex of $Q$ belongs to a row of $D_6$ and $|Qf|=n-d(f)$. This also bounds the number of neighbors of $V$.

Assign each remaining input a value in $K$ outside $V$ and its neighborhood. Drop any candidate input row whose output contains an edge or a collision. Prune when the remaining rows fail coverage or rank. Each collapsed pair must be an edge of $G$, so none can be contained in an independent row. For every surviving input, each $B_i$ supplies exactly one of the missing isolates. Thus adding back $J$ to the projected output gives the full image, with no collision.

### 5. Common layers and common rows

For a letter let $L$ be its collapsed pairs, and let $H$ denote the edges of $G$ that are images of nonedges on $K$. Each member of $H$ must first merge at length 14. An earlier merge would pull back to a merge within 14 for its nonedge preimage. For any group of coexisting letters, use $L,H$ for the respective unions. Necessarily

$$
L\subseteq E(G),\qquad L\cap H=\varnothing,\qquad
|L|+\max(1,|H|)\le M-12.
$$

This reserves one edge in each intervening layer and at least one in the last. The test is monotone, so it also applies during partial assignment.

Now fix any collection of letters required to coexist.

1. Start with $L$ and repeatedly add edges that some chosen letter maps into the current set. After $h-1$ expansions this is a subset of $P_h$. For $2\le h\le13$ it cannot intersect $H$ and has size at most $M-(13-h)-\max(1,|H|)$ by the remaining layers.
2. Start with $H$ and repeatedly add images under the chosen letters, following edges of $G$ only. After $j$ expansions these edges still need at least $14-j$ steps to merge, since a shorter continuation would shorten a merge from $H$. For $1\le j\le12$ they avoid $L$. Reserve at least $\max(1,|L|)$ edges for the first layer and one for each of layers 2 through $13-j$. This leaves at most $M-12+j-\max(1,|L|)$ reached edges.
3. Intersect the surviving input rows for the chosen letters to get a family containing the projected $D_6$. Start with this family. For $h=5,4,\ldots,0$ keep the rows whose image under every chosen letter belongs to the preceding family. By induction each step retains the projected $D_h$. Thus the family must have rank at least $h+1$ and cover at least $s+h$ vertices. If it stops shrinking, the remaining tests already hold.

### 6. Reachability and a decreasing sequence of ranks

A pool of letters must pass two tests if it contains a genuine alphabet.

* Starting from its collapsed pairs, the expansion in Section 5 must reach every edge of $G$ by depth 14. Every shortest merge of length at most 14 stays on edges of $G$ until collision since each remaining suffix merges in at most 13 steps. A distinct pair touching $J$ cannot do so.
* The directed graph on $K$ and a single vertex representing $J$ must be strongly connected. Include each letter's arrows on $K$, arrows to the extra vertex for fibers and arrows from it to the entrants. Contracting $J$ preserves strong connectivity.

Both tests only get easier when we add letters.

Start with the family $A_7$ of all independent $s$-sets in $G$, and the pool of all maps passing Section 5 individually. Suppose the current family $A_d$ contains the projected $D_d$, $1\le d\le7$. For each letter $f$ in the pool form

$$
R_f=\{R\in A_d: R\text{ is a surviving input for }f,\quad (R\cup J)f\cap K\in A_d\}.
$$

For a genuine alphabet $\Sigma$, the intersection $A_{d-1}=\bigcap_{f\in\Sigma}R_f$ contains the projected $D_{d-1}$. In particular it covers at least $s+d-1$ vertices and has rank at least $d$.

**Its rank must be strictly smaller than that of $A_d$.** Lift all rows by adding back $J$. This preserves rank. If the ranks are equal the lifted families have the same span, and each letter takes a spanning set of the smaller family into the larger one. Here the surviving input test guarantees that multiplying by the letter matrix gives a characteristic row without collisions. The common span would be invariant under every letter. A reset word and strong connectivity force it to have dimension $n$, whereas its dimension is at most $k<n$.

The program lists all intersections that could serve as $A_{d-1}$. It starts with $A_d$ and processes the distinct retained families $R_f$, closing the list under intersection with each new one. Failure of the coverage or minimum rank test persists in subsets and allows immediate pruning. Equal-rank intermediate intersections are kept while forming the list. Only when choosing the target for recursion do we require a strict drop. For each target retain every letter whose $R_f$ contains it, test reachability and descend to the next depth. At least one branch retains any genuine alphabet throughout.

### 7. Searching for required letters

At depth zero we have a pool of maps. We need not enumerate its power set. The following conditions each require at least one witness in any genuine alphabet.

* For each edge of $G$, a letter merges it or takes it to a different edge. Take the first step of a shortest merge.
* Each vertex of the contracted directed graph has an incoming and an outgoing arrow to a different vertex. In particular, some letter is mixing.
* Some letter has a surviving input family of rank strictly less than that of $A_7$. Otherwise every letter preserves the lifted span of $A_7$, impossible by Section 6.
* Some letter sends a nonedge on $K$ to an edge of $G$. Follow a shortest merge starting at a nonedge until the merge distance drops from 15 to 14. Such a path exists by synchronization and noncompleteness of $P_{14}$. A source pair touching $J$ either retains an endpoint in $J$ or sends one to $V$. Neither can give that step, since the entrants have no neighbors in the letter image.

At each node we keep the chosen letters and a pool containing every possible completion being considered. Reject the node if the pool fails reachability. Among requirements without a chosen witness, select one with the fewest candidates. If it has none, reject. Otherwise branch on its first witness in pool order. Keep that witness, discard earlier witnesses for this requirement and discard every letter failing Section 5 jointly with the chosen letters. In any true completion the actual first witness occurs on one branch and the entire completion remains available there.

The program would report a survivor as soon as the chosen letters met every requirement with a pool still passing reachability. This stopping rule can leave false positives, but it cannot discard a genuine example.

## Result

All 29,546 graph classes were excluded. No pool passed the tests with a surviving choice of witnesses. Thus a delay of at least 22 is impossible under the stated hypotheses, proving the bound of 21.

## Reproduction

Run in this directory with Python 3.12 and NetworkX 3.6.1. Build the local C11 library before running the driver. On Linux with GCC or Clang use

```console
cc -O3 -std=c11 -fPIC -shared letters.c -o letters.so
python -I -B check.py
```

On Windows with a configured Clang toolchain use

```console
clang -O3 -std=c11 -shared letters.c -o letters.dll
python -I -B check.py
```

The development run used Windows with the Clang toolchain packaged with Lean 4.36.0. The PowerShell build command in that environment was

```powershell
$p = lean --print-prefix
& "$p/bin/clang.exe" -nostdinc -isystem "$p/include/clang" --sysroot $p "-L$p/lib" -fuse-ld=lld -O3 -std=c11 -Werror -Wall -mpopcnt -shared letters.c -o letters.dll -lucrtbase "-Wl,--threads=1"
```

The driver generates every graph afresh. It prints progress every thousand graphs. For each order $k$, the summary shows the graph counts by number of edges and six totals, in this order.

1. Mixing maps generated.
2. All maps generated, including the mixing ones. If no mixing map exists, the program skips the other maps for that graph.
3. Maps passing the individual tests in Section 5.
4. Nodes visited by the witness search in Section 7.
5. Graphs with a surviving choice of witnesses.
6. Calls to the rank recursion of Section 6.

```
8 [(15, 2), (16, 6), (17, 17), (18, 25), (19, 24), (20, 11)] [150750, 2909228, 923816, 187616, 0, 298842]
9 [(14, 162), (15, 533), (16, 1178), (17, 1653), (18, 1238), (19, 418), (20, 52)] [6432822, 19758624, 6958880, 174180, 0, 3501492]
10 [(14, 1964), (15, 4186), (16, 5279), (17, 3922), (18, 1684), (19, 404), (20, 42)] [26372265, 44270334, 16799227, 277035, 0, 4783342]
11 [(14, 1511), (15, 2003), (16, 1754), (17, 1014), (18, 369), (19, 85), (20, 10)] [29316942, 38878885, 15721778, 394442, 0, 2693413]
```

Both Python and C use elimination modulo 8191. For a zero-one minor of order $a\le11$, bordering with ones and converting its entries to signs gives the Hadamard bound $(a+1)^{(a+1)/2}/2^a\le1458$. Thus the prime exceeds every possible nonzero minor in absolute value and the modular ranks are exact. The code stops if a graph has a surviving choice, a capacity limit is reached or the graph counts differ from the expected counts.

## Limitations

This is a written reduction with exact finite computation. It uses the five-missing-state theorem of [2], including its computer-assisted part, and [3]. The driver checks the finite reduction, leaving the structural proof and cited results to the reader. The full argument has not been checked in a proof assistant. For large $q$ there is still a gap between 17 and 21. The general avoid-or-compress problem remains open.

## References

1. Marek Szykuła, [Synchronizing Automata: Open Problems](https://arxiv.org/html/2608.24245v2#S2.SS2), Open Problem 4.
2. Qichao Wang and Daoyu Dong, [Avoid-or-Compress Words for Reachable Images Missing Four or Five States](https://arxiv.org/html/2610.39833v2), especially Sections 4, 6.2 and 7 and Appendix B.
3. Dingding Dong and Sammy Luo, [Structure of Tight (k, 0)-Stable Graphs](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p45/pdf/#page=5), Electronic Journal of Combinatorics 32(4), 2025, Theorem 8 (Andrásfai).
