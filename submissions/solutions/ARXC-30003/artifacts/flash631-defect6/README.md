# Compressing a set missing six states in at most 22 letters

## Statement and scope

Let a complete deterministic automaton on $Q$ be strongly connected and synchronizing, with $n=|Q|$. Words act on the right. Write $c(S)$ for the least length of a word $w$ with $|Sw|<|S|$.

**Claim.** If $n\ge16$ and $|S|=n-6$, then $c(S)\le22$. This includes sets which need not be images of the whole automaton.

For $\varnothing\ne A\subsetneq S$, write $r=|A|$ and $q=n-r$. In Open Problem 4 of [1] a word can also succeed by missing a member of $A$. For the extrema of [2] over reachable $S$ we obtain, for all admissible $n,r$,

$$
\min(q,17)\le \mathsf F_{\rm bin}(n,n-6,r)
\le \mathsf F(n,n-6,r)\le\min(q,22).
$$

The lower bound and the upper bound $q$ are from [2, Sections 2, 3 and 7]. The latter suffices when $n<16$. The general Frankl–Pin term in [2, equation (1)] gives 28 at this defect. The improvement applies when $q\ge23$. Conjecture 13 of [2] predicts 17 for $q\ge18$.

## Method

We use the short-pair graphs and image ranks of Wang and Dong [2]. When several letters occur in the same automaton, their forced early merges must fit in a common sequence of pair graphs. They must also act consistently on the same short images. We test both conditions on up to three letters at a time, then use the surviving letters to bound reachability.

### 1. Rank and support

Suppose $n\ge16$ and $c(S)\ge23$. Write $P_h$ for the simple graph of pairs merged by a word of length at most $h$. Layers $P_i\setminus P_{i-1}$ are nonempty for $1\le i\le14$. Indeed, follow a shortest word merging any pair in $S$. The remaining suffix at each step is shortest for the current pair.

Let $D_j$ consist of characteristic rows of $Sw$ for $|w|\le j$. Through depth 8 these are independent sets in $P_{14}$ of size $n-6$, since a short merge after $w$ would compress $S$ within 22 letters. Their union is $Q$ by depth 6. A proper union grows at the next step by strong connectivity.

The real rank of $D_j$ is at least $j+1$ for $j\le8$. Count trajectories with multiplicity until taking the span. If the span stops growing it is invariant under all letter matrices. A reset word followed by paths to all states then gives all coordinate directions. Through depth 8 these trajectory rows are characteristic rows.

We have $\alpha(P_{14})=n-6$, where $\alpha$ is the maximum independent set size. Indeed, by the arbitrary-subset bound $c(R)\le14$ for $|R|=n-5$ in [2, Section 6.2], no such $R$ can be independent. Let $K$ consist of the $k$ nonisolated vertices, $G=P_{14}[K]$, $M=|E(G)|$, $J=Q\setminus K$ and $s=k-6$. Every row through depth 8 is maximum, includes $J$ and picks $s=\alpha(G)>0$ vertices of $K$. Deleting the columns for $J$ preserves rank since their constant value is recovered from the sum on $K$. Through depth 6 every vertex of $K$ occurs and none occurs in every row, since its neighbors occur too.

The graph $G$ has a spanning family of disjoint edges and odd cycles. Here are details. Any independent $X\subseteq K$ has $|N(X)|\ge |X|$ for the open neighborhood $N$. Otherwise take a smallest counterexample and a maximum independent set $I$ containing a neighbor of $X$, possible by coverage. Then $I\cap X$ is a proper subset of $X$ and $|N(X)\setminus I|\ge |N(I\cap X)|\ge |I\cap X|$. Replacing $I\cap N(X)$ by $X\setminus I$ increases $|I|$, a contradiction. For any $U\subseteq K$, apply this to $X=U\setminus N(U)$, since $N(X)\subseteq N(U)\setminus U$. This gives Hall's condition on two copies of $K$ linked by adjacency. A perfect matching gives a permutation along edges. Split each even cycle into disjoint edges.

Thus $k-6\le k/2$, so $k\le12$. At $k=12$ there must be six edges in the spanning family and each row picks one endpoint per edge. Rank is at most 7. The rank of $D_8$ is at least 9, so $9\le k\le11$.

### 2. Letters entering the core

Call a letter $f$ mixing if $V=Jf\cap K$ is nonempty. At least one is mixing by strong connectivity since $J$ is nonempty. Set $t=|V|$ and $d(f)=n-|Qf|$. The first layer has at least $d(f)$ edges, by counting pairs inside each fiber. Thus $d(f)\le M-13$. No neighbor of a vertex in $V$ belongs to $Qf$. Every state occurs in some row of $D_7$ and each such row maps to an independent set containing $V$.

Each letter is injective on $J$ and $Jf$ is disjoint from $Kf$ since no pair touching $J$ merges in one step. Thus $t$ isolates are missing from $Jf$. Each has a fiber $B_i\subseteq K$ meeting every row of $D_7$ exactly once, since the image row contains that isolate and has no collision. These fibers are disjoint cliques of size at least two, because no vertex in $K$ occurs in all the rows. The remaining vertices map into $K\setminus V$.

We have $t\le k-8$. Indeed, if the fibers cover $K$, then $t=s$, so the equal sums on the fibers give at least $s-1$ independent constraints, leaving rank at most 7. Otherwise the $t$ vectors $s\mathbf1_{B_i}-\mathbf1_K$ are independent by comparing a coordinate outside the fibers with one in each. All annihilate $D_7$ restricted to $K$, which has rank at least 8.

### 3. Generating the graphs

We only keep graphs whose independent $s$-sets cover $K$ and span rank at least 9. Adding edges only removes rows. For ten and eleven vertices we start with spanning subgraphs and try every possible edge addition at every step, so isomorphic intermediate graphs need only be expanded once.

**Eleven vertices.** The spanning family in Section 1 has exactly one odd cycle since $s=5$. Every component contributes its maximum possible size. With $p$ components the rank is at most $k-p+1$ by the fixed sums, so $p\le3$. This gives an 11-cycle, a 9-cycle plus an edge or a 7-cycle plus two edges.

**Ten vertices.** Delete edges until any further deletion would increase $\alpha=4$. The resulting graph is called $\alpha$-critical. Its components contribute fixed sizes to every row of $D_8$, so there are at most two. It has no isolate by absence of a common vertex. The spanning family argument applies again, since the original rows are still maximum and cover every vertex. Thus each component $T$ has nonnegative defect $|T|-2\alpha(T)$, and these defects sum to 2.

A connected critical component of defect zero is an edge. A component of defect one is an odd cycle. In each case its spanning family already has the required independence number, so criticality forbids any extra edge. By Andrásfai's theorem [3, Theorem 8], a connected critical component of defect two is a subdivision of $K_4$ with an even number of internal vertices on each edge. Therefore we start with two odd cycles of lengths 3 and 7 or 5 and 5, a single ten-vertex subdivision, or an eight-vertex subdivision plus one edge. The subdivisions allocate three or two pairs of internal vertices to the edges of $K_4$. Two occupied edges can be adjacent or opposite. Three distinct occupied edges form a star, triangle or path.

**Nine vertices.** Here $D_8$ has rank 9. A leaf would force exactly one of the leaf and its neighbor in each maximum set, a linear constraint after expressing the constant as one third of the row sum. Hence the minimum degree is at least 2. Take a mixing letter with unique entrant $v$ and fiber $B$. We have $M\ge15$ since $d(f)\ge\deg_G(v)$.

Let $H$ be the complement of $G$ on $K$. Project $D_7$ onto $T=K\setminus B$. Its rows become pairs. They span all coordinates of $T$ since the rank-8 span on $K$ is exactly the hyperplane $2x(B)=x(T)$, where $x(U)$ denotes the sum on $U$. This projects onto the full space on $T$. Thus the graph formed by the pairs cannot be bipartite, since opposite signs on the two parts would annihilate the rows.

The letter maps each such pair to an edge in the graph induced on the neighbors of $v$ in $H$. This graph cannot be bipartite either, as a bipartition pulls back. It has no triangle since $H$ has no four-clique, and it has at most six vertices by minimum degree in $G$. A shortest odd cycle is therefore an induced pentagon. A sixth vertex, if present, sees an independent subset of the pentagon, giving three choices up to symmetry. We enumerate all remaining edges of $H$ among the other vertices and between them and this neighborhood, sorting the other vertices by their neighborhoods there. The program rejects four-cliques of $H$, tests the degree and edge bounds on $G$, and checks rank and coverage as above.

### 4. Enumerating a letter

Work on the labeled core of each graph, inventing a distinct symbol outside $K$ for the image of each fiber. The other information needed about $J$ is just the entering set $V$. On a row in $D_7$ the projected output consists of $V$ together with the images in $K$ of its other members. For $t=0$ this is the ordinary action on $K$.

The program lists the cliques of Section 2 in increasing mask order to avoid repetitions. It retains possible input rows that meet each clique once. There must be enough such rows to cover $K$ and span rank at least 8. For each $V$ of size $t$, consider the pool of independent $s$-sets containing $V$. This pool contains the projected images of $D_7$.

* Its rank is at least $8-(M-13)$. The full letter matrix has rank $n-d(f)$, so multiplication loses at most $d(f)$ dimensions. Projecting away the constant columns preserves the image rank.
* At most $M-13$ vertices of $K$ lie outside the pool's union, since every vertex of $Q$ belongs to a row of $D_7$ and $|Qf|=n-d(f)$. This also bounds the number of neighbors of $V$.

Assign each remaining input a value in $K$ outside $V$ and its neighborhood. Drop any candidate input row whose output contains an edge or a collision. Prune when the remaining rows fail coverage or rank. Each collapsed pair must be an edge of $G$, so none can be contained in an independent row.

### 5. Common layers and common rows

For a letter let $L$ be its collapsed pairs, and let $H$ now denote the edges of $G$ that are images of nonedges on $K$. Each member of $H$ must first merge at length 14. An earlier merge would pull back to a merge within 14 for its nonedge preimage. For any group of coexisting letters, use $L,H$ for the respective unions. Necessarily

$$
L\subseteq E(G),\qquad L\cap H=\varnothing,\qquad
|L|+\max(1,|H|)\le M-12.
$$

This reserves one edge in each intervening layer and at least one in the last. The test is monotone, so it also applies during partial assignment.

Apply two further tests to groups of at most three letters.

1. Start with $L$ and repeatedly add the edges which some group member maps into the current set. After $h-1$ expansions this is a subset of $P_h$. For $h\le13$ it cannot intersect $H$ and can contain at most $M-14+h$ edges by the later nonempty layers.
2. Intersect the surviving input rows of the group to get a family containing $D_7$ projected to $K$. Starting with this family, for $h=6,5,\ldots,0$ keep the rows whose image under every group member belongs to the preceding family. By induction each step retains the projected $D_h$. The family must therefore have rank at least $h+1$ and cover at least $s+h$ vertices. The latter follows from the growth of the full union with $J$ removed. If the family stops shrinking, the remaining tests already hold.

### 6. Testing possible alphabets

Say a pool of letters passes the reachability test when it has both properties below.

* Starting from its collapsed pairs, the expansion in Section 5 reaches every edge of $G$ by depth 14. For a true alphabet every shortest merge of length at most 14 stays on edges of $G$ until collision, because each remaining suffix merges in at most 13 steps. A distinct pair touching $J$ cannot do so.
* The directed graph on $K$ and a single vertex representing $J$ is strongly connected. Include the arrows on $K$, arrows to this extra vertex for fibers, and arrows from it to the entrants. Contracting $J$ preserves strong connectivity.

Both properties persist when we add letters. Fix a possible mixing letter $f$. Start with all letters passing the tests with $f$, including $f$ itself if it passes alone. Reject $f$ if this pool fails reachability. For each other member $g$, take the subpool of letters $u$ passing the group tests with $f,g$. If that subpool fails reachability, delete $g$. Repeat until the pool fails or no further deletion occurs.

If $f$ belongs to a genuine alphabet then no member of that alphabet can be deleted first. Every tested triple from it would pass, and its whole alphabet would still be in the relevant subpool. Thus even an alphabet of unbounded finite size is covered by these tests.

No mixing letter survives. By Section 2 this contradicts strong connectivity, proving the claim.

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

The driver generates every graph afresh. It prints $k$, the graph counts by edge count and four totals. In order these are mixing maps, all maps generated on graphs having mixing maps, mixing maps passing the initial pool test and final survivors.

```
9 [(15, 113), (16, 207), (17, 176), (18, 60), (19, 6)] [53313, 270419, 339, 0]
10 [(14, 482), (15, 728), (16, 576), (17, 237), (18, 55), (19, 4)] [205717, 408818, 675, 0]
11 [(14, 134), (15, 115), (16, 65), (17, 19), (18, 5)] [23006, 38682, 22, 0]
```

Python uses integer elimination. The C rank tests use arithmetic modulo 8191. For a zero-one minor of order $a\le11$, bordering with ones and converting its entries to signs gives the Hadamard bound $(a+1)^{(a+1)/2}/2^a\le1458$. Thus the prime exceeds every possible nonzero minor in absolute value and the modular ranks are exact. The code stops on a surviving map, a capacity error or changed totals.

## Limitations

This is a written reduction with exact finite computation. It uses the five-missing-state theorem of [2], including its computer-assisted part, and [3]. The driver checks the finite reduction, leaving the structural proof and cited results to the reader. The full argument has not been checked in a proof assistant. For large $q$ there is still a gap between 17 and 22. The general avoid-or-compress problem remains open.

## References

1. Marek Szykuła, [Synchronizing Automata: Open Problems](https://arxiv.org/html/2608.24245v2#S2.SS2), Open Problem 4.
2. Qichao Wang and Daoyu Dong, [Avoid-or-Compress Words for Reachable Images Missing Four or Five States](https://arxiv.org/html/2610.39833v2), especially Sections 4, 6.2 and 7 and Appendix B.
3. Dingding Dong and Sammy Luo, [Structure of Tight (k, 0)-Stable Graphs](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p45/pdf/#page=5), Electronic Journal of Combinatorics 32(4), 2025, Theorem 8 (Andrásfai).
