# Compressing a set missing six states in at most 20 letters

## Statement and scope

Let a complete deterministic automaton on $Q$ be strongly connected and synchronizing, with $n=|Q|$. Words act on the right. Write $c(S)$ for the least length of a word $w$ with $|Sw|<|S|$.

**Claim.** If $n\ge16$ and $|S|=n-6$, then $c(S)\le20$. This includes sets which need not be images of the whole automaton.

For $\varnothing\ne A\subsetneq S$, write $r=|A|$ and $q=n-r$. In Open Problem 4 of [1] a word can also succeed by missing a member of $A$. For the extrema of [2] over reachable $S$ we obtain, for all admissible $n,r$,

$$
\min(q,17)\le \mathsf F_{\rm bin}(n,n-6,r)
\le \mathsf F(n,n-6,r)\le\min(q,20).
$$

The lower bound and the upper bound $q$ are from [2, Sections 2, 3 and 7]. The latter suffices when $n<16$. The general Frankl–Pin term in [2, equation (1)] gives 28 at this defect. The improvement applies when $q\ge21$. Conjecture 13 of [2] predicts 17 for $q\ge18$.

## Method

We use the short-pair graphs and image ranks of Wang and Dong [2]. When several letters occur in the same automaton, their forced early merges must fit in a common sequence of pair graphs. They must also act consistently on the same short images. The proof splits according to whether the nonisolated states can be partitioned into the required number of cliques. For a partition, the dimensions of the image spans are forced at every step. Otherwise we generate the core graphs and test possible letters. The code uses exact integer arithmetic.

### 1. Rank and support

Suppose $n\ge16$ and $c(S)\ge21$. Write $P_h$ for the simple graph of pairs merged by a word of length at most $h$. Layers $P_i\setminus P_{i-1}$ are nonempty for $1\le i\le14$. Indeed, follow a shortest word merging any pair in $S$. The remaining suffix at each step is shortest for the current pair.

Let $D_j$ consist of characteristic rows of $Sw$ for $|w|\le j$. Through depth 6 these are independent sets in $P_{14}$ of size $n-6$, since a short merge after $w$ would compress $S$ within 20 letters. Their union is $Q$ by depth 6. A proper union grows at the next step by strong connectivity.

The real rank of $D_j$ is at least $j+1$ for $j\le6$. Count trajectories with multiplicity until taking the span. If the span stops growing it is invariant under all letter matrices. A reset word followed by paths to all states then gives all coordinate directions. Through depth 6 these trajectory rows are characteristic rows.

We have $\alpha(P_{14})=n-6$, where $\alpha$ is the maximum independent set size. Indeed, by the arbitrary-subset bound $c(R)\le14$ for $|R|=n-5$ in [2, Section 6.2], no such $R$ can be independent. Let $K$ consist of the $k$ nonisolated vertices, $G=P_{14}[K]$, $M=|E(G)|$, $J=Q\setminus K$ and $s=k-6$. Every row through depth 6 is maximum, includes $J$ and picks $s=\alpha(G)>0$ vertices of $K$. Deleting the columns for $J$ preserves rank since their constant value is recovered from the sum on $K$. Since $J$ is present from depth zero, the projected rows of $D_h$ cover at least $s+h$ vertices for $0\le h\le6$. Through depth 6 every vertex of $K$ occurs and none occurs in every row, since its neighbors occur too.

The graph $G$ has a spanning family of disjoint edges and odd cycles. Here are details. Any independent $X\subseteq K$ has $|N(X)|\ge |X|$ for the open neighborhood $N$. Otherwise take a smallest counterexample and a maximum independent set $I$ containing a neighbor of $X$, possible by coverage. Then $I\cap X$ is a proper subset of $X$ and $|N(X)\setminus I|\ge |N(I\cap X)|\ge |I\cap X|$. Replacing $I\cap N(X)$ by $X\setminus I$ increases $|I|$, a contradiction. For any $U\subseteq K$, apply this to $X=U\setminus N(U)$, since $N(X)\subseteq N(U)\setminus U$. This gives Hall's condition on two copies of $K$ linked by adjacency. A perfect matching gives a permutation along edges. Split each even cycle into disjoint edges.

Therefore $k-6\le k/2$, giving $7\le k\le12$. In particular $J$ is nonempty. If $k=12$, there can be no odd cycle, because a maximum independent set would pick strictly less than half its vertices. There are six disjoint edges.

### 2. Short products and the split into cases

For a word $u$ let $d(u)=n-|Qu|$ be its defect. Every word of length at most three has defect at most four. For defect five, Lemma 23 of [2] gives $c(S)\le 2(3+5+2)-1=19$, and higher defects give smaller bounds. Also $|P_1|\le M-13$, since the next thirteen layers are nonempty. Each letter $f$ has $d(f)\le |P_1|$, by counting pairs collapsed inside its fibers.

Every letter is injective on $J$ and $Jf$ is disjoint from $Kf$, since no pair touching $J$ merges in one step. Let $V=Jf\cap K$ be the set of entrants and $t=|V|$. There must be some letter with $t>0$ by strong connectivity. For any letter, $t$ states of $J$ are missing from $Jf$. Each has a fiber in $K$ meeting every projected row of $D_5$ exactly once, because its image contains all of $J$ and has no collision. These fibers are disjoint cliques, possibly singletons. In particular $t\le s$.

At $k=7$ the core is a clique, with $M=21$ and $s=1$. Take a letter with $t>0$. The single fiber filling the missing isolate contains all the core states occurring by depth five, at least six states. This gives at least 15 collapsed pairs, exceeding $M-13=8$.

For larger $k$ there are three branches.

* At $k=12$ use the six disjoint edges as slots. The [twelve-state argument](twelve.md) treats separately the cases of a late state and of full coverage by depth five.
* At $8\le k\le11$, if $G$ has a partition into $s$ cliques, use the [block argument](blocks.md). It handles all possible edges between those cliques together.
* For the remaining graphs use Sections 3 to 8 below.

### 3. Generating the graphs

We only keep graphs whose independent $s$-sets cover $K$ and span rank at least 7. Adding edges only removes rows. For ten and eleven vertices we start with spanning subgraphs and try every possible edge addition at every step, so isomorphic intermediate graphs need only be expanded once.

**Eleven vertices.** The spanning family in Section 1 has exactly one odd cycle since $s=5$. Every component contributes its maximum possible size. With $p$ components the rank is at most $k-p+1$ by the fixed sums, so $p\le5$. The cycle has length 3, 5, 7, 9 or 11, with the remaining vertices paired.

**Ten vertices.** Delete edges until any further deletion would increase $\alpha=4$. The resulting graph is called $\alpha$-critical. Its components contribute fixed sizes to every row of $D_6$, so there are at most four. It has no isolate by absence of a common vertex. The spanning family argument applies again, since the original rows are still maximum and cover every vertex. Thus each component $T$ has nonnegative defect $|T|-2\alpha(T)$, and these defects sum to 2.

A connected critical component of defect zero is an edge. A component of defect one is an odd cycle. In each case its spanning family already has the required independence number, so criticality forbids any extra edge. By Andrásfai's theorem [3, Theorem 8], a connected critical component of defect two is a subdivision of $K_4$ with an even number of internal vertices on each edge. Thus the seeds are as follows.

* Two odd cycles of lengths 3 and 7 or 5 and 5, or cycles of lengths 3 and 5 together with an edge, or two triangles together with two disjoint edges.
* One subdivision on 4, 6, 8 or 10 vertices with the remaining vertices paired. Distribute zero to three pairs of internal vertices on the edges of $K_4$. The code tries every distribution up to permutations of the four original vertices.

**Eight and nine vertices.** From the [NetworkX graph atlas](https://networkx.org/documentation/networkx-3.6.1/reference/generated/networkx.generators.atlas.graph_atlas_g.html) on seven vertices, keep those with no independent four-set. Extend by one vertex of minimum degree in all possible ways, retaining graphs with at least 11 edges and still no independent four-set. This includes every possible eight-vertex target and every graph obtained by deleting a minimum-degree vertex from a nine-vertex target. Indeed, deleting that vertex leaves at least $M-\lfloor 2M/9\rfloor\ge11$ edges. On this intermediate list test the eight-vertex conditions, including absence of an independent triple. For nine vertices extend the **whole** intermediate list once more by a minimum-degree vertex, again excluding independent four-sets. At each target size require no isolates, at least 14 edges, rank at least 7 and coverage by the independent $s$-sets.

On an extension, if the new vertex has degree $d$, all older vertices of degree less than $d$ must be its neighbors and none can have old degree below $d-1$. A new independent four-set would consist of the added vertex and an old independent triple with no neighbor of the added vertex. These tests implement the minimum-degree and independence conditions. Isomorphism tests use vertex degrees, row occurrence counts and neighbor data as invariants. A matching invariant alone never removes a graph.

At each size we also test for a partition into $s$ cliques. Enumerate all cliques of size at least two containing the least remaining vertex and recurse on the remaining vertices. No singleton is needed since a singleton would have to appear in every independent $s$-set, although its neighbors occur in such sets. Only graphs without a partition need a separate letter search.

| Core size | With partition | Without partition | Total |
|---:|---:|---:|---:|
| 8 | 178 | 88 | 266 |
| 9 | 9,384 | 7,213 | 16,597 |
| 10 | 47,255 | 31,722 | 78,977 |
| 11 | 42,918 | 16,008 | 58,926 |
| Total | 99,735 | 55,031 | 154,766 |

### 4. Enumerating a letter

Fix the labeled core of each graph without a partition, and put $b=\min(4,M-13)$. For a letter $f$ use a distinct new symbol outside $K$ for the image of each fiber filling a missing isolate. Only the entering set $V$ matters for the other information about $J$. The projected output on a row in $D_5$ consists of $V$ together with those images of its core members which remain in $K$.

List the clique fibers of Section 2 in increasing mask order. Keep input rows meeting each fiber exactly once. There must be enough to cover at least $k-1$ states and span rank at least six. For the $t$ fibers, try every possible $V$ of size $t$ contained in some independent $s$-set. Consider the pool of independent $s$-sets containing $V$. It contains all projected images of $D_5$ under $f$.

* Its rank is at least $6-b$. The letter matrix has rank $n-d(f)$, so multiplication loses at most $d(f)$ dimensions. Projection away from the constant columns preserves the image rank.
* At most $b+1$ states of $K$ lie outside its union. At most one state is missing from the union at depth five, and $|Qf|=n-d(f)$. In particular the neighborhood of $V$ has size at most $b+1$.

Assign each remaining input a value in $K\setminus V$. Each pair collapsed must be an edge of $G$. Discard input rows whose output would contain an edge. This includes rows containing a state sent to a neighbor of an entrant. Prune when too few rows remain for the coverage and rank conditions. For every surviving row the clique fibers supply exactly the missing isolates and no collision occurs. An input row here and below is an independent $s$-set on $K$, lifted by adding $J$ when applying a letter.

Check the defect bound also for $f^2$ and $f^3$. Both $Qf$ and $Qf^2$ contain $J$ because $Sf$ and $Sf^2$ do. From either core part $C$, the loss of size under $f$ is $|C|-|Cf|$ including the temporary symbols. This is exact by injectivity on $J$ and disjointness from $Kf$. The next core part is $V\cup(Cf\cap K)$. Apply the individual tests in Section 5. If no letter with entrants remains, the graph is already excluded. Otherwise generate the letters with $t=0$ too.

### 5. Common layers and common rows

For a letter let $L$ be its collapsed pairs, and let $H$ denote the edges of $G$ that are images of nonedges on $Q$, including a pair from $J$ and $K$ that maps to an entrant and a neighbor. Each member of $H$ must first merge at length 14. An earlier merge would pull back to a merge within 14 for its nonedge preimage. For any group of coexisting letters, use $L,H$ for the respective unions. Necessarily

$$
L\subseteq E(G),\qquad L\cap H=\varnothing,\qquad
|L|+\max(1,|H|)\le M-12.
$$

This reserves one edge in each intervening layer and at least one in the last. The test is monotone, so it also applies during partial assignment.

Now fix any collection of letters required to coexist.

1. Start with $L$ and repeatedly add edges that some chosen letter maps into the current set. After $h-1$ expansions this is a subset of $P_h$. For $2\le h\le13$ it cannot intersect $H$ and has size at most $M-(13-h)-\max(1,|H|)$ by the remaining layers.
2. Start with $H$ and repeatedly add images under the chosen letters, following edges of $G$ only. After $j$ expansions these edges still need at least $14-j$ steps to merge, since a shorter continuation would shorten a merge from $H$. For $1\le j\le12$ they avoid $L$. Reserve at least $\max(1,|L|)$ edges for the first layer and one for each of layers 2 through $13-j$. This leaves at most $M-12+j-\max(1,|L|)$ reached edges.
3. Intersect the surviving input rows for the chosen letters to get a family containing the projected $D_5$. Start with this family. For $h=4,3,\ldots,0$ keep the rows whose image under every chosen letter belongs to the preceding family. By induction each step retains the projected $D_h$. Thus the family must have rank at least $h+1$ and cover at least $s+h$ vertices. If it stops shrinking, the remaining tests already hold.

### 6. Reachability and a decreasing sequence of ranks

A pool of letters must pass two tests if it contains a genuine alphabet.

* Starting from its collapsed pairs, the expansion in Section 5 must reach every edge of $G$ by depth 14. Every shortest merge of length at most 14 stays on edges of $G$ until collision since each remaining suffix merges in at most 13 steps. A distinct pair touching $J$ cannot do so.
* The directed graph on $K$ and a single vertex representing $J$ must be strongly connected. Include each letter's arrows on $K$, arrows to the extra vertex for fibers and arrows from it to the entrants. Contracting $J$ preserves strong connectivity.

Both tests only get easier when we add letters.

Start with the family $A_6$ of all independent $s$-sets in $G$, and the pool of all maps passing Section 5 individually. Suppose the current family $A_d$ contains the projected $D_d$, $1\le d\le6$. For each letter $f$ in the pool form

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
* Some letter has a surviving input family of rank strictly less than that of $A_6$. Otherwise every letter preserves the lifted span of $A_6$, impossible by Section 6.
* Some letter sends a nonedge on $Q$ to an edge of $G$. Follow a shortest merge starting at a nonedge until the merge distance drops from 15 to 14. Such a path exists by synchronization and noncompleteness of $P_{14}$.
* For every row in $A_6\setminus A_0$, take the smallest $d$ with that row in $A_d$. At least one letter must fail to retain the row at depth $d$, by the exact intersection defining $A_{d-1}$.

At each node we keep the chosen letters and a pool containing every possible completion being considered. Reject the node if the pool fails reachability. Among requirements without a chosen witness, select one with the fewest candidates. If it has none, reject. Otherwise branch on its first witness in pool order. Keep that witness, discard earlier witnesses for this requirement and discard every letter failing the common distance tests of Section 5 with the chosen letters. Its row tests on families are no longer needed, since Section 6 has already restricted the pool. In any true completion the actual first witness occurs on one branch and the entire completion remains available there.

The program would report a survivor as soon as the chosen letters met every requirement with a pool still passing reachability. This stopping rule can leave false positives, but it cannot discard a genuine example.

### 8. A second search by exact distance

If the rank or witness recursion reaches its node limit we start over on the same graph, keeping only the individual letter tests. We never count a limit as an exclusion. Let $L_h=P_h\setminus P_{h-1}$ be the exact distance layer. Suppose we have chosen the layers before $h$. At $h=1$ the increment forced by a letter is its set of collapsed pairs. At $2\le h\le13$ it is the set of edges of $G$ mapping to $L_{h-1}$ under the letter, less the already assigned pairs. The true $L_h$ is exactly the union of these increments over the alphabet. A shortest merge gives one inclusion and prepending a letter gives the other.

Enumerate the distinct nonempty unions of increments that leave at least one edge for each later layer through 14. This is done by starting with all individual increments and adjoining each in turn to the unions already formed, discarding oversized unions. Any partial union of a feasible choice still fits.

For a proposed union keep only letters whose increment is contained in it. For a retained letter, its forced distance-14 set $H$ from Section 5 must still fit after reserving one edge for each remaining earlier layer. Following $H$ forward under powers of that letter for up to $13-h$ steps along edges of $G$ yields only pairs outside the first $h$ layers. Also if $d(f)=4$, no pair in $Qf$ belongs to $P_2$, since otherwise a word of length at most three would have defect at least five.

Check that the retained pool still realizes all layers chosen so far, and that both reachability tests of Section 6 hold. Continue with this smaller pool. Reaching the end of layer 13 would leave the graph unresolved. Every real alphabet remains available along the branch of its true layers.

### 9. Results

The late-state check on twelve vertices excluded 656,905,384 pairs of letters. The full-coverage check excluded all 88 pools. For the nine block patterns, all 278 starting cases were excluded.

Of the 55,031 graphs without a clique partition, 54,855 were excluded by the rank and witness search. The other 176 reached a node limit. The independent layer search excluded all 176. No limit or error is counted as a proof.

The driver prints the following totals. The rank totals count only graphs completed by that method. The layer totals count only the others.

| Search | Counters in output order |
| --- | --- |
| Rank | 309,979,086 · 528,241,452 · 236,235,815 · 25,146,499 · 0 · 80,519,625 |
| Layers | 3,151,167 · 7,315,327,500 · 10,859,275 |

The rank counters give the number of mixing maps generated, all maps generated, maps retained after the individual tests, witness nodes, survivors and calls to the rank recursion. The layer counters give recursive calls, the sum of retained pool sizes over candidate layers, and maps retained initially.

All branches of the assumption $c(S)\ge21$ have now led to contradictions. Hence $c(S)\le20$. Applying the avoidance bound gives the stated inequality for the extrema.

## Reproduction

Use Python 3.12 with NetworkX 3.6.1. Build the three C11 libraries in this directory. On Linux with GCC or Clang use

```sh
for name in replayf block letters
do
    cc -O3 -std=c11 -fPIC -shared "$name.c" -o "$name.so" || exit 1
done
python -I -B check.py
```

On Windows the libraries have the suffix `.dll`. With the Clang toolchain packaged with Lean 4.36.0 we used

```powershell
$p = lean --print-prefix
foreach ($n in @("replayf", "block", "letters")) {
    & "$p/bin/clang.exe" -nostdinc -isystem "$p/include/clang" --sysroot $p "-L$p/lib" -fuse-ld=lld -O3 -std=c11 -Werror -Wall -mpopcnt -shared "$n.c" -o "$n.dll" -lucrtbase "-Wl,--threads=1"
    if ($LASTEXITCODE) { exit 1 }
}
python -I -B check.py
```

The driver requires no saved graph lists. It runs the two twelve-state checks, the nine block patterns and then the graph generation and letter tests. The C libraries use shared scratch arrays. Calls within one process must be serial. The driver stops on a survivor, an unhandled limit, an inconsistent count or an error. The driver calls the second search in Section 8 if the rank or witness recursion reaches its node limit. That search must finish independently with no possible layer sequence. Other errors, including storage exhaustion before those limits, stop the driver.

The run can take hours. We ran the checks in stages, using Windows and a Linux CPU runtime. We checked the regenerated graphs against the original inputs in order, then matched the shuffled Linux jobs to those inputs by size, index and full adjacency mask. We compared the compiler token streams of the C searches with the versions used for the runs. In the rank search we increased the capacity for distinct row intersections from 8,192 to 32,768. This changes storage capacity only. The table stores indices into an insertion-ordered list. The program scans this list, so changing the capacity leaves all completed traversals unchanged. The one graph that filled the original table was rechecked with the larger build and was also excluded independently by the layer search. The totals count it once under the rank search. We used the Windows build for the layer checks. The work limit there is two billion retained entries per graph.

For a zero-one minor of order $a\le12$, bordering with ones and converting its entries to signs gives the Hadamard bound $(a+1)^{(a+1)/2}/2^a<4300$. Thus the prime 8191 exceeds every possible nonzero minor in absolute value. Ranks obtained by elimination modulo this prime are exact.

## Limitations

This is a written reduction with exact finite computation. It uses the five-missing-state theorem of [2], including its computer-assisted part, and [3]. The driver checks the finite reduction, leaving the structural proof and cited results to the reader. The full argument has not been checked in a proof assistant. For large $q$ there is still a gap between 17 and 20. The general avoid-or-compress problem remains open.

## References

1. Marek Szykuła, [Synchronizing Automata: Open Problems](https://arxiv.org/html/2608.24245v2#S2.SS2), Open Problem 4.
2. Qichao Wang and Daoyu Dong, [Avoid-or-Compress Words for Reachable Images Missing Four or Five States](https://arxiv.org/html/2610.39833v2), especially Sections 4, 6.2 and 7 and Appendix B.
3. Dingding Dong and Sammy Luo, [Structure of Tight (k, 0)-Stable Graphs](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p45/pdf/#page=5), Electronic Journal of Combinatorics 32(4), 2025, Theorem 8 (Andrásfai).
