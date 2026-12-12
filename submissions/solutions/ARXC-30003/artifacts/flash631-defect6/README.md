# Compressing a set missing six states in at most 23 letters

## Statement and scope

Let a complete deterministic automaton on $Q$ be strongly connected and synchronizing, with $n=|Q|$. Words act on the right. Write $c(S)$ for the least length of a word $w$ with $|Sw|<|S|$.

**Claim.** If $n\ge16$ and $|S|=n-6$, then $c(S)\le23$. This includes sets which need not be images of the whole automaton.

For $\varnothing\ne A\subsetneq S$, write $r=|A|$ and $q=n-r$. In Open Problem 4 of [1] a word can also succeed by missing a member of $A$. For the extrema of [2] over reachable $S$ we obtain, for all admissible $n,r$,

$$
\min(q,17)\le \mathsf F_{\rm bin}(n,n-6,r)
\le \mathsf F(n,n-6,r)\le\min(q,23).
$$

The lower bound and the upper bound $q$ are from [2, Sections 2, 3 and 7]. The latter suffices when $n<16$. The general Frankl–Pin term in [2, equation (1)] gives 28 at this defect. The improvement applies when $q\ge24$. Conjecture 13 of [2] predicts 17 for $q\ge18$.

## Method

We use the short-pair graphs and image ranks of Wang and Dong [2]. The additional step is to track the **same** two layers, first and last, for a letter entering the nonisolated vertices and every letter that could coexist with it. We reduce the calculation to maps on ten vertices.

### 1. Rank and support

Suppose $n\ge16$ and $c(S)\ge24$. Write $P_h$ for the simple graph of pairs merged by some word of length at most $h$. Layers $P_i\setminus P_{i-1}$ are nonempty for $1\le i\le14$. Indeed, follow a shortest word merging any pair in $S$. The remaining suffix at each step is shortest for the current pair.

Let $D_j$ consist of characteristic rows of $Sw$ for $|w|\le j$. For $j+h\le23$ these are independent sets in $P_h$ of size $n-6$, since a short merge after $w$ would compress $S$. Their union is $Q$ by depth 6. A proper union grows at the next step by strong connectivity.

The real rank of $D_j$ is at least $\min(j+1,n)$ for $j\le23$. Count trajectories with multiplicity until taking the span. If the span stops growing it is invariant under all letter matrices. A reset word followed by paths to all states then gives all coordinate directions. Through depth 23 these trajectory rows are characteristic rows.

Write $\tau$ for minimum vertex cover size, so the maximum independent set has size $n-\tau$. We have $\tau(P_{14})=6$ by the arbitrary-subset bound $c(R)\le14$ for $|R|=n-5$ in [2, Section 6.2]. Indeed, no such $R$ can be independent.

For now suppose $h=13$ or $14$ and $\tau(P_h)=6$. Let $K$ consist of the $k$ nonisolated vertices, with $J=Q\setminus K$. Every row through depth $23-h$ is maximum, includes $J$ and picks $k-6>0$ vertices of $K$. Deleting the columns for $J$ preserves rank since their constant value is recovered from the sum on $K$. Through depth 6 every vertex of $K$ occurs and none occurs in every row, since its neighbors occur too.

The graph on $K$ has a spanning family of disjoint edges and odd cycles. Here are details. Any independent $X\subseteq K$ has $|N(X)|\ge |X|$ for the open neighborhood $N$. Otherwise take a smallest counterexample and a maximum independent set $I$ containing a neighbor of $X$, possible by coverage. Then $I\cap X$ is a proper subset of $X$ and $|N(X)\setminus I|\ge |N(I\cap X)|\ge |I\cap X|$. Replacing $I\cap N(X)$ by $X\setminus I$ increases $|I|$, a contradiction. For any $U\subseteq K$, apply this to $X=U\setminus N(U)$, since $N(X)\subseteq N(U)\setminus U$. This gives Hall's condition on two copies of $K$ linked by adjacency. A perfect matching gives a permutation along edges. Split each even cycle into disjoint edges.

Thus $k-6\le k/2$, so $k\le12$. At $k=12$ there must be six edges in the spanning family and each row picks one endpoint per edge. Rank is at most 7. At $k=11$ there is one odd cycle and every component contributes its maximum possible size. With $p$ components, rank is at most $k-p+1$ by these fixed sums.

On a cycle of length $2s+1\ge5$, the maximum sets are the $2s+1$ translates of $\{0,2,\ldots,2s-2\}$. A nonconsecutive pair appears in at least one such set. It occurs just once precisely when its odd arc has length 3, since an even arc of length $2i$ fits in $s-i$ positions. Each maximum has exactly one such unique pair.

At $h=13$ the rank is at least 11, forcing a spanning 11-cycle. A chord removes at least one of its 11 possible rows, and there must be a chord since there are at least 13 edges. This proves $\tau(P_{13})\le5$. At $h=14$ rank is at least 10. A spanning 11-cycle would have at least three chords, removing at least two rows by the unique-pair observation. The only possibilities left are a 9-cycle plus a disjoint edge on eleven vertices, possibly with extra edges, or $k=10$.

### 2. Eleven vertices

Write $G=P_{14}[K]$. Suppose it contains a 9-cycle and a disjoint edge $ab$. A row chooses a maximum four-set of the cycle and one of $a,b$. Projecting away $a,b$ loses at most one rank, since their sum is fixed. Hence all nine cycle maxima occur through depth 9 and at least eight through depth 8. There is no chord. The cycle neighborhoods of $a,b$ are disjoint and every cross pair of neighbors is consecutive, else some cycle maximum cannot extend. If both neighborhoods are nonempty there are at most three extra edges by degree two and the absence of a square on the cycle. We need at least four. Label the leaf $a$ and let $b$ see $u$ cycle vertices, where $4\le u\le5$ since $b$ occurs.

At most two cycle maxima can occur with $b$. Otherwise there are three distinct four-sets in at most five vertices, any two sharing three. The graph linking cycle maxima sharing three vertices is a 9-cycle, as is seen by shifting the displayed four-set by $\pm2$. Each cycle vertex occurs in four maxima, at least three of which occur through depth 8, so it co-occurs with $a$ by then.

By strong connectivity choose a letter $f$ with $tf=b$ for some $t\ne b$. Its defect $d=n-|Qf|$ is at most $u-3$ since there are $10+u$ edges, at least $d$ pairs in layer 1 and thirteen subsequent nonempty layers. At least $u+1-d\ge4$ neighbors of $b$ have preimages. Those preimages cannot co-occur with $t$ through depth 8 because every such row goes to an independent set.

Consequently $t$ is on the cycle. An isolate co-occurs with everyone and $a$ can miss only $b$. On the cycle $t$ can miss at most its two neighbors, $b$ and one further vertex $w$ from the unique pair of a missing cycle maximum. All four must be used, one for each available neighbor, and $d=u-3$. Layer 14 is therefore a single edge. Since $tw$ is a nonedge, the edge from $b$ to $wf$ must enter at layer 14, or prepending $f$ gives a merge of $tw$ within 14. That edge must be $ab$, as otherwise $P_{13}$ retains the cycle and $ab$, requiring cover size 6. Hence $wf=a$.

No further preimage of $a$ or $b$ is possible. It too would have to miss $t$ by independence or injectivity on each row, and all four possibilities are used. Of the eight observed cycle maxima, only three contain $t$ and only three contain $w$, since their common maximum is missing. A row missing both maps to a row missing both $a,b$, impossible.

### 3. Ten vertices

Now $G=P_{14}[K]$ has independence number 4. Put $M=|E(G)|$. The projected $D_9$ has rank 10. A leaf would force exactly one of the leaf and its neighbor in every maximum set, a linear constraint after expressing the constant as one quarter of the total. Hence minimum degree is at least 2.

Call a letter $f$ mixing if $Jf$ meets $K$. There is one by strong connectivity. All letters are injective on $J$ and $Jf$ is disjoint from $Kf$ since pairs touching $J$ cannot merge in one step. If $v\in Jf\cap K$, then no neighbor of $v$ belongs to $Qf$. Indeed every state occurs in some row through depth 8, which maps to a row containing $v$. Thus $2\le d(f)\le M-13$ for a mixing letter, so $M\ge15$.

Delete edges of $G$ until any further deletion would increase its independence number. The resulting spanning graph is connected, since otherwise its components have fixed contributions to every maximum row of $G$, contrary to rank 10. By Andrásfai's theorem [3, Theorem 8] a connected edge-critical graph with $10=2\cdot4+2$ vertices and independence number 4 is a subdivision of $K_4$ with an even number of internal vertices on each edge. Distributing three pairs of internal vertices among the edges gives six types up to symmetry. There is one type with all three on one edge, two types with a double and a single (adjacent or opposite), and three types with single pairs on a star, triangle or path.

For each type, `cores()` adds arbitrary further edges, dropping a branch as soon as the independent four-sets lose rank 10. Adding edges only removes such sets. Graph isomorphism is used to suppress repeated outputs. All supergraph branches still run.

### 4. A common fiber and two layers

For a mixing letter and each $j\in J\setminus Jf$ the fiber $B=f^{-1}(j)$ is a clique in $K$. It meets each row of $D_8$ exactly once, since the image row contains $j$ and has no collision. It has at least two vertices because no vertex of $K$ occurs in every row. The projected rows of $D_8$ have rank at least 9 and annihilate $4\mathbf 1_B-\mathbf 1_K$. Any two such vectors are proportional, which forces equality because their coordinate values are $3,-1$ and both occur. Thus **one** $B$ works across all mixing letters. For each such letter exactly one member of $J$ is missing from $Jf$, exactly one $v$ enters $K$, and $K\setminus B$ maps into $K\setminus\{v\}$. A nonmixing letter sends $J$ onto itself and $K$ into $K$.

The edges within $B$ belong to layer 1, so $\binom{|B|}{2}\le M-13$. For each candidate letter keep two sets.

* $L$ contains the edges within $B$ and all pairs collapsed by this letter. They belong to layer 1.
* $H$ contains every edge of $G$ which is the image of a nonedge on $K$. Such an edge must enter at layer 14, since otherwise its preimage merges within 14 letters.

For any collection of coexisting letters, the unions of these sets satisfy

$$
L\subseteq E(G),\qquad L\cap H=\varnothing,\qquad
|L|+\max(1,|H|)\le M-12.
$$

This reserves an edge in each intervening layer and in the last layer. It is safe to ignore additional constraints coming from pairs involving $J$.

### 5. Exhaustion of the letter actions

The generated graphs have $M\le17$, so the first-layer bound forces $|B|\le3$. For each clique $B$ of the allowed sizes, let the early candidates be the independent four-sets meeting $B$ once. They must have rank at least 9, cover $K$ and have empty intersection. The code enumerates all letters consistent with the following necessary tests.

1. For a mixing letter choose $v$ and take the pool of independent four-sets containing $v$. For a nonmixing letter use all independent four-sets. This pool contains the projected images of $D_8$ and has rank at least $9-(M-13)$. Indeed multiplication by the letter matrix loses at most $d(f)$ dimensions, and removing constant columns preserves the image rank. By coverage all targets in $K$ come from this pool. In the mixing case remove $v$ from the targets. If $t$ targets remain, $|Qf|\le |J|+1+t$, so $9-t\le M-13$ is necessary.
2. Assign the images one vertex at a time, omitting $B$ from the domain for a mixing letter. In that case start the output row with $v$, since the member of $B$ in each early row fills the missing isolate. Reject violations of the two layer tests as they occur. Discard an early row if its assigned images collide or fail to lie in a pool member. At least nine candidates must remain and at completion they must have rank at least 9.
3. Fix each surviving mixing letter in turn. Allow all enumerated letters, including itself, passing the **joint** layer tests with this fixed letter. This may allow incompatible choices among the other letters, so it can only enlarge the reachable set.
4. Start with $R_0=\varnothing$. Form $R_{i+1}$ by keeping $R_i$ and adding every pair in $G$ that an allowed letter merges or takes into $R_i$. The code represents the common image of $B$ in $J$ by $-1$ for a mixing letter. Distinct image pairs touching $J$ cannot merge within the remaining 13 steps. Thus by induction each actual pair merged within $i\le14$ belongs to $R_i$. In particular $R_{14}$ must be all of $E(G)$.

The calculation finds 28 graphs with 15 edges, five with 16 and one with 17. Across 512 choices of a mixing letter, the largest $|R_{14}|$ is 13. No choice reaches even 15 edges. This rules out the last case and proves the claimed bound.

## Reproduction

Run in this directory with Python 3.12 and NetworkX 3.6.1.

```console
python -I -B check.py
Core counts by edge count {15: 28, 16: 5, 17: 1}
Mixing maps 512 largest reached set 13
```

The program uses integer row operations, exact graph isomorphism and finite set operations. There is no search cutoff. A surviving case or a change in the totals raises an error.

## Limitations

This is a written reduction with an exact computation for its last case. It relies on the five-missing-state compression theorem in [2], including its computer-assisted part, and on [3]. The script checks the ten-vertex case only. Neither the full argument nor those dependencies were checked in a proof assistant. The gap from 17 to 23 remains for large $q$. This leaves the general avoid-or-compress problem open.

## References

1. Marek Szykuła, [Synchronizing Automata: Open Problems](https://arxiv.org/html/2608.24245v2#S2.SS2), Open Problem 4.
2. Qichao Wang and Daoyu Dong, [Avoid-or-Compress Words for Reachable Images Missing Four or Five States](https://arxiv.org/html/2610.39833v2), especially Sections 4, 6.2 and 7 and Appendix B.
3. Dingding Dong and Sammy Luo, [Structure of Tight (k, 0)-Stable Graphs](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p45/pdf/#page=5), Electronic Journal of Combinatorics 32(4), 2025, Theorem 8 (Andrásfai).
