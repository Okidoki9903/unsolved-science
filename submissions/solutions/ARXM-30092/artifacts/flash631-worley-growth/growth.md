# Growth in sequentially differential distributive lattices

Research note on [Worley, Problem 42, p. 4](https://arxiv.org/pdf/2509.25446v3#page=4), following [Stanley, §2, pp. 146–147](https://math.mit.edu/~rstan/pubs/pubfiles/78.pdf#page=2).

Worley asks, “Is it possible to describe the necessary rate of growth?” There are two different quantifiers in this question. How slowly can an individual realizable sequence grow? How fast must we require each step to grow if we want **every** sequence satisfying those requirements to work?

**Theorem 1 (minimum exponential rate).** Suppose an integer sequence $r=(r_0,r_1,\ldots)$ is realized in a distributive lattice of unbounded rank. If it is bounded below and unbounded above, then it is eventually strictly increasing and

$$
r_n\ge 2^{n-O(\sqrt n)},\qquad
\liminf_{n\to\infty}r_n^{1/n}\ge 2.
$$

This includes every $r$ tending to $+\infty$. The hypotheses allow negative terms and impose no monotonicity. For each integer $a\ge1$, the sequence $r_n=a\,2^n$ is realizable. Thus the minimum possible lower exponential rate is exactly $2$, even with $r_0=a$ fixed.

There is a stronger lower bound. Write $L_0(x)=x$ and $L_{i+1}(x)=\log_2 L_i(x)$, using arguments large enough that these quantities are positive. For every fixed integer $j\ge0$ and every fixed real $\varepsilon>0$, all sufficiently large $n$ satisfy

$$
\min\{r_n,r_{n+1}-r_n\}\ \ge
\frac{2^n}{8\cdot16^j\,D_{j,\varepsilon}(n)},\qquad
D_{j,\varepsilon}(x)=
\left(\prod_{i=0}^{j-1}L_i(x)\right)L_j(x)^{1+\varepsilon}.
$$

The empty product is $1$. The starting index may depend on $r,j,\varepsilon$. In particular the cases $j=0,1$ have denominators proportional to $n^{1+\varepsilon}$ and $n(\log_2 n)^{1+\varepsilon}$ respectively.

**Theorem 2 (uniform ratio guarantees).** Consider nondecreasing positive integer sequences. The conditions $r_k\ge k r_{k-1}$ for every $k\ge1$ guarantee existence. For a fixed $r_0=a$, it suffices to impose

$$
r_k\ge f_a(k)r_{k-1},\qquad
f_a(k)=
\begin{cases}
k & 1\le k\le a,\\
k-1 & k>a .
\end{cases}
$$

Both guarantees are sharp at each step where the stated factor exceeds $1$. More precisely, lower that factor at any one index to any smaller real number. Even if the factors at all other indices are increased to any prescribed finite real numbers, there is a nondecreasing positive integer sequence meeting the new requirements that has no realization. A factor of $1$ is already implicit in the class of sequences.

Theorems 1 and 2 give different rates because the second must tolerate arbitrarily large jumps at earlier ranks. In particular, an individual sequence may grow more slowly than the factors in Theorem 2 require. Section 7 shows why the exponential rate alone cannot decide existence. The [slow example](slow.md) and the [comparison through the last logarithm](envelope.md) locate the minimum more precisely.

## 1. Passing to finite ideals

In [Stanley, Definition 2.1](https://math.mit.edu/~rstan/pubs/pubfiles/78.pdf#page=2), the poset is graded, locally finite, and has a least element. Two distinct elements have equally many common lower and common upper covers. Each element of rank $s$ has $r_s$ more upper covers than lower covers. The remark following Stanley's Proposition 2.3 allows arbitrary parameters at absent ranks. This is why a necessary asymptotic bound needs unbounded rank. If all $r_s>0$, every element has an upper cover, so this qualification is automatic.

We give the ideal representation directly. In a distributive lattice $L$ satisfying these hypotheses, let $Q$ be the poset of nonzero join-irreducible elements of $L$. Such an element $p$ cannot be a join of two strictly smaller elements. Each interval $[0,x]$ is finite, so induction in this interval writes $x$ as the join of all members of $Q$ below it, with the empty join interpreted as $0$. Join-irreducibility in this interval agrees with that in $L$, since any expression $p=u\vee v$ already has $u,v\le p$. Distributivity gives

$$
p\le u\vee v\quad\Longrightarrow\quad
p=(p\wedge u)\vee(p\wedge v)
\quad\Longrightarrow\quad p\le u\ \text{or}\ p\le v .
$$

By induction the same holds for nonempty finite joins. Thus $x\mapsto\{p\in Q:p\le x\}$ and $I\mapsto\bigvee I$ are inverse order maps between $L$ and the finite ideals of $Q$, where an ideal means a downward closed set. Every point of $Q$ has finitely many predecessors.

In this representation an upward step adds one minimal point of $Q\setminus I$, and a downward step deletes one maximal point of $I$. Indeed, whenever $I\subsetneq J$ are finite ideals, a minimal point of $J\setminus I$ can be added first. Rank is therefore cardinality. Two distinct ideals have a common lower cover precisely when their differences in both directions have size one. This is also the criterion for a common upper cover, with the unique covers given by intersection and union respectively. The ideal lattice is distributive and locally finite. Thus for the converse construction we need only verify the cover counts.

Write $A(I)$ for the addable points and $M(I)$ for the maximal points. Write $D(x)=\{y\in Q:y<x\}$ and $b(I)=|\{x:D(x)=I\}|$. The required equation is

$$
|A(I)|-|M(I)|=r_{|I|}. \tag{1}
$$

All these counts are finite in a realization. At each rank there are only finitely many ideals, by induction from the bottom using (1). Thus for any finite rank cutoff we can list all points belonging or addable to any ideal through that rank, with no repetitions. This is the counting list used in the formal proof. Neither the order relation nor the test for downward closure is restricted to the list.

## 2. An insertion formula and a construction

For a sequence $r$ put $\Delta r_s=r_{s+1}-r_s$, and use $\Delta^m$ for iteration. Let $I$ have $n$ points and $m=|M(I)|$. For $m\ge1$ define

$$
t(I)=|\{p\in I\setminus M(I):\{x\in I:p<x\}=M(I)\}|.
$$

In particular $0\le t(I)\le n-m$. We claim

$$
b(\varnothing)=r_0,\qquad
b(I)=\Delta^m r_{n-m}+2\,\mathbf 1_{\{m=1\}}+(-1)^m t(I)
\quad(n\ge1). \tag{2}
$$

Indeed, $D(x)\subseteq I$ holds precisely for points in $I$ or addable to $I$. Thus (1) is equivalent to

$$
\sum_{J\subseteq I,\ J\text{ ideal}} b(J)
=r_n+n+|M(I)|=:F(I). \tag{3}
$$

Take the alternating sum of (3) over $I\setminus S$ for $S\subseteq M(I)$, with signs $(-1)^{|S|}$. On the left each proper subideal $J$ omits a maximal element of $I$, so the terms involving it cancel in pairs. Only $b(I)$ remains. On the right the $r$ terms give $\Delta^m r_{n-m}$, and cardinality gives $\mathbf 1_{\{m=1\}}$. The original maxima still present contribute the same indicator. A nonmaximal $p$ can become maximal only if all its strict successors in $I$ belong to $M(I)$ and are deleted. Summing over deletions cancels its contribution unless those successors are exactly $M(I)$, in which case the contribution is $(-1)^m$. This proves (2).

Here is the converse, including the existence of the infinite poset when the counts allow it. Start with $r_0$ incomparable minimal points. For $n=1,2,\ldots$, list the size-$n$ ideals of the finite poset constructed so far. For each such $I$ insert the number of fresh points given by (2), with strict predecessor set exactly $I$. Points added at one stage are mutually incomparable. The rule defines a partial order because each prescribed predecessor set is downward closed. If a count is negative the construction fails. Otherwise each stage is finite and leaves all previous comparisons unchanged.

A point added at stage $n$ belongs only to ideals of size at least $n+1$. Thus every finite ideal of size $n$ in the union was already present when its count was assigned, and every point assigned to it retains its strict predecessor set. The reverse implication from (2) to (3) follows by induction on $|I|$. The difference between the two sides of (3) has zero alternating sum over deletions of maxima by (2) and the cancellation just proved. All nonempty deletions have zero difference by induction. The empty deletion therefore has zero difference too. This gives (1), and positive $r$ ensures unbounded rank. This construction refines the insertion procedure described by [Worley, §2](https://arxiv.org/pdf/2603.23741#page=2).

The stages are forced in any realization. The points with fewer than $n$ strict predecessors form a down-set, since $y<x$ implies $D(y)\cup\{y\}\subseteq D(x)$. Every size-$n$ ideal lies in that down-set. Conversely each size-$n$ ideal in the down-set is an ideal of the full poset. Once this down-set is known, (2) therefore specifies all points with exactly $n$ predecessors, up to permuting points with the same predecessor set. This proves by induction that a negative count really precludes a realization.

For $r_n=a\,2^n$, the difference $\Delta^m r_{n-m}$ is $a\,2^{n-m}\ge n-m$. Formula (2) is nonnegative at every step. This proves the existence assertion of Theorem 1.

## 3. Differences from freely addable points

Fix an ideal $I$ of size $s$ and a nonempty set $U\subseteq A(I)$ of size $m$. Every $I\cup T$ for $T\subseteq U$ is an ideal. Set

$$
B_I(U)=|\{x\notin I\cup U:D(x)\setminus I=U\}|,\qquad
C_I(U)=|\{p\in M(I):p<u\text{ for every }u\in U\}|.
$$

We will use the identity

$$
\Delta^m r_s=B_I(U)-2\,\mathbf 1_{\{m=1\}}+(-1)^{m+1}C_I(U). \tag{4}
$$

To prove it, sum (1) for $I\cup T$ with signs $(-1)^{m-|T|}$. A point outside $I\cup U$ is addable exactly when its missing predecessors form a subset of $T$. The alternating sum counts it once if that missing set is $U$ and zero times otherwise. Only finitely many points enter these sums, since there are finitely many sets $T$ and each has finitely many addable points. The points of $U$ themselves contribute $m-|T|$ addable points and $|T|$ new maxima. Their difference contributes $-2$ for $m=1$ and zero otherwise. An old maximum remains precisely when no point above it was chosen. Its alternating sum vanishes unless it lies below all of $U$, in which case only $T=\varnothing$ contributes. Subtracting this maximum count gives the last term of (4).

## 4. Proof of the lower bound

### Recovering positive increments even for signed sequences

Choose an integer $K\ge0$ with $r_n\ge-K$ throughout. Set $H=6K+32$, and take a rank $b$ with $r_b\ge H$. We claim that if $r_i\ge0$ for $b\le i\le s$, then
$$
\Delta^3 r_u\ge0 \qquad(s\le u\le s+2K+10).
$$
Start at any ideal of size $b$, which has at least $H$ addable points. Choose $H$ of them and adjoin them one at a time. At the end of a full batch these $H$ points are maximal, since they were incomparable. If this rank is at most $s$, equation (1) gives at least $H$ addable points again. Repeat until only $t<H$ steps remain to rank $s$. Take these steps from a fresh batch. At rank $s$ there are at least $H-t$ unused points, and also at least $t$ addable points by the $t$ new maxima and (1). Hence there are at least $H/2$ addable points. Adjoin $u-s$ of them. At least three of the others are still addable, proving the claim by (4) at order three. Independently, $r_u\ge3$ alone suffices for $\Delta^3r_u\ge0$ by (1) and (4).

If no term from rank $b$ on is negative, the claim shows that the integer second differences are nondecreasing from there on. They cannot stay at most $-1$ forever, since this would eventually give only negative increments and violate the lower bound. They are therefore eventually nonnegative.

Otherwise let $q$ be the first negative rank after $b$. We have $\Delta r_{q-1}\le-1$. Some $j\in[q,q+K]$ has $\Delta r_j\ge0$, since $K+1$ negative integer increments from $r_q<0$ would go below $-K$. Thus some $i\in[q-1,j-1]$ has $\Delta^2r_i\ge1$. The claim at $s=q-1$ keeps the second differences at least one from $i$ through $c=j+K+4$. In particular $\Delta r_u\ge1$ for $j+1\le u\le c$ and $r_c\ge-K+(K+3)=3$. At rank $c$ we now have $r_c\ge3$, $\Delta r_c\ge1$ and $\Delta^2r_c\ge1$. These inequalities persist by induction, since the first gives $\Delta^3r_c\ge0$ and the same argument applies at the next rank.

In either case the increments are eventually nondecreasing. Since $r$ is unbounded above, they eventually reach at least one and stay there. Hence $r_s\to+\infty$.

### Reserving two addable points

Take a nonempty ideal $I$ at a rank past which $r_j\ge2$ holds, including its own rank. For each maximal point of $I$ lying below an addable point, select one such addable point. Adjoin all selected points to $I$, obtaining $J$. At most $|M(I)|$ points were selected, so by (1) at least two of the original addable points remain. Call two of them $e,f$. No maximal point of $J$ lies below either one. Each old maximal point that could do so has been covered by a selection, and distinct original addable points are incomparable.

At every subsequent step the current ideal has at least one maximal point, so (1) supplies at least three addable points. Adjoin any one other than $e,f$. These two remain addable, with no maximal predecessor. Each of their strict predecessors already belonged to $I$ and ceased to be maximal by stage $J$ at the latest. This gives an ideal $I_s$ with the two reserved points at each sufficiently large rank $s$.

On adjoining $e$ to $I_s$, the singleton case of (4) gives exactly $\Delta r_s+2$ newly addable points. Each has $e$ as a strict predecessor. The point $e$ is maximal in $I_s\cup\{e\}$. The point $f$ remains addable with no maximal point below it.

For $2\le m\le\Delta r_s+2$, evaluate (4) at $I_s\cup\{e\}$. If $m$ is odd, take $m$ newly addable points. Their common old maxima include $e$. If $m$ is even, take $m-1$ newly addable points and $f$. They have no common old maximum. Consequently

$$
\Delta^m r_{s+1}\ge
\begin{cases}
1 & m\text{ odd},\\
0 & m\text{ even}.
\end{cases} \tag{5}
$$

The odd bound also holds for $m=1$ at these large ranks. In particular $m=3$ is always available eventually. Thus $\Delta^3r_j\ge1$ for all $j\ge j_0$ for some $j_0$ with $\Delta^2r_{j_0}\ge0$ and $\Delta r_{j_0}\ge1$. Summing twice gives $\Delta r_{j_0+k}\ge1+\binom{k}{2}$ for $k\ge0$.

Suppose $s$ is sufficiently large, $\Delta r_s\ge n$ and $N=n-s-1\ge1$. Bound (5) applies through order $N+1$. Expanding the $N$th power of the shift operator $1+\Delta$ gives

$$
r_n=\sum_{m=0}^{N}\binom Nm\Delta^m r_{s+1}
\ \ge\sum_{\substack{1\le m\le N\\m\text{ odd}}}\binom Nm
=2^{N-1}.
$$

The term at $m=0$ is positive. Applying the same shift to the first difference gives

$$
\Delta r_n=\sum_{m=0}^{N}\binom Nm\Delta^{m+1}r_{s+1}
\ \ge\sum_{\substack{0\le m\le N\\m\text{ even}}}\binom Nm
=2^{N-1}.
$$

The two parity sums follow by adding or subtracting the binomial expansions at $1$ and $-1$. Thus whenever the stated conditions on $s,n$ hold,

$$
\min\{r_n,\Delta r_n\}\ge 2^{n-s-2}. \tag{6}
$$

For large $n$, the choice $s=j_0+\lceil2\sqrt n\rceil$ works by the quadratic bound above. This gives $2^{n-O(\sqrt n)}$ for both quantities. Taking $n$th roots proves the asserted lower exponential rate.

To sharpen (6), fix $\varepsilon>0$. Take $s=\lceil(1+\varepsilon)\log_2 n\rceil$. The bound for $\Delta r_s$ just proved gives $\log_2\Delta r_s\ge s-O(\sqrt s)\ge\log_2 n$ for all sufficiently large $n$. Since $2^s\le 2 n^{1+\varepsilon}$, (6) proves the stronger bound for $j=0$ with constant $1/8$.

Suppose the stronger bound holds at some fixed $j$, and abbreviate $D=D_{j,\varepsilon}$ and $c=1/(8\cdot16^j)$. Set

$$
x=\log_2 n,\qquad
s=\left\lceil x+\log_2 D(x)+\log_2(2/c)\right\rceil .
$$

For fixed $j,\varepsilon$, $\log_2 D(x)=O(\log x)$, so $s/x\to1$. Each $L_i(s)/L_i(x)$ tends to $1$ by induction, since taking logarithms changes a ratio tending to $1$ into a difference tending to $0$ while both logarithms diverge. Hence $D(s)\le 2D(x)$ eventually. The induction hypothesis gives

$$
\Delta r_s\ge c\,2^s/D(s)\ge 2nD(x)/D(s)\ge n.
$$

Also $s=o(n)$ and $2^s\le 4nD(x)/c$. Applying (6) yields

$$
\min\{r_n,\Delta r_n\}\ge
\frac{c\,2^n}{16nD(x)}
=\frac{c\,2^n}{16D_{j+1,\varepsilon}(n)}.
$$

This completes the induction and the proof of Theorem 1.

## 5. Proof of the ratio guarantees

For a nonempty ideal at stage $n$, set $T_j=\binom mj r_{n-j}$ for $0\le j\le m$. The difference in (2) is $T_0-T_1+T_2-T_3+\cdots+(-1)^m T_m$.

First suppose $r_k\ge k r_{k-1}$ throughout. Then

$$
\frac{T_{j+1}}{T_j}\le\frac{m-j}{(j+1)(n-j)}\le\frac1{j+1}\quad(0\le j<m).
$$

Pairing successive terms starting at $T_2$ leaves a nonnegative remainder, including a possible final positive term. The first pair gives at least $(n-m)r_{n-1}\ge n-m\ge t(I)$. Thus every insertion count is nonnegative.

Now fix $r_0=a$ and use $f_a$. For $n\le a$ the preceding proof applies. For $n>a$, an ideal with $m=n$ would consist entirely of minimal points, of which there are only $a$. Hence $m\le n-1$. The ratio estimate becomes

$$
\frac{T_{j+1}}{T_j}\le\frac{m-j}{(j+1)(n-j-1)}\le\frac1{j+1}\quad(0\le j<m).
$$

The denominator is positive since $j<m\le n-1$. Put $l=n-m\ge1$. The first pair contributes at least $(l-1)r_{n-1}$. For even $m$ this suffices because the correction $t(I)$ in (2) is added. For $m=1$, the additional $2$ in (2) gives at least $(l-1)+2\ge l$ before subtracting $t(I)$. For odd $m\ge3$, the next pair contributes

$$
T_2-T_3\ge \tfrac23\binom m2 r_{n-2}\ge 2.
$$

All later pairs are nonnegative. Again the total is at least $l\ge t(I)$ before subtraction. The construction in Section 2 proves both guarantees.

## 6. Sharpness at each step

Fix an index $n$ where the claimed factor is $F>1$, and replace it by a number $c<F$. At every other step prescribe any finite stronger lower ratio. Choose a real $\gamma$ with $\max(1,c)<\gamma<F$. We will keep $r_0,\ldots,r_{n-2}$ fixed and take $r_{n-1}=H$ as large as needed, with $r_n=\lfloor\gamma H\rfloor$. For all sufficiently large integers $H$, the requirements through step $n$ hold, including monotonicity. The tail can be chosen recursively by rounding up any required lower bound.

For the unrestricted guarantee choose $a\ge n$. For the fixed-start guarantee with $n\le a$, keep that $a$. In either case $F=n$ and any realization contains an ideal of $n$ minimal points. Here $m=n$ and $t=0$. Equation (2) would give

$$
b(I)=\lfloor\gamma H\rfloor-nH+
\sum_{j=2}^{n}(-1)^j\binom nj r_{n-j}<0
$$

for sufficiently large $H$, since the sum is independent of $H$. Choose any required earlier entries as positive integers meeting their bounds before taking $H$.

For the fixed-start guarantee with $n>a$ and $F=n-1>1$, we have $n\ge3$. At any minimal point $p$, formula (2) gives $b(\{p\})=r_1-a+2$. Choose $r_1$ large enough that this is at least $n-1$, and choose the rest of the prefix through $r_{n-2}$ to meet its bounds. This is possible even when $n=3$, since then the prefix ends at $r_1$. Any realization now has an ideal consisting of $p$ and $n-1$ points with strict predecessor set $\{p\}$. Here $m=n-1$ and $t=1$. Formula (2) gives

$$
b(I)=\lfloor\gamma H\rfloor-(n-1)H+
\sum_{j=2}^{n-1}(-1)^j\binom{n-1}j r_{n-j}+(-1)^{n-1}<0
$$

for sufficiently large $H$. Both contradictions concern a fixed finite rank. Increasing the tail cannot repair them. This proves Theorem 2.

## 7. What the rates leave undecided

Two nondecreasing positive sequences can have the same exponential rate and different existence answers. Take $r_0=2$ and $r_n=2^{n+1}$ for $n\ge1$ for a realization. To obtain an impossible sequence, keep $r_0=2$, set $r_1=4$ and $r_2=5$, and use $2^{n+1}$ again for $n\ge3$. At the ideal of two minimal points, (2) would give $5-2\cdot4+2=-1$. Both sequences have $n$th roots tending to $2$. The general test (2) depends on the available ideals. The growth estimates do not give a criterion using only a single limiting rate.

Dropping the lower bound on a signed sequence allows oscillation. Form an ordered sum of finite antichains of sizes $a_i=i+3$ for $i=0,1,\ldots$, putting every point of an earlier block below every point of each later block. At a boundary after block $i$ the next block is addable and the previous one maximal, giving $a_{i+1}-a_i$. After choosing $1\le t<a_i$ points of block $i$, the cover difference is $a_i-2t$. At the empty ideal it is $a_0$. These values depend only on rank, so the finite ideals give a realization. The differences are unbounded in both directions. Constant block size gives a bounded sequence, showing why unboundedness above is needed as well.

The argument addresses Problem 42. The arithmetic-progression classification posed separately in Problem 44 is outside its scope.
