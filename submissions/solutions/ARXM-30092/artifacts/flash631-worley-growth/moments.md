# An exact threshold for each new parameter

## Statement

Given the integers $r_0,\ldots,r_{n-1}$, one can decide whether they occur in a sequentially differential distributive lattice, compute the sizes and lower-degree distributions of ranks $0,\ldots,n$, and give the exact least possible $r_n$ if rank $n$ occurs. The computation takes polynomial time in the bit length of the explicit input. It uses integer tables with three indices and never lists the ideals or the points of the underlying order.

The test allows finite lattices. A second threshold answers the same question with unbounded rank required. Applying the test to successive prefixes also gives a necessary and sufficient condition on an infinite sequence. This last criterion has infinitely many tests.

For example, after $1,2,3,4$ the next parameter must be at least $6$. Every integer at least $6$ can be followed by a suitable infinite tail. After $1,-1$ the lattice has ended, and later parameters have no bearing on existence.

## Counts to retain

Use the finite-ideal representation and equations (1)–(4) of [the main argument](growth.md). At the start of stage $n$ the finite poset constructed so far contains every point with fewer than $n$ predecessors. It determines the ideals through rank $n$ and all addable sets at ranks strictly below $n$. The cover equation is already valid below $n$.

Let $p_s(h)$ count the size-$s$ ideals $I$ with $h$ maximal points. For $m\ge1$, let $G(s,m,k)$ count pairs $(I,U)$ with

- $I$ an ideal of size $s$,
- $U$ an $m$-element subset of the addable points $A(I)$,
- exactly $k$ points of $M(I)$ below **every** member of $U$.

Here $0\le k\le s$. A pair does not require every old maximal point to be covered. This freedom is what makes deletion and addition inverse operations in the marked counts below.

For any nonnegative histogram $z_0,\ldots,z_s$ its binomial moments are $w_t=\sum_k\binom kt z_k$. They determine the histogram. Starting at $t=s$ and working down, subtract the known terms $k>t$ and use $\binom tt=1$. We use $\binom xy=0$ for nonnegative $x<y$ and omit all summands of multiplicity zero before evaluating their binomial factors.

## Computing a diagonal

Start with $p_0(0)=1$. At stage $n>0$ compute all rows $G(s,m,\cdot)$ with $s+m=n$. The zeroth moment is
$$
\sum_k G(s,m,k)=\sum_h p_s(h)\binom{r_s+h}{m}. \tag{7}
$$
Indeed the upper degree of an ideal with $h$ maxima is $r_s+h$. For $1\le t\le s$ define
$$
V(j,t,b)=\Delta^t r_j+2\mathbf1_{\{t=1\}}+(-1)^t b.
$$
Then
$$
\sum_k\binom kt G(s,m,k)=
\sum_b G(s-t,t,b)\binom{V(s-t,t,b)}m. \tag{8}
$$

**Proof of (8).** The left side marks $t$ common maximal predecessors $T$ of $U$ in $I$. Delete them, obtaining the ideal $J=I\setminus T$. All of $T$ are addable to $J$. Conversely, from any pair $(J,T)$ counted by $G(s-t,t,b)$, add $T$ to $J$. They become maximal in $I=J\cup T$.

The choices for one member of $U$ are precisely the points $x$ addable to $I$ and above every member of $T$. Equivalently $D(x)\setminus J=T$. For the converse direction, this equality puts every predecessor in $I$ and forces $x$ outside $I$. Indeed $x\in J$ would contradict downward closure since $T$ is nonempty, and $x\in T$ would require $x<x$. Thus the pool has size $B_J(T)$ of equation (4), which is $V(s-t,t,b)$ since $b=C_J(T)$. Any $m$-subset works. Deletion and addition preserve $U$ and are inverse, giving (8).

Only ranks through $s<n$ enter this use of (4). In particular, every supported upper argument in (7) and (8) is a genuine nonnegative count. All rows on the right of (8) have total index $s$, strictly smaller than $n$. Thus (7) and (8) determine the current diagonal by binomial inversion.

To recover $p_n$ after the diagonal is known, mark $t$ arbitrary maxima of a size-$n$ ideal and delete them. The inverse adds $t$ freely addable points, giving
$$
w_t=\sum_h\binom ht p_n(h)=\sum_b G(n-t,t,b),\qquad 1\le t\le n.
$$
A nonempty finite ideal has at least one maximal point. Hence for $n>0$,
$$
w_0=\sum_{t=1}^n(-1)^{t+1}w_t
$$
by the alternating binomial sum for every $h>0$. Invert once more to obtain $p_n$. Both $G$ on the new diagonal and $p_n$ are now known before choosing $r_n$.

## Which next values work?

For $n=0$ the threshold is $0$. For $n>0$ take the maximum over all $s+m=n$, $m\ge1$ and $k$ with $G(s,m,k)>0$ of
$$
-\sum_{j=1}^m(-1)^j\binom mj r_{n-j}
-2\mathbf1_{\{m=1\}}-(-1)^m k. \tag{9}
$$
If there is no such triple, rank $n$ is absent and $r_n$ is unrestricted. Indeed any pair on the diagonal gives an ideal of size $n$ by adding $U$, and any size-$n$ ideal gives a pair by deleting its nonempty set of maxima.

**Necessity.** In any successful extension equation (4) holds through the new rank. Its rearrangement $B_I(U)=V(s,m,k)\ge0$ gives (9), since the coefficient of $r_n$ in this expression is one. The pairs counted below rank $n$ were fixed before this extension.

**Sufficiency.** For each size-$n$ ideal $H$, set $U=M(H)$ and $I=H\setminus U$. Here $C_I(U)$ is exactly $t(H)$ in equation (2). A point of $I$ below every member of $U$ has strict upper set $U$ in $H$ precisely when it is maximal in $I$. Thus (9) ensures that every insertion count in (2) is nonnegative. The construction proves the equation at rank $n$. Continue by choosing any integers meeting the subsequent thresholds. This also proves that the maximum in (9) equals the maximum degree deficit bound computed directly on individual ideals.

**Unbounded rank.** If rank $n$ occurs, replace its threshold by the larger of that value and
$$
1-\min\{h:p_n(h)>0\}. \tag{10}
$$
In an unbounded lattice every finite ideal has an upper cover. For example, take the union with a larger ideal and choose a minimal point of the difference. Formula (10) is exactly the extra condition that all degrees $r_n+h$ be positive. It ensures that the next rank occurs, and we can repeat with sufficiently large parameters forever. An absent rank rules out such a continuation. At rank zero this raises the threshold to one.

For a prescribed infinite sequence, if every stage passes, the compatible construction in Section 2 of [growth.md](growth.md) gives one lattice for the entire sequence. Conversely every realization passes all stages. The test decides a finite prefix and detects any failure at a finite stage. It does not provide a stopping rule for accepting arbitrary infinite inputs.

## Cost

Let $R=2+n+\max_{i<n}|r_i|$, with the empty maximum taken as zero. Stop upon a failed stage. Up to rank $n$ there are at most $R^j$ ideals of size $j$, by counting paths that add one point at a time. Every choice pool in (7) and (8) has size at most $R$. A row total is at most $R^{s+m}$ and each binomial moment at most $2^s R^{s+m}$. Inverting from the largest index down subtracts known nonnegative contributions. The differences used in (9) with trial $r_n=0$ have absolute value at most $2^n R$. These estimates bound the stored integers and the intermediate sums by $O((n+1)\log R)$ bits each.

There are $O((n+1)^3)$ stored entries and $O((n+1)^4)$ summands and triangular elimination steps. A binomial coefficient with lower argument at most $n$ can be evaluated by at most $n$ multiplicative steps with exact division, keeping the same order of bit length. This gives a polynomial bit bound even without reusing consecutive binomial coefficients. The parameter list must be supplied explicitly.

## Reproduction and evidence

[The implementation](counts.py) returns the rows, the two series of thresholds and the degree distributions. In the ordinary series a missing value means the parameter is unrestricted. In the unbounded series it means no infinite continuation exists. The [independent check](literal.py) instead inserts points using the deficits in upper degree, enumerates actual ideals and marks their common predecessors directly. The formulas above are not used to construct that comparison.
