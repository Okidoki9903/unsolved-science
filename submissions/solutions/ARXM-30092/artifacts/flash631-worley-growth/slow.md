# A realizable sequence below every fixed iterated-log bound

For [Worley's Problem 42](https://arxiv.org/pdf/2509.25446#page=4), let
$L_0(x)=x$, $L_{i+1}(x)=\log_2 L_i(x)$ and
$P_j(x)=\prod_{i=0}^j L_i(x)$. We use these functions for sufficiently
large $x$, with $j$ fixed.

**Proposition.** There is a single strictly increasing sequence of positive
integers $r$ for which a distributive sequentially $r$-differential lattice
exists and, for every fixed $j\ge 0$,

$$
r_n=O_j\!\left(\frac{2^n}{P_j(n)}\right).
$$

In particular the same sequence satisfies $r_n=o(2^n/P_j(n))$ for
each fixed $j$, by using the estimate for $j+1$.

## 1. Constructing the differences

Start with $r_0=1$ and the row $c(0,0)=c(0,1)=1$. Row $s$ has columns
$0\le m\le B_s$, where $B_s=r_s+2s$. Given this row, set

$$
r_{s+1}=c(s,0)+c(s,1),\qquad B_{s+1}=r_{s+1}+2(s+1).
$$

Fill the next row by

$$
c(s+1,m)=
\begin{cases}
c(s,m)+c(s,m+1), & 0\le m<B_s,\\
1, & B_s\le m\le B_{s+1}.
\end{cases}
$$

The two entries needed for $r_{s+1}$ are already present. Inductively,
the entries are positive integers, $c(s,0)=r_s$, $r_{s+1}>r_s$ and
$B_{s+1}>B_s$. Each row is nonincreasing from left to right, since the
sums of adjacent entries of a nonincreasing row are nonincreasing and
each sum is at least two. In particular $r_s\le 2^s$. The first terms are
$1,2,3,5,9,17,32,59,107,193$.

Write $\Delta f_s=f_{s+1}-f_s$. Throughout the defined part of the array,
$c(s,m)=\Delta^m r_s$. Indeed, the assertion holds in column zero. For
$1\le m\le B_s$ the adjacent-sum rule at column $m-1$ gives

$$
c(s,m)=c(s+1,m-1)-c(s,m-1).
$$

This proves the assertion by induction on the column, including its
right endpoint in each row.

For a diagonal $n=s+m$, put $h_n=\min\{v\ge0:n\le r_v+3v\}$. This
definition describes the array after construction. The cell $(s,m)$
exists exactly when $s\ge h_n$, since $r_s+3s=s+B_s$ increases strictly.
The first cell on the diagonal is a one. If $s>h_n$, both parents
$(s-1,m)$ and $(s-1,m+1)$ exist, on diagonals $n-1$ and $n$. Since
$h_{n-1}\le h_n$, induction on the row gives

$$
c(s,m)\ge 2^{s-h_n}.\tag{1}
$$

## 2. Why the sequence is realizable

We construct a poset $Q$ by specifying the number $b(I)$ of points with
strict lower ideal exactly $I$, for each finite ideal $I$. Write $M(I)$
for its set of maximal elements and $A(I)$ for the minimal elements of
$Q\setminus I$, also called addable points. The desired identity is
$|A(I)|=r_{|I|}+|M(I)|$. Since $\sum_{J\subseteq I}b(J)=|I|+|A(I)|$,
where the sum runs over ideals, the required counts satisfy

$$
\sum_{J\subseteq I}b(J)=F(I),\qquad F(I)=r_{|I|}+|I|+|M(I)|.
$$

At stage $n$, all ideals of size $n$ are already determined by points
with fewer than $n$ strict predecessors. To each such ideal $I$ attach
$b(I)=F(I)-\sum_{J\subsetneq I} b(J)$ new, mutually incomparable points
with strict lower ideal $I$, provided these counts are nonnegative.
The empty ideal receives $b(\varnothing)=1$. Each stage is finite by
induction, and later stages leave all earlier identities unchanged.

Fix $n\ge1$ and assume the construction has succeeded below size $n$.
For $|I|=n$ write $M=M(I)$, $m=|M|$, $K=I\setminus M$ and $s=|K|$.
Let $T$ consist of the points of $K$ whose strict upper set in $I$
is exactly $M$, and put $t=|T|$. Then

$$
b(I)=\sum_{S\subseteq M}(-1)^{|S|}F(I\setminus S)
=\Delta^m r_s+2\mathbf1_{\{m=1\}}+(-1)^m t.\tag{2}
$$

For the first equality, each proper subideal misses a maximal element
of $I$, so its coefficient cancels. In the second equality the size term
and the surviving members of $M$ each contribute $\mathbf1_{\{m=1\}}$.
A point of $K$ can become maximal only when it was maximal in $K$ and
all members of $M$ above it have been removed. Its coefficient cancels
unless every member of $M$ lies above it, giving the last term.

All $m$ members of $M$ are addable to $K$, so
$m\le r_s+|M(K)|\le r_s+s\le B_s$. Thus the first term of (2) is a
defined entry of our array. If $t\le1$, its positivity suffices.

Suppose now that $t\ge2$. Put $U=K\setminus T$ and $u=|U|=s-t$.
Since $T\subseteq M(K)$, the points of $T$ are addable to $U$, whence
$t\le r_u+u\le B_u$. Consider the alternating sum

$$
D=\sum_{S\subseteq T}(-1)^{t-|S|}|A(U\cup S)|.
$$

Every ideal in this sum has size at most $s<n$, so its identity is
already valid. The sum counts exactly the points addable to $K$ whose
strict lower ideal contains all of $T$. Indeed, a point of $T$ contributes
the indicator of its absence from $S$, which cancels for $t\ge2$.
A point outside $K$ that is addable to $K$ contributes the indicator
that $S$ contains all its predecessors in $T$. This has alternating
sum one precisely when all of $T$ is required. Other points contribute
zero. Every member of $M$ is counted, so $m\le D$.

Substituting $|A|=r+|M(\cdot)|$ gives $D\le c(u,t)+u$.
In fact the new maximal points contribute $|S|$, which cancels, while
each old maximal point survives exactly when $S$ avoids its successors
in $T$. This indicator has alternating sum zero or $(-1)^t$, and
there are at most $u$ old maximal points. Consequently

$$
n=u+t+m\le u+(r_u+u)+(c(u,t)+u)
\le r_u+c(u,1)+3u=r_{u+1}+3u.
$$

It follows that $h_n\le u+1$. By (1),
$c(s,m)\ge 2^{s-u-1}=2^{t-1}\ge t$. This proves that (2) is nonnegative
and completes the induction.

The finite ideals of the resulting $Q$ form a distributive lattice
under intersection and union, ranked by size. Its upper and lower
degrees are $|A(I)|$ and $|M(I)|$. Two distinct finite ideals have a
common upper cover exactly when each differs from their intersection
by one point. The same condition gives a common lower cover. When
these covers exist they are the union and intersection, respectively.
This verifies the second differential-poset axiom. Each rank is finite,
and the positive upper degrees give ideals at every rank.

## 3. Bounding the growth

Normalize the array by $p(s,m)=2^{-s}c(s,m)$. At each cell obtained by
addition, $p$ is the average of the values at its two parents. At a
cell filled with a one, including row zero, $p=2^{-s}$. Start at
$(n,0)$ and move to either parent with equal probability, independently
at each step, until reaching a cell filled with a one. Write $(S,M_*)$
for the stopping cell. The walk takes at most $n$ steps. Expanding the
averages gives

$$
2^{-n}r_n=\mathbb E[2^{-S}].
$$

Preselect $n$ fair bits, with a one indicating a step that increments
the column. Let $X$ count ones in the first $\lfloor n/2\rfloor$ bits.
By applying Markov's inequality to $2^{-X}$,

$$
\Pr(X<n/8)\le 2^{n/8}(3/4)^{\lfloor n/2\rfloor}
=O(e^{-a n})
$$

for some $a>0$. On the complementary event, either the walk stops
within those steps, giving $S\ge n/2$, or $M_*\ge n/8$. In both cases
$r_S+2S=B_S\ge n/8$. Hence

$$
2^{-n}r_n\le O(e^{-a n})+
\max_{\substack{0\le s\le n\\r_s+2s\ge n/8}} 2^{-s}.\tag{3}
$$

For every index in this maximum,
$n/8\le 2^s+2s\le 3\cdot2^s$, so $s\ge\log_2 n-\log_2 24$.
This proves the bound for $j=0$.

Assume the bound for a fixed $j\ge0$. Since
$2s=O_j(2^s/P_j(s))$, all indices in (3) satisfy, for sufficiently
large $n$,

$$
n/8\le r_s+2s\le C_j\,2^s/P_j(s).
$$

By the lower bound on $s$ and eventual monotonicity,
$P_j(s)\ge P_j(\log_2 n-\log_2 24)\sim P_j(\log_2 n)=P_{j+1}(n)/n$.
Thus $2^{-s}=O_j(1/P_{j+1}(n))$ uniformly in (3). The exponentially
small error satisfies the same bound, proving the induction step.
