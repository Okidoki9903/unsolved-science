# Width at growing levels of one cladogram

For the discrete critical beta-splitting tree on $n$ leaves, $W_n(h)$ is the number of vertical edges crossing $(h,h+1)$ in the drawing with all leaves at zero. Write $D_n$ for the tree height, $C_{\rm ht}$ for Ma's height constant, and $\alpha=1/\sqrt{C_{\rm ht}}$. Let $w_h$ denote the limiting width per leaf at integer level $h$. All logarithms are natural. [Aldous and Janson, Open Problem 15](https://arxiv.org/html/2303.02529v3#S6.SS1) · [Ma's height theorem](https://arxiv.org/abs/2609.14329)

**Relative width theorem.** For every $0<q<1$, the width of a single tree satisfies

$$
\max_{0\le h\le q^2 C_{\rm ht}\log^2 n}
\left|\frac{W_n(h)}{n w_h}-1\right|\longrightarrow0
$$

in mean square and, in the sampling-consistent growth coupling, almost surely. For each $\xi>0$ the expected **square of the maximum** is $O_{q,\xi}(n^{q-1+\xi})$. Thus the relative approximation holds simultaneously through every fixed fraction below the leading height. For example, at one quarter of the leading height, the width is $n^{1/2+o(1)}$ almost surely.

**Variance theorem.** The limiting variance per leaf at each fixed height, $\Sigma_{hh}=\lim_n\operatorname{Var}(W_n(h))/n$, satisfies

$$
\lim_{h\to\infty}\frac{-\log\Sigma_{hh}}{\sqrt h}=\alpha .
$$

The same exponent holds for $\operatorname{Var}(W_n(h))/n$ along any sequence $h\to\infty$ with $\limsup \alpha\sqrt h/\log n<1$. This makes the mean-square scale in the first theorem sharp in the exponent of $n$ at its uppermost observation level.

## 1. Upper variance bound

The earlier fixed-level work gives $w_h=\exp[-\alpha\sqrt h+o(\sqrt h)]$ and a bound on the chance that a tree of a specified smaller size reaches height $h$. Take $\theta=\theta_*>2$, the maximizer of the fragmentation speed. For any fixed $0<a<\alpha$, put $s=\sqrt h$ and $X=e^{as}$. Equation (1) of the width-tail proof implies, for all integers $j\le2X$,

$$
\mathbb P(D_j>h)\le C_a\min\{1,(j/X)^\theta\}. \tag{1}
$$

Use $\eta$ such that $a=\alpha\sqrt{1-2\eta}$, take $B>\alpha+1$ and $R>\theta\alpha$, and use the tail of $A_\theta$. Both additive errors are $O(X^{-\theta})$ and $j\ge1$. Enlarging the constant covers bounded $h$. The inequality $\theta>2$ follows from the exact rational bounds in the certificate. [High-level proof, §§1–3](./width-tail.md) · [Certificate](./tail-checks.json)

Let $Y^b_{n,h}$ count tall clades with size in $(b,2b]$, for dyadic $b\ge1$, and let $P=\max_{j\le2b}\mathbb P(D_j>h)$. The earlier size-band argument gives, with $L_j=1+\log(j+1)$,

$$
\frac{\sqrt{\operatorname{Var}Y^b_{n,h}}}{\sqrt n}
\le C L_{2b}^{2} b^{-1/2}P^{1/4}. \tag{2}
$$

For clarity, the proof of (2) permits this choice of $P$. After stopping each branch at size at most $2b$, the eligible clades in any one block are nested. Their count is at most $D_j\mathbf1_{\{D_j>h\}}$. Cauchy–Schwarz and $\mathbb E D_j^4=O(L_{2b}^8)$ bound the expected conditional variance across the independent blocks by $C n L_{2b}^4 P^{1/2}/b$. The conditional means are sums of deterministic boundary weights with single-clade tolls in $[0,P]$. The uniform mean estimate and dyadic visit estimate bound the variance of these conditional means by $C n L_{2b}^3 P^2/b$. Both bounds are uniform in $n$. [Full derivation, fluctuation proof §§1–2](./fluctuations.md)

For $b\le X$, (1) bounds $P$ by $C_a(b/X)^\theta$. For $b>X$ use $P\le1$. In the sum of (2) over $b\le X$, the positive exponent $\theta/4-1/2$ makes the dyadic sum at most $C_a L_{\lceil X\rceil}^2 X^{-1/2}$. For $b>X$ the decaying power $b^{-1/2}$ gives the same bound, including the logarithmic factors. The remaining root indicator has variance at most $C_a n/X$. This follows from (1) when $n\le X$ and from its deterministic bound by one for $n>X$. The edge-cut identity and the triangle inequality for standard deviation give, uniformly for all $n\ge2$ and $h\ge0$,

$$
\frac{\operatorname{Var}W_n(h)}{n}
\le C_a(1+\sqrt h)^4 e^{-a\sqrt h}. \tag{3}
$$

## 2. Lower variance from blocks near the median size

Put $p_j=\mathbb P(D_j>h)$ and $k=k_h=\min\{j:p_j\ge1/2\}$. The function $p_j$ is nondecreasing by leaf deletion. Applying Ma's theorem at sizes $\lfloor e^{(\alpha-\epsilon)\sqrt h}\rfloor$ and $\lceil e^{(\alpha+\epsilon)\sqrt h}\rceil$ for any $0<\epsilon<\alpha$ shows that $\log k_h/\sqrt h\to\alpha$. In particular $k_h\to\infty$.

Sampling consistency and the deletion estimate for the mean height $d_j$ imply
$0\le p_j-p_{j-1}\le d_j-d_{j-1}\le (1+c\log j)/j$ for $c=2/\log 2$. The middle inequality follows pointwise from the integer-valued height increase. Hence $p_k=1/2+O(\log k/k)$. Fix a sufficiently small absolute $u>0$. Summing the increment bound backwards gives $1/4\le p_j\le3/4$ throughout the integer interval $k-u k/(1+\log k)\le j\le k$, for all large $h$. Call this set of sizes $J$. [Deletion estimate, finite-size proof §2](./finite-means.md)

For $n\ge3k$, expose the splitting skeleton down to the first clade of size at most $k$ on each branch. Conditional on this skeleton and its boundary sizes, the boundary trees are independent. Let $I_B$ be the indicator that a particular boundary block $B$ of size $j\in J$ is tall. Compare an internal shape with $I_B=1$ to any one with $I_B=0$, leaving all other boundary shapes fixed. A short block contributes zero tall vertices, while a tall block contributes at least one. Every height in its ancestors can only increase in this comparison. The root indicator in the width identity is also nondecreasing. The difference in the two conditional means of $W_n(h)$ given $I_B=1$ and $I_B=0$ is therefore at least one.

Conditional on the skeleton, the centered indicators $I_B-p_j$ are pairwise orthogonal. Projecting $W_n(h)$ onto their span gives a lower bound on its variance by summing $\operatorname{Cov}(W_n(h),I_B)^2/[p_j(1-p_j)]$. Each term is at least $p_j(1-p_j)\ge3/16$. These projections account for the possible influence of a block on its ancestors.

It remains to count eligible boundary blocks. For each parent size $2k\le l\le3k$ and $j\in J$, a size-$j$ child is necessarily a boundary block. The expected number of size-$l$ parents divided by $n$ is at least the limiting fringe frequency $f_l=H_{l-1}/[\zeta(2)l(l-1)]$, by monotonicity of finite occupation. A parent has expected $2q(l,j)$ children of size $j$, with $q(l,j)=l/[2H_{l-1}j(l-j)]$. These counts include both children when they have equal size. Thus the expected number of such children per leaf is at least

$$
2f_l q(l,j)=\frac{1}{\zeta(2)(l-1)j(l-j)}\ge c_0 k^{-3}.
$$

There are at least $k$ parent sizes and at least $c_1 k/(1+\log k)$ child sizes. Each child has one parent. Taking expectations in the conditional variance bound gives

$$
\frac{\operatorname{Var}W_n(h)}{n}\ge
\frac{c_2}{k_h(1+\log k_h)}
\quad\text{for all large }h\text{ and every } n\ge 3k_h . \tag{4}
$$

The previously proved fixed-level covariance limit exists. Send $n\to\infty$ at fixed $h$ in (3) and (4), then use the asymptotic of $k_h$ and take $a\uparrow\alpha$. This proves the asserted rate for $\Sigma_{hh}$. A moving subcritical sequence eventually has $n\ge3k_h$, so the two inequalities prove the finite-tree statement as well. [Occupation monotonicity](https://arxiv.org/abs/2505.24821) · [Fixed-height covariance theorem, §3](./proof.md)

## 3. Uniform relative concentration and growth coupling

The finite mean law of a size-$n$ drawing uses the probability measure $\nu_n(j)=\mathbb E N_{n,j}/n+\mathbf1_{\{j=n\}}/n$ on internal clade sizes. It dominates $f_j$ at each $j\le n$. Its excess there equals the omitted tail $\sum_{j>n}f_j=O((1+\log n)/n)$. The two averages of the increasing function $p_j\in[0,1]$ therefore satisfy, uniformly over $h$,

$$
0\le n w_h-\mathbb E W_n(h)\le C(1+\log n).
$$

For any $\delta>0$ the width-tail theorem gives $w_h\ge c_\delta e^{-(\alpha+\delta)\sqrt h}$ for all $h$. Divide (3) by $n w_h^2$ and the squared mean error by $n^2 w_h^2$. At levels with $\sqrt h\le q\log n/\alpha$, the first result is bounded by a polylogarithmic factor times $n^{-1+q(2\alpha+2\delta-a)/\alpha}$, and the second by a polylogarithmic factor times $n^{-2+2q(1+\delta/\alpha)}$. Choose $a$ sufficiently close to $\alpha$ and $\delta$ sufficiently small. Summing over $O(1+\log^2 n)$ levels gives the claimed $O_{q,\xi}(n^{q-1+\xi})$ bound on the expected squared maximum. For $h=\lfloor q^2 C_{\rm ht}\log^2 n\rfloor$, (4) and the two limiting exponents give $\operatorname{Var}(W_n(h))/(n w_h)^2=n^{q-1+o(1)}$. This also bounds the expected squared maximum from below.

In the consistent sequence of trees, inserting a leaf subdivides an edge, with insertion above the root also allowed. All old internal vertices persist, their descendant heights can only increase, and the new internal vertex may also contribute. The cut identity gives $W_n(h)\le W_{n+1}(h)$ for every $h$ pathwise. This deterministic all-tree fact is formalized in Lean. [Consistency construction](https://arxiv.org/html/2303.02529v3#S5.SS1) · [Lean proof, theorem addLeaf_width](./Width.lean)

Fix $q<q'<1$. On $n_j=\lfloor j^m\rfloor$ choose $m$ sufficiently large and then $\xi>0$ sufficiently small that $\sum_j n_j^{q'-1+\xi}<\infty$. Markov's inequality and Borel–Cantelli give the uniform relative limit along this subsequence through the larger range indexed by $q'$. For $n_j\le n\le n_{j+1}$, the $q$-range at $n$ lies in both neighboring $q'$-ranges for all sufficiently large $j$. Sandwich the widths between the neighboring trees and use $n_{j+1}/n_j\to1$. A countable intersection over rational $q<1$ gives the simultaneous almost-sure conclusion for every fixed subcritical fraction.

## 4. Shape of the drawing on logarithmic axes

A consequence valid over the full range of heights is

$$
\sup_{x\ge0}\left|
\frac{\log(1+W_n(\lfloor x C_{\rm ht}\log^2 n\rfloor))}{\log n}
-(1-\sqrt x)_+\right|\longrightarrow0 \quad\text{almost surely}.
$$

For each fixed $0<x<1$ combine relative concentration with $\log w_h\sim-\alpha\sqrt h$. At $x=0$ the width is $n$ for $n\ge2$. The cut identity makes every width profile nonincreasing in $h$. Use a finite rational grid on $[0,1)$ and uniform continuity of the limiting curve to bound the gaps by monotonicity. The entire remaining half-line is bounded above by the last grid value, arbitrarily close to zero. For each fixed $x>1$, Ma's almost-sure height law further gives eventual width zero. At $x=1$ this argument gives the logarithmic order only.

## Exact checks and scope

The reproduction script computes the first two moments of each width from the split law. If $Y$ is the number of tall internal clades, $S$ is the sum of the two child counts and $I$ is the tall-root indicator, then $Y=S+I$ and $SI=S$. The child counts are independent conditional on their sizes. Consequently, with $p_n=\mathbb E I$,

$$
\mathbb E Y=\mathbb E S+p_n,\qquad
\mathbb E Y^2=\mathbb E S^2+2\mathbb E S+p_n,\qquad
\mathbb E W_n^2=\mathbb E Y^2+2\mathbb E Y+p_n .
$$

The last identity uses $YI=Y$. The test compares these moments to a separate enumeration that measures each drawn edge. It also checks the orthogonal-projection lower bound against the exact variance and counts the qualifying boundary children in two ways. See the saved output for the finite ranges. Run the following in this directory.

~~~sh
python check_moving_width.py | cmp - moving-width-checks.json
~~~

These recursions and the insertion lemma give reproducible checks for parts of the written proof. The variance rate gives the leading exponential order in $\sqrt h$. A subsequent central limit theorem identifies the fluctuations at a growing subcritical level. The distribution at the critical level remains open. [Moving-level normal law](./moving-clt.md)
