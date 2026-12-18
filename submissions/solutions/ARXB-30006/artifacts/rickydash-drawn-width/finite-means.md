# Finite-size bias of the drawn width and length

For a discrete critical beta-splitting tree with $n$ leaves, write $D_n$ for the maximum graph distance from the root to a leaf, $d_n=\mathbb E D_n$, and $L_n$ for expected total drawn length. A vertex is drawn at the height of its descendant subtree. Write $W_n(h)$ for the number of edges crossing from height at most $h$ to height greater than $h$. Shmalo proved $L_n/n\to\lambda$, reported $4.800<\lambda<5.372$, and observed increasing values at five sample sizes. The following gives a finite-size theorem for Open Problems 14–15 of the source survey. [Survey](https://arxiv.org/html/2303.02529v3#S6.SS1) · [Shmalo, Theorem 1.1, Remark 4.1 and Table 2](https://zenodo.org/records/23329419)

For each integer $h\ge0$, $\mathbb E W_n(h)/n$ increases weakly to $w_h$. For $h\ge1$, its step from $n$ to $n+1$ is strictly positive exactly when $n\ge h+1$. The normalized mean length $L_n/n$ increases strictly to $\lambda$. With $C_{\rm ht}$ the limiting height constant of Ma and natural logarithms throughout,

$$
 \frac{2C_{\rm ht}}{e\,\zeta(2)}
 \ \le\ \limsup_{n\to\infty}\frac{n\lambda-L_n}{(\log n)^2}
 \ <\ \infty .
$$

Thus a squared logarithm is the optimal *uniform order* of the unnormalized mean error. The lower bound is along a sequence of sizes. Whether the ratio has a limit is open here. The previous full-profile proof gave an upper bound of order $(\log n)^3$. [Previous estimate, Eq. 2](./fluctuations.md) · [Ma's height theorem](https://arxiv.org/abs/2609.14329)

The height-increment estimate also gives the certified interval **$4.863157\le\lambda\le4.890051$**. It uses the exact split law through 8,192 leaves, integer interval arithmetic and an analytic bound for every larger size. It contains Shmalo's empirical estimate near 4.877. [Certificate](./finite-mean-checks.json)

## 1. Expected widths increase at every level

Write $H_m=\sum_{i=1}^m1/i$. Let $a(n,k)$ be the probability that the ancestral clade sizes of a uniform leaf visit $k$, including the starting size. The expected number of size-$k$ clades divided by $n$ is $p_{n,k}=a(n,k)/k$. Counting internal vertices and giving the root one extra count defines a probability law

$$
 \nu_n(k)=p_{n,k}+{\bf1}_{k=n}/n,\qquad 2\le k\le n .
$$

There are $n-1$ internal vertices. At $n=1$ use $\nu_1=\delta_1$ and $D_1=0$. The cut identity and the conditional shape law of a clade give

$$
 \mathbb E W_n(h)/n=\sum_k\nu_n(k)\mathbb P(D_k>h),\qquad
 L_n/n=\sum_k\nu_n(k)d_k .
$$

Deleting a uniform leaf and suppressing its parent sends $T_{k+1}$ to a tree with law $T_k$. Heights can only decrease under deletion, so $\mathbb P(D_k>h)$ is nondecreasing in $k$. For $n\ge2$, Brandenberger, Chin and Mossel give $a(n+1,k)<a(n,k)$ for every $2\le k\le n$. Passing from $\nu_n$ to $\nu_{n+1}$ therefore moves positive mass from every old size to the single new size $n+1$. The two displayed means increase. For $h\ge1$, size two has height one, and the size-$(n+1)$ comb has positive probability and height $n$. This proves the strictness criterion. At height zero the normalized width is one for all $n\ge2$ and zero at one leaf. The step in total length is strict for every $n$, by height zero for $n=1$ and height one thereafter. The previously identified limits are $w_h$ and $\lambda$. [Cut identity and limits](./proof.md) · [Survey, consistency Theorem 21](https://arxiv.org/html/2303.02529v3#S5.SS1) · [Brandenberger, Chin and Mossel, Theorem 1.1(i)](https://arxiv.org/abs/2505.24821)

## 2. A bound on the height gained by one extra leaf

On a root-to-leaf path count the steps at which the sibling of the chosen child is a single leaf. Write $M$ for this count on a uniform leaf's path, and $M_{\max}$ for the largest count over all leaves of the tree. For a tagged leaf, the next clade size from $j$ is $u<j$ with probability $1/[(j-u)H_{j-1}]$. A marked step has $u=j-1$. Directly,

$$
 \mathbb E[u\mid j]=j-\frac{j-1}{H_{j-1}},\qquad
 \mathbb E[2^{{\bf1}_{u=j-1}}u\mid j]=j .
$$

The chain reaches one in at most $n-1$ steps. Iteration, or induction on its starting size, gives $\mathbb E 2^M=n$. Summing over all leaves gives $\mathbb E\,2^{M_{\max}}\le n^2$ and Jensen gives $\mathbb E M_{\max}\le 2\log n/\log 2$.

In a fixed tree select one deepest path of height $D$. Uniform deletion can reduce the height by at most one. If the deleted leaf is outside the path and its parent is outside the path, the selected path survives intact. Apart from the deepest leaf itself, the only candidates that shorten it are singleton siblings on that path. At most $1+M_{\max}$ deletions can lower the height. This argument also applies when deleting a child of the root. Sampling consistency and the preceding estimate give, with $c=2/\log 2$,

$$
 0\le d_j-d_{j-1}\le\frac{1+c\log j}{j},\qquad
 0\le d_m-d_k\le (1+c\log m)\log(m/k),\quad m\ge k\ge1 .       \tag{1}
$$

## 3. The size of the length bias

Let $f_k=H_{k-1}/[\zeta(2)k(k-1)]$ for $k\ge2$. These limiting clade frequencies sum to one and $\lambda=\sum f_kd_k$. The excess $\nu_n(k)-f_k$ on the support $k\le n$ is nonnegative and sums to the missing mass beyond $n$. Subtracting the same constant $d_n$ from both averages gives the positive identity

$$
 \lambda-L_n/n
 =\sum_{k=2}^{n-1}(p_{n,k}-f_k)(d_n-d_k)
  +\sum_{k>n}f_k(d_k-d_n).                                    \tag{2}
$$

In particular the $\ell^1$ distance of the two **mean** width profiles is exactly $\lambda-L_n/n$ by coordinatewise monotonicity and summation.

For $2\le k<n$, the previously proved finite occupation estimate gives

$$
 0<p_{n,k}-f_k\le
 \frac{H_{k-1}}{8k(n-k)}(k/n)^r ,
$$

where $-r\in(-1,0)$ is the first negative root of $\psi(z)=\psi(1)$. Substituting (1) in the first term of (2) and multiplying by $n$ bounds it by a constant times $(1+\log n)^2$ times the uniformly bounded sum below.

$$
 \frac{1}{n}\sum_{k=1}^{n-1}
 \frac{(k/n)^{r-1}\log(n/k)}{1-k/n}.
$$

For $k/n\ge1/2$ the summands before division by $n$ are bounded. On $2^{-j-1}<k/n\le2^{-j}$, $j\ge1$, the contribution to the normalized sum is $O((j+1)2^{-jr})$. For the second term of (2), use $f_k=O((1+\log k)/k^2)$ and (1). The range $2^j n<k\le2^{j+1}n$ contributes to the unnormalized bias at most a constant times $(j+1)(1+\log n+j)^2 2^{-j}$. Summing proves the squared-logarithmic upper bound. [Explicit finite occupation bound and residue proof, PR #3952](https://github.com/RickyDash/unsolved-science/blob/be3e550231dd11ebc9f5be669be02800e30e3e20/submissions/solutions/ARXB-30006/artifacts/rickydash-uniform-occupation/proof.md) · [Aldous and Janson, occupation formula](https://arxiv.org/html/2412.12319)

For the lower bound take $n_j=\lfloor e^j\rfloor$. Ma proved $D_n/\log^2 n\to C_{\rm ht}>0$ in probability. The tagged-leaf height bound gives $\mathbb E D_n^2=O((1+\log n)^4)$ by summing its exponential tail, so the convergence also holds in mean. It follows that
$\limsup_j(d_{n_{j+1}}-d_{n_j})/j\ge2C_{\rm ht}$, since a smaller eventual upper bound would telescope to $\limsup_j d_{n_j}/j^2<C_{\rm ht}$. The explicit frequencies give $\sum_{k\ge m} f_k\sim\log m/[\zeta(2)m]$. In the second term of (2), keep only $k\ge n_{j+1}$ and use $d_k-d_{n_j}\ge d_{n_{j+1}}-d_{n_j}$. Multiplication by $n_j/(\log n_j)^2$ proves the stated limsup bound. [Ma](https://arxiv.org/abs/2609.14329) · [Tagged-leaf height bound](./proof.md)

## 4. A computable enclosure for the limiting mean

Define
$$
 B_N=\sum_{k=2}^N f_kd_k+d_N\sum_{k>N}f_k .
$$
Replacing all sizes above $N$ by $N$ gives $L_N/N\le B_N\le\lambda$ by (2). The quantities $B_N$ increase to $\lambda$. For $a=\log N$ and $c=2/\log 2$,
$$
 0\le\lambda-B_N\le
 \frac{(1+c/N)(a+3)+c(a+2)^2}{\zeta(2)N}.                   \tag{3}
$$

Indeed $\lambda-B_N=\sum_{j>N}(d_j-d_{j-1})\sum_{k\ge j} f_k$. Summation by parts gives the exact tail
$$
 \sum_{k\ge j} f_k=\zeta(2)^{-1}
 \left(\frac{H_{j-1}}{j-1}+\sum_{m=j}^\infty m^{-2}\right)
 \le \frac{2+\log(j-1)}{\zeta(2)(j-1)} .
$$
In (1) times this last bound, replace $1/[j(j-1)]$ by $\int_{j-1}^j x^{-2}\,dx$. On the interval, $\log j\le \log x+1/N$ and $\log(j-1)\le\log x$. Integrating $(1+c/N+c\log x)(2+\log x)x^{-2}$ from $N$ to infinity gives (3).

The accompanying integer calculation encloses every required $d_k$. For $F_k(h)=\mathbb P(D_k\le h)$, conditioning on the two subtrees and using symmetry gives
$$
 F_k(h)=\frac1{H_{k-1}}\sum_{i=1}^{k-1} F_i(h-1)F_{k-i}(h-1)/i .
$$
The code rounds down every nonnegative factor in a lower numerator and up in its denominator, and reverses these directions for upper bounds. At scale $S=2^{48}$ it packs polynomial coefficients into integer digits of base greater than $(N+1)S^2$, so multiplication computes every convolution coefficient exactly without carries. It sums the resulting survival bounds through the height cutoff. The maximum possible height $k-1$ bounds the rest by the number of remaining levels times the last upper survival bound. Integral-test tails enclose $\zeta(2)$ and the positive series $2\operatorname{atanh}(1/3)$ encloses $\log 2$. All printed endpoints are rounded outwards.

At $N=8192$ and height cutoff 224, $65.686487\le d_N\le65.686488$, $4.863157\le B_N\le4.863199$, and (3) contributes at most $0.026853$. Adding the unrounded rational bounds before displaying the endpoints gives the interval above. At 4,000 leaves the independent enclosure $[55.814746,55.814747]$ reproduces the published mean height 55.8147 to its four decimal places. [Shmalo, Table 2](https://zenodo.org/records/23329419)

Run the following in this directory. The script also compares the height intervals with an independent exact split recursion through eighteen leaves. Direct enumeration of every nontrivial ordered shape through ten leaves checks the pruning bound, the tagged-path exponential moment, and the strictness pattern of the normalized means. The bounds for all sizes have the written proofs above. [Runnable calculation](./check_finite_means.py) · [Reproducible enclosure](./finite-mean-checks.json)

~~~sh
python3 check_finite_means.py | diff - finite-mean-checks.json
~~~
