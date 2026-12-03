# Gaussian fluctuations of the entire drawn cladogram

For the discrete critical beta-splitting tree with $n$ leaves, let $W_n(h)$ count drawn edges crossing $(h,h+1)$, let $w_h$ be its limiting width per leaf, and let $\ell_n=\sum_h W_n(h)$. Heights are measured upwards from the leaves. Shmalo proved the limit $\lambda=\lim_n\mathbb E\ell_n/n$ and explicitly asked about the fluctuations. The [finite-height proof](./proof.md) gives concentration, the profile $w$, and a joint Gaussian law for every fixed set of coordinates. The issue for summing all coordinates is the variance carried by clades whose sizes increase with $n$. [Survey, Open Problems 14–15](https://arxiv.org/html/2303.02529v3#S6.SS1) · [Shmalo, introduction and Theorem 1.1](https://zenodo.org/records/23329419)

**Theorem.** In the space $\ell^1(\mathbb N_0)$ of absolutely summable sequences,
$$
 Z_n=\big((W_n(h)-n w_h)/\sqrt n\big)_{h\ge0}\ \Longrightarrow\ G .
$$
Here $G$ is a centered Gaussian random element with the finite-dimensional covariances $\Sigma_{hs}$ given in §3 of the [finite-height proof](./proof.md), and $G_0=0$. The random total length satisfies
$$
 \frac{\ell_n-n\lambda}{\sqrt n}\ \Longrightarrow\ N(0,\sigma^2),
 \qquad \frac{\operatorname{Var}\ell_n}{n}\ \longrightarrow\
 \sigma^2=\sum_{h,s\ge0}\Sigma_{hs}\ \ge\frac{3}{710\zeta(2)}>0 .
$$
The covariance series converges absolutely. The bound below gives $\mathbb E\ell_n=n\lambda+O(\log^3(n+2))$. The subsequent finite-size proof improves this error to $O(\log^2(n+2))$ and shows its sign and optimal uniform order. The Gaussian theorem also covers every fixed bounded linear combination of the levels, including infinitely many nonzero weights. An exact numerical value for $\sigma^2$ and a rate of Gaussian approximation are outside this theorem. [Finite-size bias](./finite-means.md)

## 1. A uniform bound for the mean of a bounded toll

Put $L_j=1+\log(j+1)$, let $N_{j,k}$ count size-$k$ clades in $T_j$, and write $p_{j,k}=\mathbb E N_{j,k}/j=a(j,k)/k$. Use $f_k=H_{k-1}/[\zeta(2) k(k-1)]$ for $k\ge2$. The monotonicity theorem for the harmonic descent chain implies $p_{j,k}\ge f_k$ for $2\le k\le j$. There are exactly $j-1$ internal vertices, and $\sum_{k\ge2}f_k=1$. Consequently the entire excess on the finite support is known:
$$
 \sum_{k=2}^j (p_{j,k}-f_k)=\sum_{k>j} f_k-1/j,\qquad
 \sum_{k>j} f_k=O(L_j/j).
$$
The last estimate follows from $f_k=O(L_k/k^2)$. For $j=1$ the empty sum gives the same identity. [Brandenberger, Chin and Mossel, Theorem 1.1(i)](https://arxiv.org/abs/2505.24821) · [Aldous and Janson, Theorem 18](https://arxiv.org/abs/2303.02529)

For any deterministic means $|b_k|\le p$, define $m_j=\sum_{k=2}^j\mathbb E N_{j,k}\,b_k$ and $\mu=\sum_{k\ge2} f_k b_k$. Subtract the two sums on their common support and bound the omitted tail separately. This gives
$$
                    |m_j-j\mu|\le C p L_j.                 \tag{1}
$$
The constant is uniform in the choice of the means and their support. This use of positivity avoids multiplying a separate fixed-$k$ estimate by the number of possible clade sizes.

For the vector mean of the widths, the all-tree identity in §1 of the finite-height proof gives a root indicator and one indicator $1_{\{D(T_v)>h\}}$ at each internal vertex $v$. A present clade, conditional on its leaf count $k$ and the splits above it, has law $T_k$. Thus
$$
 \sum_{h\ge0}|\mathbb EW_n(h)-nw_h|
 \le \mathbb E D_n
 +n\sum_{k=2}^n(p_{n,k}-f_k)\mathbb E D_k
 +n\sum_{k>n} f_k\mathbb E D_k
 =O(L_n^3).                                                   \tag{2}
$$
Here $D_k$ is the height of $T_k$, $\mathbb ED_k=O(L_k^2)$, and $\sum_{k>n}L_k^3/k^2=O(L_n^3/n)$ by integral comparison. [Shmalo, Lemma 3.1](https://zenodo.org/records/23329419)

## 2. The variance contributed by one range of clade sizes

For an integer $b\ge1$, let $Y_{n,h}^{b}$ count internal clades whose size is in $(b,2b]$ and whose height exceeds $h$. Define
$$
 P_h(b)=\min\{1,(2b)^2\exp(-h/H_{2b})\}.
$$
The tagged-leaf bound of §2 of the finite-height proof gives $\mathbb P(D_j>h)\le P_h(b)$ for all $1\le j\le2b$. Splitting the sum at $2H_{2b}\log(2b)$ and summing the remaining geometric tail gives
$$
 \sum_{h\ge0}P_h(b)^\alpha=O_\alpha(L_{2b}^2)\quad(\alpha>0).
$$
The same bound on tail probabilities gives $\sup_{j\le2b}\mathbb E D_j^4=O(L_{2b}^8)$: split the fourth-moment tail integral at the same height and integrate $4x^3$ against the exponential above it, allowing one unit for integer rounding.

Stop every branch at the first subtree of size at most $2b$. These boundary blocks partition the leaves. Within a boundary block of size $j$, any two clades with more than $b$ leaves must be nested, since two disjoint ones would require more than $2b$ leaves. Hence at most $D_j$ internal clades can contribute. A contribution at level $h$ requires $D_j>h$. Cauchy–Schwarz gives
$$
 \operatorname{Var} Y_{j,h}^{b}
 \le \mathbb E[D_j^2\,1_{\{D_j>h\}}]\le C L_{2b}^4 P_h(b)^{1/2}.
$$
Only blocks with $j>b$ can contribute. There are at most $n/b$ of them, and their shapes are independent conditional on the upper skeleton. The expected conditional variance is therefore at most $Cn L_{2b}^4 P_h(b)^{1/2}/b$. This includes $n\le2b$, where the whole tree is a single boundary block.

It remains to control variation of the conditional mean over skeletons. Write $m_j=\mathbb E Y_{j,h}^{b}$. Its toll means are $b_k=1_{\{b<k\le2b\}}\mathbb P(D_k>h)$, hence $|b_k|\le P_h(b)$. Above the boundary the statistic is a sum over independent children, with zero toll. Replace every boundary block by its deterministic mean. Conditional variance at the first split and iteration show that the resulting variance equals the expected sum, over clades of sizes $k>2b$, of
$$
 c_k=\operatorname{Var}_{I\sim q(k,\cdot)}(m_I+m_{k-I})
     \le C P_h(b)^2 L_k^2.                                  \tag{3}
$$
Indeed, by (1) the expression under the variance differs from $k\mu$ by at most $C P_h(b)L_k$, uniformly in the split. The recursion has variance zero on single boundary blocks, which proves the claimed toll expansion by induction.

The expected sum of $L_k^2$ over all clades of sizes $k>2b$, divided by $n$, is bounded uniformly in $n$:
$$
 \sum_{k>2b}\frac{a(n,k)}{k}L_k^2
 \le \sum_{r\ge1} \frac{L_{2^{r+1}b}^2}{2^r b}
             \sum_{2^rb<k\le 2^{r+1}b} a(n,k)
 \le \frac{C L_{2b}^3}{b}.
$$
The inner sum is at most $2H_{2^{r+1}b-1}$ by the uniform dyadic visit bound. Combining this estimate with (3) and the conditional mark variance proves
$$
 \frac{\sqrt{\operatorname{Var}Y_{n,h}^{b}}}{\sqrt n}
 \le \frac{C L_{2b}^{2}}{\sqrt b}P_h(b)^{1/4},
 \qquad
 \sum_{h\ge0}\frac{\sqrt{\operatorname{Var}Y_{n,h}^{b}}}{\sqrt n}
 \le \frac{C L_{2b}^{4}}{\sqrt b}.                          \tag{4}
$$
Both inequalities hold for every $n$. The variance calculation conditions above all the marked clades, so it accommodates dependence between a clade's height and the shapes below it. [Shmalo, Lemma 3.2](https://zenodo.org/records/23329419)

## 3. Passing from fixed heights to the whole profile

Decompose $W_n(h)$ into the root indicator and $Y_{n,h}^{b}$ for $b=1,2,4,\ldots$. The sum of the standard deviations of the root indicators over $h$ is $O(L_n^2)$, by the height tail with exponent $1/2$. For a dyadic integer $M$, clades with at most $M$ leaves have height at most $M-1$. For $h\ge M$ only size ranges with $b\ge M$ can therefore contribute. By the triangle inequality for standard deviation and (4),
$$
 \limsup_{n\to\infty}\ \sum_{h\ge M}
        \frac{\sqrt{\operatorname{Var}W_n(h)}}{\sqrt n}
 \le C\sum_{r\ge0}\frac{L_{2^{r+1}M}^{4}}{\sqrt{2^r M}}
 = O(L_M^4/\sqrt M).                                         \tag{5}
$$
The right side tends to zero. Using $M=1$ and including level zero gives a uniform bound on the full sum. Minkowski's inequality bounds the $L^2$ norm of the centered random $\ell^1$ tail by the sum in (5). The deterministic difference between centering at $\mathbb EW_n$ and at $nw$ tends to zero in normalized $\ell^1$ norm by (2).

The finite-height covariance matrices are consistent and positive semidefinite, so they define a countable centered Gaussian sequence $G$. Fixed-coordinate variance convergence and Fatou's lemma in (5) give $\sum_h\sqrt{\Sigma_{hh}}<\infty$ and vanishing tails of this sum. Thus $G$ has finite expected $\ell^1$ norm, and its finite projections converge to $G$ in $L^2(\ell^1)$. Apply the fixed-height Gaussian convergence to a bounded Lipschitz function of a finite projection. Removing the projection changes its expectation by at most its Lipschitz constant times the expected tail norm, which vanishes by (5) for the trees and by the Gaussian bound for $G$. This proves convergence in distribution in $\ell^1$. Every bounded linear functional of $G$ is Gaussian by the same finite-projection approximation.

Summation of the levels is a continuous linear functional. By $|\Sigma_{hs}|\le\sqrt{\Sigma_{hh}\Sigma_{ss}}$, its limiting variance is the absolutely convergent double sum in the theorem. Variances of the tree totals converge to that same sum: the centered tail has uniformly vanishing $L^2$ norm after division by $\sqrt n$, while second moments converge on each finite projection. The six-leaf conditional variance calculation in §4 of the finite-height proof supplies the positive lower bound.

## Reproduction and verification scope

The written argument uses the primary results cited above and the finite-dimensional Gaussian theorem in the accompanying manuscript. The attached Lean file checks the deterministic bound on the count of marked clades inside each block for all binary trees. The Python checks compare the conditional variance decomposition with a direct enumeration of the original split law in 56 combinations of size band, height and sample size. An independent recursion for the joint height and first two length moments agrees with enumeration through ten leaves. Its exact variance values through sixteen leaves describe finite trees. The asymptotic tail bounds and the Gaussian limits have written proofs. [Runnable checks](./check_fluctuations.py) · [Exact output](./fluctuation-checks.json)

~~~sh
python check_fluctuations.py | cmp - fluctuation-checks.json
~~~
