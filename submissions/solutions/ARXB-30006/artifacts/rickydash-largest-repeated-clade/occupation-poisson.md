# Large-tree quantiles from limiting clade occupations

In a critical beta-splitting tree with $10^{30}$ leaves, the largest repeated fringe shape has median **100** with ordered children and **152** with unordered children. At $10^{12}$ leaves the corresponding medians are **37** and **56**. Every entry labeled certified below is a quantile of the true finite model. The calculation uses a uniform finite bound on clade-count moments and shape calculations through small child sizes. Its largest evaluated threshold was 174. [All probability intervals](./occupation-poisson.json) · [Independent verification](./occupation-poisson-verification.json)

| Leaves | Child order | Median | 90th | 95th | 99th | 99.9th | Status |
|---:|---|---:|---:|---:|---:|---:|---|
| $10^6$ | Ordered | 17 | 19 | 19 | 20 | 22 | Approximation |
| $10^6$ | Unordered | 25 | 27 | 28 | 30 | 33 | Approximation |
| $10^{12}$ | Ordered | 37 | 39 | 39 | 41 | 42 | Certified |
| $10^{12}$ | Unordered | 56 | 58 | 59 | 61 | 64 | Certified |
| $10^{30}$ | Ordered | 100 | 101 | 102 | 103 | 105 | Certified |
| $10^{30}$ | Unordered | 152 | 154 | 155 | 157 | 160 | Certified |

The million-leaf rows record the original approximation forecasts. Size-dependent occupation moments now certify all ten of those values. [Million-leaf proof and intervals](./occupation-moments.md)

The underlying question asks how large a shape can occur twice in a single model tree. Our previous approximation uses the expected number of pairs of size-$j$ clades in an $n$-leaf host. The construction below removes the recursion over host sizes. Its analytic error is $O(n^{-7/10})$ in total variation. The table uses separate finite inequalities to certify the stated quantiles. [Aldous and Janson, Open Problem 7(ii)](https://arxiv.org/html/2303.02529v3#S4.SS6) · [Earlier threshold-minimal law](./terminal-poisson.md) · [Clade-count estimates](https://arxiv.org/html/2505.24821v3#S4)

## A distribution that uses no host-size count recursions

Write $N_{n,j}$ for the number of size-$j$ clades, $b_{n,j}=\mathbb E\binom{N_{n,j}}2$, $S_j$ for the independent shape collision probability, and $p_j(t)$ for an individual shape probability. For fixed $m\ge2$, write $a_{jr}$ for the sum of $p_j(t)^r$ over shapes $t$ of size $j$ whose children both have fewer than $m$ leaves. They can occur only for $m\le j\le2m-2$. Under either convention define
$$
 \phi_j=\frac{H_{j-1}}{\zeta(2)\,j(j-1)},\qquad
 A_m=\frac12\sum_{j=m}^{2m-2}\phi_j^2 a_{j2}.
 \tag{1}
$$
Here $\phi_j$ is the known limiting expected count per host leaf. A uniform leaf is in a size-$j$ clade with probability $j\mathbb E N_{n,j}/n$. Dividing the limiting occupation probability of the harmonic descent chain by $j$ fixes the normalization. [Aldous, Janson and Li, harmonic descent occupation probabilities](https://doi.org/10.1214/24-ECP645) · [Brandenberger, Chin and Mossel, Theorem 1.1](https://arxiv.org/html/2505.24821v3#S1)

Set $h=\max(1,\lfloor n/2\rfloor)$ for $n\ge2$. The strict CDF is zero at $m\le1$, equals $\exp(-n^2 A_m)$ at $2\le m\le h$, and equals one at $m>h$. At $n=1$ use the point mass at zero. Before clamping to $h$, this is the maximum of independent Poisson marks of means $n^2(A_j-A_{j+1})$, with default one. In fact $\mu_{n,m}=\sum b_{n,j}a_{j2}$, the finite mean count of threshold-minimal equal pairs, is nonincreasing in $m$ for every host. For fixed $j$ we have $b_{n,j}/n^2\to\phi_j^2/2$. Therefore $A_m=\lim_n\mu_{n,m}/n^2$ is nonincreasing. Also $A_m\to0$ from the exponential collision rate. These facts give nonnegative summable Poisson intensities. [Finite monotonicity proof](./terminal-poisson.md)

One can evaluate (1) using only child-shape powers of sizes **below the requested threshold**. In each root split $j=i+k$ let the ordered root split probability be $q_j(i)=j/(2H_{j-1}ik)$. Then $\phi_j q_j(i)=1/[2\zeta(2)ik(i+k-1)]$. Sum over $1\le i\le k<m$ with $i+k\ge m$ to obtain
$$
 A_m=\frac{1}{8\zeta(2)^2}
 \sum_{i,k}\frac{G(i,k)}{i^2 k^2(i+k-1)^2}. \tag{2}
$$
For $i<k$, use $G=2S_iS_k$ ordered and $G=4S_iS_k$ unordered. On the diagonal $i=k$, use $G=S_i^2$ ordered or $G=2S_i^2-S_{i,4}$ unordered, where $S_{i,4}=\sum_t p_i(t)^4$. A fixed root split contributes for $k<m\le i+k$. Thus all thresholds through $M$ can be accumulated in $O(M^2)$ split contributions once the required shape powers are available. The exact size of the host enters only in the final scalar exponential and support clamp. [Constructor](./occupation_poisson.py) · [Independent calculation with the cancelled denominators](./verify_occupation_poisson.py)

## Quantitative error of the limiting occupation law

The tagged-leaf result gives a uniform residual $|\mathbb E N_{n,j}-n\phi_j|\le6$ for $j\ge2$. For $n\ge2j$ the primary monotonicity and finite occupation bound give a nonnegative residual at most $2n/[(n-j)\log 2]<6$. For $n<2j$ there is at most one size-$j$ clade and $n\phi_j<2$. When $j>n$ the same estimate applies with zero count. [Primary occupation bound](https://arxiv.org/html/2505.24821v3#S1) · [Uniform residual and split martingale](https://github.com/RickyDash/unsolved-science/blob/5e4ea1e948f40a33fae21c3319dea843aa5ee13b/submissions/solutions/ARXB-30006/artifacts/rickydash-first-missing/moment-correction.md)

Reveal the $n-1$ splits in a deterministic exploration order. For an unexposed size $s>j$ split into $i,s-i$, the increment of the conditional expected final count is $e_i+e_{s-i}-e_s$, where $e_t=\mathbb E N_{t,j}$. Its magnitude is at most 18 by canceling the three linear approximations. A split at $s\le j$ changes no conditional expectation. Martingale orthogonality gives $\operatorname{Var}N_{n,j}\le V=324(n-1)$. The two-sided Azuma inequality and integration give $\mathbb E(N_{n,j}-e_n)^4\le16V^2$. In particular,
$$
 \left|b_{n,j}-\frac{n^2\phi_j^2}{2}\right|\le169n\qquad (j\ge2).
 \tag{3}
$$
Indeed $2b_{n,j}=e_n^2-e_n+\operatorname{Var}N_{n,j}$, and $e_n,n\phi_j\le n$.

Compare the Poisson maxima using finite and limiting occupations. Their retained rate at size $j$ is the unrestricted size-$j$ pair rate minus the expected rate of matching parents with largest child $j$. Any parent shape contributes to exactly one largest-child size. If $C_{j,i}$ denotes the collision power of parents with child sizes $j\ge i$, then for every $a\ge2$ the sum of absolute differences of rates above or at $a$ is at most
$$
 169n\left(\sum_{j\ge a} S_j+\sum_{j\ge a}\sum_{i=1}^j C_{j,i}\right)
 \le338n\sum_{j\ge a}S_j .
$$
This applies also beyond finite host feasibility by using $b_{n,j}=0$ there. [Exact subtraction of matching parents](./nested-pairs.md)

Let $L=\log(1/\rho)$ with $S_j=\exp(-Lj+o(j))$, and take $a=\lfloor(1-s)2\log n/L\rfloor$ with small fixed $s>0$. Couple the two processes at sizes $j\ge a$ by their common rates. The chance of a mark in the differing part is at most $n^{-1+2s+o(1)}$. The probability that the finite terminal maximum lies below $a$ is exponentially small in $n^{2s+o(1)}$ since $\mu_{n,a}\ge b_{n,a}S_a=n^{2s+o(1)}$. Thus for every $0<\beta<1$ the two Poisson maxima are $O(n^{-\beta})$ apart in total variation. Applying the same support clamp to both is a deterministic map and preserves this bound. The finite terminal approximation is already within $O(n^{-7/10})$ of the true maximum. Taking $\beta>7/10$ proves the advertised rate. [Finite terminal approximation and collision inputs](./terminal-poisson.md)

## How the true quantiles are certified

For a threshold $m$, write $a=a_{j1}$, $b_2=b_{n,j}$, $b_3=\mathbb E\binom{N_{n,j}}3$, and let $K_j$ count the minimal clades of size $j$. With $C=\lfloor n/j\rfloor$, enclose the mean $M=\mathbb E N_{n,j}$ in $[e,E]=[\,\max(0,n\phi_j-6),\min(C,n\phi_j+6)\,]$. Rounding of $\phi_j$ is outward. We use
$$
 \frac{\max(0,e^2-E)}{2}\le b_2\le B_2=\min\left(\binom C2,\frac{E^2+V-e}{2}\right),\qquad
 6b_3\le T=\min\left(6\binom C3,E^3+(3E+C)V\right).
$$
For the last estimate expand the third raw moment about $M$ and use $|N_{n,j}-M|\le C$. Also
$$
 \operatorname{Var}\binom{N_{n,j}}2 \le D^2,\qquad
 D=\min\{C\sqrt V,\ (E+1/2)\sqrt V+2V\}.
$$
The first estimate follows by Lipschitz continuity on the finite support. For the second write $Z=N_{n,j}-M$ and expand the binomial polynomial about $M$. The two terms are $(M-1/2)Z$ and $Z^2/2$, whose $L^2$ norms are bounded by the variance and fourth-moment estimates above.

Conditional on the number and locations of the unrestricted clades at a fixed size, $K_j$ is binomial with success probability $a$. Counting pairs and overlapping pairs of Bernoulli draws gives
$$
 \frac{\operatorname{Var}\binom{K_j}{2}}{a^4}
 =\operatorname{Var}\binom{N_{n,j}}2
  +b_2(a^{-2}-1)+6b_3(a^{-1}-1).
$$
These identities allow the finite conditional Poisson theorem to be used at huge host sizes. Sum over $m\le j\le\min(2m-2,\lfloor n/2\rfloor)$ and put
$$
 \Delta=\sum_j[(B_2/a^2+T/a)a_{j2}^2+T a_{j3}],\qquad
 U=\left(\sum_j a_{j2}\sqrt{D^2+B_2(a^{-2}-1)+T(a^{-1}-1)}\right)^2 .
$$
Enclose the actual finite $\mu=\sum_j b_2a_{j2}$ in $[\ell,u]$. A rigorous interval for $\Pr(R_n<m)$ is
$$
 [\,e^{-u}-\Delta,\ e^{-\ell}+\Delta+\min(1/2,\ell^{-2})U\,]\ \cap\ [0,1]
$$
with the coefficient $1/2$ if $\ell=0$. The bound uses the zero-event inequality, Jensen's inequality and the quadratic remainder for the random intensity. No independence between different size counts is assumed. [Derivation of the finite conditional inequality](./finite-mixture.md) · [Arratia, Goldstein and Gordon](https://doi.org/10.1214/aop/1176991491)

The $p$-quantile is $k$ whenever $\Pr(R_n<k)<p\le\Pr(R_n<k+1)$. For example, at $10^{12}$ unordered leaves the two intervals for $k=56$ are $[0.27385557,0.27548898]$ and $[0.58478253,0.58519225]$. At $10^{30}$ unordered leaves those for $k=152$ are $[0.32241635,0.32241636]$ and $[0.61822648,0.61822649]$. All four displayed intervals round outward. At $10^6$ these first, uniform bounds alone leave the ten selected true quantiles unresolved. [All 30 approximation quantiles and 20 finite certifications](./occupation-poisson.json)

## Reproduction and scope

The calculation uses positive split recursions, the equal-child correction for unordered trees, and a 131-decimal shape grid for the listed hosts. The second implementation sums oriented split numerators over a common denominator, uses (2) for the proxy, bounds $\zeta(2)$ with a different arctangent identity, and re-evaluates each finite inequality on a finer grid. It checked all 120 reported adjacent CDF intervals. Exact enumeration of 2,904 small trees tested 224 restricted shape powers, and 36 small count distributions supplied independent variance and fourth-moment controls. Both implementations use the standard library. [Primary program](./occupation_poisson.py) · [Independent program](./verify_occupation_poisson.py) · [Counts](./occupation-poisson-verification.json)

~~~sh
python occupation_poisson.py > replay-occupation.json
cmp replay-occupation.json occupation-poisson.json
python verify_occupation_poisson.py replay-occupation.json > replay-occupation-check.json
cmp replay-occupation-check.json occupation-poisson-verification.json
~~~

The two large-host rows for each convention are deterministic model results. They do not describe observed biological trees or give an explicit error constant for the asymptotic whole-law theorem. The selected percentiles were fixed for comparison with the earlier 1,000- and 10,000-leaf calculations. [Earlier finite certificates](./finite-mixture.md)
