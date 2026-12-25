# The unordered median at 10,000 leaves is 16

For a 10,000-leaf critical beta-splitting tree, let $R$ be the largest number of leaves in a fringe shape occurring at least twice. When child order is forgotten,
\[
 0.507438319585753\le\Pr(R\ge16)\le0.609302073322465,\qquad
 0.262103886438909\le\Pr(R\ge17)\le0.277414492979753 .
\]
It follows that the median is **16**. This resolves the interval 15–16 left by the previous four-moment bounds. All five reported quantiles at each of the 1,000- and 10,000-leaf hosts are now determined for both ordering conventions. [Earlier tail bounds](./finite-tail.md) · [All 73 updated probability intervals](./finite-mixture.json)

| Leaves | Child order | Median | 90th percentile | 95th | 99th | 99.9th |
|---:|---|---:|---:|---:|---:|---:|
| 1,000 | Ordered | 8 | 9 | 10 | 11 | 12 |
| 1,000 | Unordered | 11 | 13 | 14 | 15 | 18 |
| 10,000 | Ordered | 11 | 12 | 13 | 14 | 16 |
| 10,000 | Unordered | 16 | 18 | 18 | 20 | 23 |

The same threshold intervals give bounds on total variation for the two independent Poisson maxima at these hosts. [Full-law certificate](./finite-tv.md)

## A finite conditional Poisson inequality

Fix a threshold $m\ge2$. The root split rule, definition of child order and threshold stopping argument are the same as in the exact finite law. Matching shapes somewhere at or above $m$ are equivalent to a match among the disjoint clades minimal at $m$. At size $j$, write $a_j$ for the chance that the $j$-leaf root has both children smaller than $m$. Write $a_{jr}$ for the sum of the $r$th powers of the unconditional probabilities over such shapes, so $a_j=a_{j1}$. Set $s_{jr}=a_{jr}/a_j^r$, the collision power sum under the law conditional on being minimal. All sums below use $m\le j\le\min(2m-2,\lfloor n/2\rfloor)$. Put $b_{jr}=\mathbb E\binom{N_{n,j}}r$ for the unrestricted size count. [Model and source question](https://arxiv.org/html/2303.02529v3#S4.SS6) · [Exact threshold reduction](./finite-maximum.md) · [Extremal clades in this model](https://arxiv.org/abs/2609.24973)

Let $K_j$ count the minimal $j$-clades. Conditional on the stopped skeleton their shapes are independent, with identical distributions within each size. If $W$ counts matching pairs, its conditional mean and its unconditional mean satisfy
\[
 \Lambda=\sum_j\binom{K_j}{2}s_{j2},\qquad
 \mu=\mathbb E\Lambda=\sum_j b_{j2}a_{j2}.
\]
The joint calculation does not require the $K_j$ to be independent. For each fixed size $j$, conditional on the locations of all its $N_{n,j}$ clades, their shapes are independent unconstrained $j$-leaf trees. Thus $\mathbb E\binom{K_j}r=b_{jr}a_j^r$.

Apply the zero-event bound of Arratia, Goldstein and Gordon conditionally to the pair indicators. Connect two indicators when their index pairs share a clade, and include each indicator in its own neighborhood. A pair indicator is independent of all indicators outside its neighborhood. With $k$ clades of a given size there are $\binom{k}{2}$ indicators, each having $2k-3$ neighbors including itself. Overlaps with distinct neighbors require three equal shapes. Terms for $k<2$ vanish. Bounding the Stein factor by one and averaging yields
\[
 \left|\Pr(W=0)-\mathbb E e^{-\Lambda}\right|\le\Delta,\quad
 \Delta=\sum_j\left[
 (b_{j2}a_j^2+6b_{j3}a_j^3)s_{j2}^2+6b_{j3}a_{j3}
 \right].
\]
This is a direct finite use of the dependency-neighborhood theorem. [Arratia, Goldstein and Gordon, Theorem 1](https://doi.org/10.1214/aop/1176991491)

For each $j$ define
\[
 V_j=b_{j2}a_j^2+6b_{j3}a_j^3+6b_{j4}a_j^4-(b_{j2}a_j^2)^2,\qquad
 V=\left(\sum_j s_{j2}\sqrt{V_j}\right)^2 .
\]
The identity for the square of $\binom{K_j}{2}$ gives $V_j=\operatorname{Var}(\binom{K_j}{2})$. The triangle inequality for centered random variables in $L^2$ gives $\operatorname{Var}\Lambda\le V$.

For $\mu>0$, put $c(\mu)=[1-(1+\mu)e^{-\mu}]/\mu^2$, with $c(0)=1/2$. The integral remainder in Taylor's formula for $e^{-x}$ about $\mu$ is
\[
 (x-\mu)^2\int_0^1(1-t)e^{-(1-t)\mu-tx}\,dt
 \ \le\ (x-\mu)^2\int_0^1 u e^{-u\mu}\,du=c(\mu)(x-\mu)^2
 \qquad(x\ge0).
\]
Averaging removes the linear term. Convexity gives the opposite inequality, so $0\le\mathbb E e^{-\Lambda}-e^{-\mu}\le c(\mu)V$. Consequently
\[
 \boxed{1-e^{-\mu}-\Delta-c(\mu)V\ \le\
         \Pr(R_n\ge m)\ \le\ 1-e^{-\mu}+\Delta.}
\]
Intersect with $[0,1]$ and the previous two-moment interval. The integral also shows that $c$ is decreasing and $c\le1/2$.

## A short check of the median

At $n=10{,}000$, $m=16$, and unordered children, the certified inputs give $\mu>0.82863$, $\Delta<0.04595$, and $V<0.03397$. Even the coarser $c\le1/2$ suffices. Take $x=82863/100000$. The eighth-degree alternating upper sum $\sum_{i=0}^8(-x)^i/i!$ is less than $0.43665$. Therefore
\[
 \Pr(R\ge16)>1-0.43665-0.04595-0.03397/2
 =100083/200000>1/2 .
\]
At $m=17$ the first-moment bound alone gives $\Pr(R\ge17)<0.31468<1/2$. These inequalities prove the median independently of the last decimal places in the displayed enclosures. [Rational checks and exact small cases](./finite-mixture-verification.json)

## Verification and reproduction

The 112 sets of factorial-moment endpoints come from the previously checked split recurrence. To reconstruct them, the residual checker verifies all 3,597,228 endpoint inequalities and then writes the selected host rows. The compact endpoint table has SHA-256 `eea27e34c5f9c4f36fa1103b89a117e5cf8f06e318cc459687a9ff16e1a253d9`. [Verified host moments](./finite-moment-endpoints.json) · [Full recurrence checker](./verify_finite_tail.py)

Two implementations evaluate the finite inequality. One uses restricted split sums and an outward decimal exponential. The other subtracts forbidden root splits from full shape moments, factors the variance expression differently, and encloses the exponential with rational alternating sums and repeated squaring. The independent program checked all 73 brackets, 30 quantile intervals, and 24 comparisons with the exact 100-leaf distribution. Direct enumeration of 2,904 small trees checked the mixing mean, variance bound, neighborhood counts, actual event probability and 147 factorial thinning identities. The conditional bound strictly tightens 29 of the 73 earlier brackets. [Independent program](./verify_finite_mixture.py) · [Verification counts](./finite-mixture-verification.json)

From the artifact directory, run standard-library Python.

~~~sh
python verify_finite_tail.py finite-tail.json --write-endpoints replay-endpoints.json > replay-moments-check.json
cmp replay-endpoints.json finite-moment-endpoints.json
cmp replay-moments-check.json finite-tail-verification.json
python finite_mixture.py > replay-mixture.json
cmp replay-mixture.json finite-mixture.json
python verify_finite_mixture.py --certificate replay-mixture.json > replay-mixture-check.json
cmp replay-mixture-check.json finite-mixture-verification.json
~~~

The conditional theorem bounds probabilities at individual thresholds. At some smaller hosts the dependence error is too wide to improve the earlier bound. The full finite law already determines the two 100-leaf quantiles left unresolved by the two inexpensive bounds. The model idealizes tree shape and the proof gives no assertion about particular biological cohorts. The expected minimal-pair count now gives a full-law approximation with a polynomial total variation rate. The closed second-order centering remains open. [Quantitative theorem](./terminal-poisson.md)
