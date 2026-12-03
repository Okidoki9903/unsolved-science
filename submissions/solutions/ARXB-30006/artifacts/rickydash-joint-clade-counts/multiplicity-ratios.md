# How often does a represented clade size appear just once?

Draw one discrete critical beta-splitting tree with $n$ leaves. Among the distinct internal clade leaf counts represented in that tree, let $R_{n,r}$ be the fraction occurring exactly $r$ times. A clade size counts once in the denominator regardless of its number of occurrences. Internal clades include the root. Write $L=\log n$. As $n$ grows, for every fixed $1\le p<\infty$,
$$
 R_{n,1}=\frac12+\frac1{2L}
              +O_{L^p}\!\left(\frac{\log L}{L^2}\right),\qquad
 R_{n,2}=\frac18+\frac1{8L^2}
              +O_{L^p}\!\left(\frac{\log L}{L^3}\right).                 \tag{1}
$$
Here $O_{L^p}(u)$ means that the $L^p$ norm of the remainder is $O_p(u)$ with a constant depending on the fixed moment order. Consequently the two displayed corrections hold for the expectations under ordinary tree sampling as well. The positive second-order term for doubletons survives a cancellation of the entire first-order term. At 18 leaves the exact expected singleton fraction is 0.64338253 and the ratio of the expected counts is 0.65583922. Certified lower bounds for the ordinary singleton fraction in expectation exceed one half at 64, 128 and 256 leaves. These are model probabilities. [Aldous and Janson, Open Problem 9](https://arxiv.org/html/2303.02529v3#S4.SS8) · [Previous mean expansion and the open random-denominator question](./diversity-correction.md) · [Related independent-urn theory](https://doi.org/10.1214/07-PS092)

## The two sampling rules

Write $N_{n,j}$ for the number of clades of size $j$, $K_r=\sum_{j=2}^n1_{\{N_{n,j}=r\}}$ for $r\ge1$, $D=\sum_r K_r$ and $\mu=\mathbb ED$. Every $n\ge2$ has $D>0$. Drawing a tree normally and then selecting a represented size uniformly gives multiplicity law $P_r=\mathbb E(K_r/D)$. Drawing trees with probability tilted by $D/\mu$ and selecting a size in the same way gives law $Q_r=\mathbb E K_r/\mu$. The selection of a size is a probability kernel. Total variation contraction and Cauchy–Schwarz give
$$
 d_{\rm TV}(P,Q)\le\tfrac12\mathbb E|D/\mu-1|
              \le\frac{\sqrt{\operatorname{Var}D}}{2\mu}
              =O(n^{-1/4}L).                                               \tag{2}
$$
Equivalently, sum the absolute component differences and use $\sum_r K_r/D=1$ pointwise. By the size-spectrum theorem $\mu\asymp\sqrt{nL}$ and by the variance theorem $\|D-\mu\|_p\le C_p n^{1/4}L^{3/2}$. Equation (2) transfers the **whole expected probability vector** to every fixed logarithmic order in total variation. Its expansion is obtained by dividing the vector series (9) by scalar series (10) in the earlier mean proof. The leading scalar coefficient is positive. [Mean series](./diversity-correction.md) · [Variance and all fixed centered moments](./diversity-variance.md)

## Concentration for low multiplicities in an individual tree

For each fixed $B>0$ and $p\ge2$, uniformly in $1\le r\le B L$,
$$
 \|K_r-\mathbb E K_r\|_p\le C_{p,B} n^{1/4} L^{3/2}.                    \tag{3}
$$
We give the details because variance of the denominator alone transfers the average in (2) but does not control the random numerator in (1).

First fix $A>p$. With probability $1-O(n^{-A})$ every $2\le j<J=\lfloor b\sqrt n\rfloor$ occurs more than $BL$ times, for a sufficiently small fixed $b=b_{A,B}>0$. Stop at components of size at most $m=\lfloor n/(K L)\rfloor$. As in the small-size coverage argument, with probability $1-O(n^{-A-2})$ at least $n/2$ leaves are in stopped components of size $v\ge8J$. Indeed their complement has mass at most $8J$ times the number of stopped components, and the exponential block bound for that number applies for every fixed $K,b$. Conditional on this cut, the good components are independent. Each contains a $j$-clade with probability at least $c\min(1,v\phi_j)$, where $\phi_j=H_{j-1}/[\zeta(2)j(j-1)]$ and $H_i=\sum_{k=1}^i1/k$. The sum of these Bernoulli success probabilities is at least $(c/2)n\min(1/m,\phi_J)$. Since $n\phi_J\sim L/[2\zeta(2)b^2]$, choose $K$ large and $b$ small enough that this conditional mean is at least $\max(2B,8(A+3))L$. The elementary Chernoff lower-tail bound gives probability at most $n^{-A-3}$ of at most $BL$ successes. Every success supplies an occurrence. A union bound over $j<J$ proves the assertion. Small sizes thus contribute at most $J$ to $K_r$, and contribute zero on the good event. Their centered $L^p$ norm is $O(Jn^{-A/p})$. [Stopping line and presence probability](./diversity-variance.md)

For $j\ge J$ let $\nu_{u,j}$ be the full count distribution in a component with $u$ leaves, including zero. For $v\ge J$, $u\le v\le n$, put
$$
 S(u)=\sum_{j=J}^{n}d_{\rm TV}(\nu_{u,j},{\rm Pois}(u\phi_j))
 \le C\{L(1+\log(v/J))+vL^4/J^2\}.                                      \tag{4}
$$
For $J\le j\le u/8$ the full marginal bound (4) and the signed mean estimate (3) of the earlier paper give $C(uH_j^4/j^3+H_j/j)$ per term. Two Poisson laws have TV distance at most the absolute difference of their means by independent Poisson addition. For $j>u/8$ compare both laws to the unit mass at zero. The first tail sum is at most the expected number of vertices larger than $\lfloor u/8\rfloor$, bounded by $O(L)$ for $u\ge16$ and by a constant below that. The Poisson tail sum is at most $u\sum_{j\ge\max(J,\lfloor u/8\rfloor+1)}\phi_j=O(L)$. Summing establishes (4) for full laws. [Marginal TV and signed mean](./diversity-correction.md)

Reveal one split at a time, using any deterministic traversal determined by the exposed tree. Before revealing a split of size $v=i+k$, the $j$-count is a sum over the unresolved components plus a known offset. For $j\ne v$ the old component law $\nu_{v,j}$ is replaced by $\nu_{i,j}*\nu_{k,j}$. The other independent summands and the offset contract total variation. The proxies with means $i\phi_j$ and $k\phi_j$ convolve to the proxy with mean $v\phi_j$. For $j=v$ the current component always contributes exactly one, and its strict descendants contribute zero. Therefore the conditional-mean increment for the number of sizes $j\ge J$ occurring exactly $r$ times has absolute value at most $S(v)+S(i)+S(k)$, uniformly in $r$. It vanishes when $v<J$.

For dyadic $q=2^aJ$ the number of revealed sizes in $[q,2q)$ is bounded by the number of vertices of size at least $q$, whose $L^{p/2}$ norm is $O_p(nL/q)$ by the same stopping-line estimate. The martingale square-function bound now gives an upper bound for the **square** of the centered $L^p$ norm,
$$
 C_p\sum_{q\le n}\frac{nL}{q}
       \left[L^2(1+a)^2+q^2L^8/J^4\right]
 \le C_p\left[nL^3/J+n^2L^9/J^4\right]
 =O_{p,B}(\sqrt n L^3).
$$
Together with the small sizes this proves (3). The bounds for $p<2$ follow by monotonicity of the norms. [Dyadic martingale bound and cited discrete square-function inequality](./diversity-variance.md)

Pointwise $K_r\le D$, so
$$
 \left|\frac{K_r}{D}-\frac{\mathbb E K_r}{\mu}\right|
 \le\frac{|D-\mu|+|K_r-\mathbb E K_r|}{\mu}.
$$
The left side has $L^p$ norm $O_{p,B}(n^{-1/4}L)$ uniformly over $1\le r\le BL$. For the **expectation of each such fraction**, a further cancellation gives $P_r-Q_r=-\operatorname{Cov}(K_r/D,D)/\mu$. Equation (3) and Cauchy–Schwarz bound this bias by $O_B(n^{-1/2}L^2)$. These polynomial rates are smaller than every fixed inverse power of $L$. This proves that the normalized deterministic expansions transfer in $L^p$ for each fixed multiplicity. The all-coordinate statement (2) concerns expected laws. A subsequent proof controls the full realized law and gives the leading total-variation distance to its limit. [Full realized spectrum](./realized-profile.md) [Finite weighted identity](./MultiplicityFractions.lean)

## Why the doubleton correction is positive

Use the large solution $h=\log b+\gamma$, $b^2=nh/\zeta(2)$, and $t=1/h$ from the mean expansion. The relative first coefficients for diversity and doubletons agree. For the latter this follows from $A_1(\ell)=1/2-\ell/4$ and $\psi(3/2)=2-\gamma-2\log2$. The relative second coefficient for diversity is $-\Gamma''(3/2)/(16\sqrt\pi)$. For doubletons the mean formula integrates $A_2(\ell)=1/4-\ell^2/32$ against a Gamma$(3/2,1)$ density, giving $1/4-\Gamma''(3/2)/(32\Gamma(3/2))$. Since $\Gamma(3/2)=\sqrt\pi/2$, the second coefficients differ by exactly $1/4$. Dividing the series gives
$$
 Q_2=\tfrac18(1+t^2/4+O(t^3)).
$$
Now $2h=L+O(\log L)$, giving the doubleton formula in (1). The singleton ratio of means already has the first expansion in (1), and (3) transfers it. In particular $L(R_{n,1}-1/2)\to1/2$ and $L^2(R_{n,2}-1/8)\to1/8$ in every fixed $L^p$. This gives the eventual sign in probability. Neither the exact variance order of $K_r$ nor a centered limit law follows. [Source coefficients (8)–(10)](./diversity-correction.md)

## Finite checks

| Leaves | Mean singleton fraction | Singleton ratio of means | Mean doubleton fraction | Doubleton ratio of means |
|---:|---:|---:|---:|---:|
| 8 | 0.697858 | 0.721080 | 0.196549 | 0.184770 |
| 12 | 0.669371 | 0.685463 | 0.155849 | 0.148625 |
| 16 | 0.650164 | 0.663612 | 0.153383 | 0.148130 |
| 18 | 0.643383 | 0.655839 | 0.151315 | 0.146885 |

The primary computation sums exact rational joint count profiles. The independent calculation constructs every unordered topology exactly once and accounts for the two possible orders of unequal child trees. It checks all 27 multiplicity cells over 67,390 topologies at the four reported hosts, including the ratio variance and the signed covariance identity. The inputs and outputs are model quantities. [Exact results](./results/multiplicity-ratios.json) · [Independent receipt](./results/multiplicity-ratios-verification.json)

Applying (2) to the earlier certified expectations and variances gives the following outward bounds for the ordinary expected singleton fraction. At 64 leaves it lies in $[0.549276045,0.654391918]$, at 128 in $[0.539330229,0.630943770]$, and at 256 in $[0.533191402,0.612923535]$. The code independently checks these endpoints by squaring rational bounds against the certified variance. The upper and lower endpoints need not be sharp. The asymptotic martingale proof and coefficient expansion are written arguments for mathematical review. Lean checks two finite algebra identities. [Previous variance intervals](./results/diversity-variance.json) · [Previous mean intervals](./results/diversity-correction.json)

~~~sh
python multiplicity_ratios.py > ratios.json
python verify_multiplicity_ratios.py ratios.json > ratios-verification.json
cmp ratios.json results/multiplicity-ratios.json
cmp ratios-verification.json results/multiplicity-ratios-verification.json
lean MultiplicityFractions.lean
~~~
