# Conditional variance amplification by a convex partition

Conjecture 26 of [Vempala, Recent Progress and Open Problems in Algorithmic Convex Geometry (2010), §3.4, p. 54](https://doi.org/10.4230/LIPIcs.FSTTCS.2010.42) proposes a dimension-independent bound on the mean largest directional conditional variance across any convex partition of a log-concave law. It fails for finite polyhedral partitions of product exponential laws, and also for uniform laws on compact simplices.

## Product exponential counterexample

Write the coordinates of $\mathbb R^{2n}$ as $(X_1,Y_1,\ldots,X_n,Y_n)$. Give them independent rate-one exponential laws. The resulting density is log-concave with convex support, and its covariance is the identity. Translating by the mean makes it isotropic and translates each cell below.

Put $T_i=X_i+Y_i$. For $i=1,\ldots,n$ define
$$
P_i=\{T_i>T_j\text{ for }j<i,\quad T_i\ge T_j\text{ for }j>i\}.
$$
These are convex Borel subsets of the whole ambient space. At every point the cell is indexed by the first maximizer, so the cells partition the space. Under the law every cell has probability $1/n$ by permutation symmetry and absence of ties. Each $P_i$ is invariant under swapping $X_i$ and $Y_i$, so the conditional mean of the projection $V_i=(X_i-Y_i)/\sqrt{2}$ is zero.

At fixed $T_i=t>0$, the joint density of the split $X_i=u$, $Y_i=t-u$ is constant in $u$ over $[0,t]$. This remains true when the other pair sums are specified. The conditional second moment of $V_i$ is consequently
$$
\frac1{2t}\int_0^t(2u-t)^2\,du=\frac{t^2}{6}.
$$
Since the restriction to $P_i$ only depends on the pair sums, the largest directional conditional variance on $P_i$ is at least $\mathbb E[T_i^2\mid P_i]/6$. Therefore
$$
\sum_i\mathbb P(P_i)\sigma(P_i)^2\ ≥\ \frac{\mathbb E[\max_i T_i^2]}{6}
\ ≥\ \frac{\mathbb E[\max_j Z_j]^2}{6}
\ =\ \frac{H_{2n}^2}{6},
$$
where the $Z_j$ list all $2n$ individual exponential coordinates, $H_m=\sum_{j=1}^m1/j$, and the middle bound is Jensen's inequality. The elementary identity for the expectation of the largest of $m$ independent exponentials follows by integrating its tail,
$$
\int_0^\infty \left(1-(1-e^{-t})^m\right)\,dt
=\int_0^1\frac{1-(1-y)^m}{y}\,dy
=\sum_{k=0}^{m-1}\int_0^1(1-y)^k\,dy=H_m .
$$
The unconditional largest directional variance is $1$. Since $H_{2n}$ diverges, no universal constant works. For a direct bound avoiding the mean identity, $\Pr(\max_i X_i\ge\log n)=1-(1-1/n)^n\ge 1/2$ for $n\ge2$, giving a ratio at least $(\log n)^2/12$.

The exact replay computes the stronger second moment
$$
\mathbb E[(\max_i T_i)^2]
=2\sum_{k=1}^n(-1)^{k+1}\binom nk
  \sum_{j=0}^k\binom kj\frac{(j+1)!}{k^{j+2}}.
$$
Each pair sum has survival function $(1+t)e^{-t}$ for $t\ge0$. Expand the survival function of the maximum by inclusion-exclusion, then integrate $2t$ times each term. The script checks this moment against an independent integration over the simplex: for $k$ specified pairs above $t$, translate their pair sums by $t$ and expand the resulting product of pair-sum factors in the remaining simplex. Its integrals are elementary beta integrals.

## Compact uniform counterexample

For $m=2n$ let $Z_0,Z_1,\ldots,Z_m$ be independent rate-one exponentials and put $S=\sum_{j=0}^m Z_j$, $U_j=Z_j/S$ for $j=1,\ldots,m$. The coordinates $U_j$ form the uniform law on the standard full-dimensional simplex
$$
K_m=\{u\in\mathbb R^m:u_j\ge0, \sum_j u_j\le1\}.
$$
Indeed, the change of variables $Z_j=SU_j$ and $Z_0=S(1-\sum_jU_j)$ has Jacobian $S^m$, so the joint density separates into $S^m e^{-S}$ in $S$ and a constant in $U$ on $K_m$. In particular $S$ and $U$ are independent. The product moments give $\mathbb E[S]=m+1$ and $\mathbb E[S^2]=(m+1)(m+2)$. Dividing the corresponding first and second moments of the $Z_j$ gives
$$
\operatorname{Cov}(U)=\frac{1}{(m+1)(m+2)}
 \left(I-\frac{1}{m+1}{\bf 1}{\bf 1}^{\mathsf T}\right).
$$
For $m\ge2$ the largest directional variance is exactly $1/[(m+1)(m+2)]$: the matrix in parentheses has maximum eigenvalue $1$, attained on vectors orthogonal to the all-ones vector.

The partition $P_i$ and the swap symmetry are unchanged by the positive normalization by $S$. On each cell $P_i$, independence of $S$ and $U$ divides the unnormalized projected second moment by $\mathbb E[S^2]$, and the projected conditional means vanish both before and after normalization. Thus the uniform simplex has the same ratio lower bound $H_m^2/6$. The example uses a compact convex body with nonempty interior and finitely many explicit cells; no singular limiting partition is needed.

The Lean file checks that the chosen cells are convex and give a unique index on the whole space, the exact split integral and Gamma moments, the uniform half-tail inequality, and the unbounded logarithmic lower bound. The manuscript identifies the product and simplex probability laws by changes of variables. The rational replay checks 32 dimensions from 2 through 64 and the exact rescaling relation. From the artifact directory run `python3 verify.py`.

The ordinary KLS Poincaré conjecture concerns a different statistic without an average of maxima over arbitrary convex partitions. [Brosse and the Numina Collaboration, *The KLS theorem and its methods*, Chapter 22](https://human-ai-mathematics.github.io/kls-conjecture-search/conditional-fiber-frame/), uses the same fixed-pair uniform redistribution fact for the simplex in equations (22.7)–(22.9). Their Proposition 22.1 controls a vertex-cap test function for a fixed frame of line resamplings. Here the selected direction varies with the convex partition cell, and the statistic is the mean of the largest variances.
