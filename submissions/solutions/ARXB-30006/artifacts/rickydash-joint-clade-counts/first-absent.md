# The first clade leaf count missing from a critical beta-splitting tree

Let $N_{n,j}$ count clades with $j$ descendant leaves in one discrete critical beta-splitting tree on $n\ge2$ leaves. Count the root and put $N_{n,j}=0$ for $j>n$. The first absent leaf count is
$$
 F_n=\min\{j\ge2:N_{n,j}=0\}.
$$
Every tree contains a cherry, so $3\le F_n\le n+1$. We count a size as present as soon as any clade has that many leaves, regardless of its branching pattern. The original survey's Open Problem 9 asks about the joint counts. Its Open Problem 7 and later work by Brandenberger, Chin and Mossel study individual branching patterns. [Original questions](https://arxiv.org/html/2303.02529v3#S4.SS8) · [Extremal shape statistics](https://arxiv.org/abs/2609.24973)

**The first absent size has growth exponent one half.** With natural logarithms,
$$
 \frac{\log F_n}{\log n}\ \xrightarrow{\Pr}\ \frac12 .
$$
More quantitatively, there is a universal finite constant $C_0$ such that, for integers $2\le J\le n$,
$$
 \Pr(F_n\le J)\le C_0 J^2/n + J^{-3}.                              \tag{1}
$$
For every $c>\sqrt{3}/\pi$,
$$
 \Pr\!\left(F_n>c\sqrt{\frac{n\log n}{\log\log n}}\right)\longrightarrow0. \tag{2}
$$
In particular, for any positive sequence $u_n=o(\sqrt n)$, all sizes from 2 through $\lfloor u_n\rfloor$ occur with probability tending to one. At 128 leaves the median $F_n$ is 14 and its interquartile range is 12–17. A subsequent stopping-line argument proves $F_n/\sqrt n\to\sqrt6/\pi$ in probability and gives the limiting fluctuations and three larger finite-tree medians. [Sharp first-gap law](./gap-limit.md) [Finite certificate](./results/first-absent.json)

## Covering every small size

Write $H_k=\sum_{i=1}^k i^{-1}$. At size $s$, the oriented root split has probability $q_s(i)=s/[2H_{s-1}i(s-i)]$ for child sizes $i,s-i$. Conditional on a split, its two subtrees evolve independently. Use two earlier estimates for this split law. First, for $s\ge8j$,
$$
 M_{s,j}=\mathbb E N_{s,j}\ge \frac{sH_{j-1}}{\zeta(2)j(j-1)},\qquad
 \operatorname{Var}N_{s,j}\le B M_{s,j}
$$
with one finite $B$ for all $s,j$. The variance bound follows from the uniform growing-size estimate and the fixed-size variance bounds for the finitely many smaller $j$. Second, the expected number $T_{n,m}$ of all clades larger than $m$ is at most $nH_m/m$ for $n>m$. [Tagged-leaf occupation formula](https://arxiv.org/abs/2412.12319) · [Signed finite estimate](https://github.com/RickyDash/unsolved-science/blob/be3e550231dd11ebc9f5be669be02800e30e3e20/submissions/solutions/ARXB-30006/artifacts/rickydash-uniform-occupation/proof.md) · [Variance bound and deletion estimate](./growing-counts.md)

Fix $J\ge2$. Set $L=\max(8J,\lceil A J(J-1)/H_{J-1}\rceil)$ with a sufficiently large absolute $A$, and $m=\lfloor n/[16\log(2J)]\rfloor$. Since $H_{j-1}/[j(j-1)]$ decreases, for every $j\le J$, $j\ge2$, and $v\ge L$, the mean bound gives $M_{v,j}\ge2B$. Chebyshev's inequality then gives $\Pr(N_{v,j}=0)\le1/2$. Also $L\log(2J)\le C_1J^2$. If $m<2L$, enlarging $C_0$ in (1) already bounds the probability by one. Assume henceforth $m\ge2L$.

Expose only the splits of components larger than $m$. The resulting terminal components partition the $n$ leaves. Let $U$ be the total number of leaves in terminal components of size less than $L$. Each such component is produced once by an exposed split. Given a split of size $s>m$, the expected combined mass of its children smaller than $L$ is
$$
 2\sum_{i=1}^{L-1} i q_s(i)
 = \frac{1}{H_{s-1}}\sum_{i=1}^{L-1}\frac{s}{s-i}
 \le \frac{2L}{H_m}.
$$
Conditional expectation over the exploration and the bound on $\mathbb E T_{n,m}$ give $\mathbb E U\le2Ln/m$. Therefore $\Pr(U>n/2)\le4L/m$. On its complement at least $n/2$ leaves lie in components of sizes between $L$ and $m$. There are at least $n/(2m)$ such components. Conditional on the exposed splits their unexamined trees are independent. For any fixed $2\le j\le J$, the probability that *every* one of these components misses size $j$ is at most $2^{-n/(2m)}$. A union bound gives
$$
 \Pr(F_n\le J)\le4L/m+J\,2^{-n/(2m)}\le C_0J^2/n+J^{-3}.
$$
The choices of $m,L$ give the last inequality directly, using $m\ge n/[32\log(2J)]$ in this case. Equation (1) yields $\sqrt n/F_n=O_{\Pr}(1)$ by choosing $J=\lfloor\sqrt n/K\rfloor$ and taking $K$ large. This also gives the covering assertion, including bounded sequences $u_n$.

## Independent Poisson counts on a growing block of sizes

This upper bound uses simultaneous control of a growing number of coordinates. Take any set $\mathcal J$ of $d\ge1$ distinct integers in $[J,CJ]$, $J=\min\mathcal J\ge2$, with fixed $C$ and $n\ge16CJ$. Put $m_*=nH_J/J^2$ and $M_j=M_{n,j}$. There is a constant depending only on $C$ such that
$$
 d_{\mathrm{TV}}\!\left(\mathcal L((N_{n,j})_{j\in\mathcal J}),
            \bigotimes_{j\in\mathcal J}\mathrm{Pois}(M_j)\right)
 \ \lesssim_C\
 \frac{d}{H_J}\left[m_*(H_d+d/J)+\sqrt{m_*}\right].                  \tag{3}
$$
The estimate is useful when its right side is small. It has explicit dependence on dimension.

For the proof, at a split of size $s$ let $b_j(s)$ be the conditional expected number of size-$j$ children, $b=\sum_j b_j$, and $D(s)$ the conditional probability of two target children. Over the $n-1$ explored splits $s_t$, put $A_j=\sum_t b_j(s_t)$. The finite coupling inequality with no dimension restriction bounds the TV distance by
$$
 2\,\mathbb E\sum_t D(s_t)+\mathbb E\sum_t b(s_t)^2
             +\sum_{j\in\mathcal J}\sqrt{\operatorname{Var}A_j}.
$$
Its proof uses one independent Poisson process for each target, a coupling of one tree split, and optional sampling of the clocks at the random compensator times. The one-coordinate estimate $\operatorname{Var}A_j\lesssim M_j/H_j^2$ has no dependence on the number of other targets. For the present range, $M_j\asymp_C m_*$. The same occupation bound gives $M_{j+k}=O_C(m_*)$ for $j,k\in\mathcal J$. [Finite coupling, equations (2) and (6)](./growing-counts.md)

For $s>j$, $b_j(s)=(1/j+1/(s-j))/H_{s-1}$, and it vanishes for $s\le j$. The positive integers $s-j$ are distinct. At most $d$ of their reciprocal terms appear and they sum to at most $H_d$. Hence $\sup_s b(s)\le (d/J+H_d)/H_J$. Since $\mathbb E\sum_t b(s_t)=\sum_j M_j$, this bounds the quadratic term by $O_C(d\,m_*(d/J+H_d)/H_J)$. A targeted left and right child of sizes $j,k$ requires a parent of size $j+k$ and has conditional probability $q_{j+k}(j)=O_C(1/(JH_J))$. Summing $M_{j+k}q_{j+k}(j)$ over at most $d^2$ ordered pairs bounds the two-child term. The one-coordinate variance estimate bounds the remaining sum by $O_C(d\sqrt{m_*}/H_J)$. Together these estimates prove (3).

For (2), take $W=\sqrt{n\log n/\log\log n}$, $a=1/(2\zeta(2))=3/\pi^2$ and $c>\sqrt a$. Choose $a/c^2<\gamma<\delta<1$. Use $d=\lfloor(\log n)^\delta\rfloor$ consecutive integer sizes ending at $\lfloor cW\rfloor$. Uniformly on this block the signed occupation estimate gives
$$
 M_j=\frac{nH_{j-1}}{\zeta(2)j(j-1)}+O(H_j/j)
      =(a/c^2+o(1))\log\log n .
$$
In (3), $H_J\asymp\log n$ and $m_*=O_c(\log\log n)$, so the distance tends to zero. In the independent product every coordinate has probability at least $(\log n)^{-\gamma}$ to be zero for all sufficiently large $n$. The probability that every coordinate is positive is at most $\exp[-d(\log n)^{-\gamma}]\to0$. This transfers to the tree by (3). Having $F_n>cW$ requires every coordinate in this block to be positive. This proves (2) and, with (1), the asserted logarithmic exponent.

## Runs of consecutive present or absent sizes

Fix $c>0$, put $s_n=\sqrt{n\log n}$, begin at $J=\lfloor c s_n\rfloor$, and examine $d\to\infty$ consecutive sizes with $d\log(d+1)=o(\log n)$. The window of counts converges in TV to $d$ independent Poisson variables with common mean $\lambda=a/c^2$, in the sense that the distance between these two changing-dimensional distributions tends to zero. Indeed $m_*=O_c(1)$, so (3) tends to zero. Uniformly in the window,
$$
 |M_j-\lambda|=O_c\!\left((1+\log\log n)/\log n+(d+H_J)/J\right).
$$
The product of $d$ times this bound tends to zero. For the first term, split at $d=\sqrt{\log n}$ and use $\log d\ge\tfrac12\log\log n$ above that split. Coupling Poisson variables by adding an independent increment bounds the distance between the two product laws by $\sum_j|M_j-\lambda|$.

Consequently in this window, with $L_0,L_1$ the longest consecutive runs of absent and present leaf counts,
$$
 \frac{L_0}{\log d}\xrightarrow{\Pr}\frac{1}{\lambda},\qquad
 \frac{L_1}{\log d}\xrightarrow{\Pr}\frac{1}{-\log(1-e^{-\lambda})}.
$$
For a symbol of probability $q\in(0,1)$ in an independent Bernoulli sequence, the chance of a run of length $r$ is at most $d q^r$. The chance that none of the $\lfloor d/r\rfloor$ disjoint blocks of length $r$ consists entirely of that symbol is $(1-q^r)^{\lfloor d/r\rfloor}$. Choosing lengths above and below $\log d/|\log q|$ gives the two limits after transfer in TV. Thus the tree result uses the classical independent run calculation only after proving a growing-block approximation. [Classical Bernoulli runs](https://doi.org/10.1007/BF02795493)

## Exact finite comparisons

The quartiles are the smallest integers at which the cumulative probability reaches 25, 50 or 75 percent. All 72 stored survival probabilities, including the sure presence of size two, have outward interval widths of at most $10^{-9}$.

| Leaves | 25th percentile | Median first absent size | 75th percentile |
|---:|---:|---:|---:|
| 8 | 4 | 5 | 6 |
| 16 | 5 | 6 | 7 |
| 32 | 7 | 8 | 9 |
| 64 | 9 | 11 | 12 |
| 128 | 12 | 14 | 17 |

For instance, at 64 leaves $\Pr(F_n>12)$ is between 0.249927503 and 0.249927504. Its closeness to one quarter makes a simulation-based determination of that quartile difficult. At 128 leaves $\Pr(F_n>14)$ is between 0.484794025 and 0.484794026. [Numerical intervals](./results/first-absent.json)

Five consecutive sizes give a separate finite dependence check. Each window begins at $\lfloor\sqrt{3n\log n}/\pi\rfloor$, corresponding to $\lambda=1$ in the limiting count law. The TV distance compares the joint law of the five presence indicators with the product of their five **finite-tree marginal** presence probabilities. The values below are rounded to six decimals. They give no finite rate or monotonicity claim.

| Leaves | Window | TV from independence | Mean longest absent run | Mean longest present run |
|---:|---|---:|---:|---:|
| 32 | 5–9 | 0.024918 | 0.993635 | 3.334951 |
| 64 | 8–12 | 0.030968 | 0.972940 | 3.345684 |
| 128 | 13–17 | 0.045706 | 1.050289 | 3.214327 |

For the primary calculation let $g_s(S)$ be the probability of avoiding every size in $S$, divided by $s$. At a forbidden root it vanishes, at a leaf it is one, and otherwise
$$
 g_s(S)=\frac{1}{2H_{s-1}}\sum_{i=1}^{s-1}g_i(S)g_{s-i}(S).
$$
Inclusion–exclusion over $S\subseteq\{3,\ldots,k\}$ gives $\Pr(F_n>k)$. An additional inclusion–exclusion requiring specified sizes while forbidding the other window sizes gives all $2^5$ local patterns per host. Every binary64 product, sum and normalization has outward rounding. Exact rational arithmetic combines the floating endpoints after the root recursion.

The independent calculation tracks the probability that *all* observed sizes lie in an allowed set, using the normalized split weights $q_s(i)$. Its integer intervals have denominator $2^{60}$. It recovers the distribution of actual size masks by subset inversion and checks every survival interval, all 15 quartiles, the 96 local pattern probabilities and all nine local statistics. The widest second survival enclosure is less than $2.1\times10^{-12}$. As a third check, direct rational combination of pairs of subtree masks by set union reproduces all 24 reported survival cells for 8 and 16 leaves. There are 3,375 positive masks in the 16-leaf calculation. [Independent receipt](./results/first-absent-verification.json)

The integer calculation splits each number into two 30-bit limbs. Products of individual limbs fit into 61 bits, and the intermediate sum of two cross products plus the carry fits into 62 bits. For any root size $s\le128$, the upper sum before clamping is at most $2^{60}+s+2$, since the exact folded split weights sum to one and every weighted term adds at most two rounding units beyond the rounded split weight. The implementation uses unsigned 64-bit arithmetic for that stage and signed 64-bit arithmetic for the bounded probability differences. Lean checks the exact identity for the product quotient. The stopping-line probability estimates, coupling and asymptotic results above are written proofs for review. [Primary program](./first_absent.py) · [Integer and rational verifier](./verify_first_absent.py) · [Lean carry identity](./FirstAbsent.lean)

~~~sh
python -m pip install -r requirements.txt
python first_absent.py > replay-first-absent.json
cmp replay-first-absent.json results/first-absent.json
python verify_first_absent.py replay-first-absent.json > replay-first-absent-check.json
cmp replay-first-absent-check.json results/first-absent-verification.json
lean FirstAbsent.lean
~~~
