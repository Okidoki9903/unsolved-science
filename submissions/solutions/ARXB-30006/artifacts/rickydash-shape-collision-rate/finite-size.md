# The convergence rate at each leaf count

For two independent critical beta-splitting trees let $S_2(n)$ be the probability of matching shapes at $n$ leaves. With the exponential rate $\rho_2=\lim_n S_2(n)^{1/n}$, the following estimate holds at **every** leaf count as $n\to\infty$:

$$\log S_2(n)=n\log\rho_2+o(n^\varepsilon)\qquad(\text{every fixed }\varepsilon>0). \tag{1}$$

The result holds in both child-order conventions and for each fixed real shape moment $1\le s<\infty$ in place of 2. For $s>1$, the largest subsequential power exponent of the error in the log of the root estimator is exactly $-1$. A finite interval for $\rho_s$ also converges up to every positive power of this inverse-size rate. Applying that certificate to four unordered trees gives $0.088134<\rho_4<0.088295$. [Primary question, §4.6](https://arxiv.org/html/2303.02529v3#S4.SS6) · [Rate existence and earlier extrapolation](https://github.com/Okidoki9903/unsolved-science/pull/2311) · [Previous two-tree bounds](./proof.md)

Here shapes omit leaf labels and edge lengths. Keep child order consistently or forget it consistently. Set $S_s(n)=\sum_T p_n(T)^s$, $c_s=2^{s-1}$ for ordered children and $c_s=1$ for unordered children. The root is split at $i+j=n$ with probability $q(n,i)=n/(2H_{n-1}ij)$ for that ordered split. All logarithms are natural and $H_k=\sum_{l=1}^k1/l$. Write

$$a_n(r)=\frac{S_s(n)}{c_s n^s r^n},\qquad a_n=a_n(\rho_s),\qquad P_N(r)=\sum_{i\le N}a_i(r).$$

All sums over sizes start at one. Two inputs from the earlier cumulative proof are $P_N(\rho_s)\sim(\log N)^s$ and the critical upper bound $P_N(\rho_s)\le C_s H_N^s$. They hold for both conventions and all the stated real orders. The first is used on intervals with endpoints that are fixed powers of one another. [Cumulative theorem with proof](https://github.com/RickyDash/unsolved-science/blob/8804047b7fba79bb120cf4cc3dd6cde6cecdbf36/submissions/solutions/ARXB-30006/artifacts/rickydash-averaged-collision-prefactor/proof.md)

## Covering an exact size with sufficiently probable blocks

Gluing children at a prescribed split gives $S_s(i+j)\ge q(i+j,i)^s S_s(i)S_s(j)$. In the unordered convention, summing coincident parent atoms can only increase their summed $s$th powers. Children whose sizes agree are included in this argument. After normalization, for any $r>0$,

$$a_{i+j}(r)\ge\frac{d_s}{H_{i+j-1}^s}a_i(r)a_j(r),\qquad d_s=c_s/2^s. \tag{2}$$

Fix $0<\delta<1$. At every sufficiently large integer $j$ the positive mass in $j^{1-\delta}<k\le j$ is asymptotic to $[1-(1-\delta)^s](\log j)^s$. The interval contains at most $j$ integers, so it contains a $k$ with $a_k\ge1/j$. Starting from the desired size $n$, select such a $k$ at the current residual $j$ and replace $j$ by $j-k$. A positive residual below the fixed applicability threshold can be used as one final block.

The number $b$ of blocks is at most $1+n^\delta/\delta$. Indeed, each large-residual step spends at least $\delta$ of the potential $j^\delta$, by concavity:
$$j^\delta-(j-k)^\delta\ge\delta j^{\delta-1}k\ge\delta.$$
This includes the last step if $k=j$. Write $\eta>0$ for the minimum of 1 and the finitely many positive $a_k$ below the threshold. Every selected coefficient is at least $\eta/n$. Build a single tree by joining the blocks successively. All parent indices are at most $n$. Repeated application of (2) at $r=\rho_s$ gives

$$a_n\ge(\eta/n)^b(d_s/H_n^s)^{b-1}.$$

Consequently $-\log a_n\le C_{s,\delta}n^\delta\log(en)$. On the other side $a_n\le C_s H_n^s$. For each $\varepsilon>0$ choose $\delta<\min(1,\varepsilon)$. Both the logarithmic normalization $s\log n+\log c_s$ and $n^\delta\log(en)$ are $o(n^\varepsilon)$. This proves (1) and its real-order version.

In particular $e_n=\log(S_s(n)^{1/n}/\rho_s)=o(n^{-1+\varepsilon})$ for every $\varepsilon>0$. For $s>1$ and any $0<\xi<s-1$, infinitely many $n$ have $S_s(n)>\rho_s^n n^{s-1-\xi}$. Otherwise $a_n=O(n^{-1-\xi})$ eventually and the cumulative mass would be finite. On those sizes $e_n>(s-1-\xi)\log n/n$. Hence

$$\limsup_{n\to\infty}\frac{\log|e_n|}{\log n}=-1\qquad(s>1), \tag{3}$$

with $\log 0=-\infty$. At $s=1$ the root estimator is exactly 1. The possible factor $2n\log n$ for two unordered trees and its analogue for ordered children remain undetermined pointwise by (1).

## A finite bracket and its convergence

Let $\alpha=0$ for ordered children and $\alpha=1-2^{1-s}$ for unordered children. Define
$$R_N(r)=\sum_{\substack{i,j\le N\\i+j>N}}a_i(r)a_j(r),\qquad K_N=\frac{2}{1-\alpha}(1+1/H_N)^{2s}.$$
Let $L_N$ and $U_N$ be the unique positive roots of the following separate scalar equations:
$$P_N(L_N)=K_N H_N^s,\qquad P_N(U_N)+\sqrt{R_N(U_N)}=H_N^s. \tag{4}$$
Both left-hand sides are continuous and strictly decreasing from infinity to zero. Each equation therefore uses only the finite moments through $N$.

For completeness, write $Y_m=P_m(r)/H_m^s$. Summing the collision recursion through $2m$ retains the square of the prefix through $m$, with total diagonal subtraction at most $\alpha P_m(r)^2$. Since $H_{2m}\le H_m+1$, we have $Y_{2m}\ge Y_m^2/K_N$ for every $m\ge N$. If $Y_N>K_N$ the positive prefix grows exponentially in its size along repeated doublings, implying $r<\rho_s$. For the upper test, when $P_N(r)+\sqrt{R_N(r)}<H_N^s$ the strict inequality persists after multiplying each coefficient by $z^i$ for some real $z>1$. The quadratic upper induction for the tail then bounds $\sum_{i>N}a_i(r)z^i$ by $H_N^s-\sum_{i\le N}a_i(r)z^i$. This implies $r>\rho_s$. Thus $L_N\le\rho_s\le U_N$. [Tail induction and diagonal bound, §§1–2 and 5](https://github.com/RickyDash/unsolved-science/blob/8804047b7fba79bb120cf4cc3dd6cde6cecdbf36/submissions/solutions/ARXB-30006/artifacts/rickydash-averaged-collision-prefactor/proof.md)

Fix $0<\delta<1$ and put $h=N^{-1+\delta}$. At $r_-=\rho_s e^{-h}$ the block argument gives some $N^{1-\delta/2}<k\le N$ with $a_k\ge1/N$. Thus $P_N(r_-)\ge\exp(N^{\delta/2})/N>K_N H_N^s$ eventually. At $r_+=\rho_s e^h$, partial summation of the positive cumulative equivalent gives
$$P_N(r_+)\le\sum a_i e^{-hi}\sim(\log(1/h))^s=((1-\delta)\log N)^s.$$
Also $R_N(r_+)\le e^{-Nh}P_N(\rho_s)^2$. It follows that $P_N(r_+)+\sqrt{R_N(r_+)}<H_N^s$ eventually, since $(1-\delta)^s<1$. These two tests give $r_-<L_N\le U_N<r_+$ for large $N$. In particular
$$\log(U_N/L_N)=o(N^{-1+\varepsilon})\qquad(\varepsilon>0). \tag{5}$$
For (5) choose $\delta<\varepsilon$ as well. The finite inequalities certify each reported interval directly. The convergence theorem does not prescribe a universal size at which a specified decimal precision is attained. For computable orders the finite roots can be enclosed by directed arithmetic. The certificate below uses integer orders.

## Four matching unordered trees

The fourth shape moment is the probability that four independent trees have the same shape. Here $\alpha=7/8$. Applying the two strict tests in (4) gives the following enclosures. The endpoints are trial rates rounded outward on a grid of millionths.

| Maximum leaf count used | Lower rate | Upper rate |
| ---: | ---: | ---: |
| 128 | 0.084312 | 0.089529 |
| 512 | 0.087253 | 0.088550 |
| 2,048 | 0.088007 | 0.088330 |
| 4,096 | 0.088134 | 0.088295 |

These bounds also locate the convergence radius of the equal-child correction in the normalized **two-tree** generating function. The nonzero coefficient at index $2m$ is proportional to $S_4(m)/(m^4\rho_2^{2m})$, with only a harmonic weight and a shift of one in the series. The root test gives radius exactly $\rho_2/\sqrt{\rho_4}$. Combining the last row with $0.43175\le\rho_2\le0.43176$ places that radius strictly between **1.4529 and 1.4544**. This is the analytic correction from identical children. The full normalized two-tree series has convergence radius 1. [Two-tree rate certificate](./proof.md) · [Radial equation and analytic role of the correction](https://github.com/RickyDash/unsolved-science/blob/8804047b7fba79bb120cf4cc3dd6cde6cecdbf36/submissions/solutions/ARXB-30006/artifacts/rickydash-averaged-collision-prefactor/continuation.md)

## Reproduction

From this directory, run

~~~sh
python finite_size.py > replay.json
cmp replay.json finite-size-checks.json
python verify_finite_size.py
~~~

The first program uses integer enclosures in units of $10^{-18}$ for geometrically rescaled coefficients, starting from exact fourth and eighth moments through 48 leaves. Here the geometric factor is $(11/125)^{-n}$ for the fourth moment. The eighth-moment upper bound drops its nonnegative identical-child correction beyond the exact seed. In the fourth-moment lower bound the exact inequality $S_8(m)\le S_4(m)^2$ supplies a second lower bound for the central term. All divisions round outward. Each upper test checks a positive headroom and compares its square with the excluded part of the prefix square. Signed finite-sum rounding is kept separate from the root search. The checker also enumerates the plane weights of 6,918 trees through ten leaves, compares 1,080 prescribed split inequalities and checks 240 greedy size decompositions in both conventions and at three geometric scales. [Integer checker](./finite_size.py) · [Exact output](./finite-size-checks.json)

The second program recomputes all eight interval endpoints at the raw probability scale with 43 significant digits, directed decimal rounding, an exact 52-leaf seed and a prefix-sum evaluation of the excluded pairs. It verifies both inequalities for the correction radius using rational squares. The formal file proves telescoping of the greedy potential and multiplication of the block lower bounds, along with the earlier upper induction. The infinite-size statements have written proofs for review. [Independent decimal checker](./verify_finite_size.py) · [Lean declarations](./Collision.lean)
