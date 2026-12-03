# Where is the first missing clade size?

In one critical beta-splitting tree with $n$ leaves, let $F_n$ be the least integer $j\ge2$ that occurs as the leaf count of no clade. Include the root. Then
$$
 \frac{F_n}{\sqrt n}\ \xrightarrow{\Pr}\ \frac{\sqrt6}{\pi}=0.7796968\ldots . \tag{1}
$$
Its standard deviation is asymptotic to $\sqrt n/\log n$. The limit is a reflected Gumbel distribution, with an explicit centering that includes a $\log\log n$ correction. The previously proved growth exponent $1/2$ left both the leading constant and the distribution open. This result concerns clade leaf counts in Aldous and Janson's model. A branching pattern includes additional information about the descendants. [Original model and Open Problem 9](https://arxiv.org/html/2303.02529v3#S4.SS8) · [Previous first-gap bounds](./first-absent.md)

Write $z=\zeta(2)$, $\gamma$ for Euler's constant and define
$$
 s=\sqrt{n/z},\qquad h=\log s,\qquad a=\frac{s}{2h},\qquad
 b=s+a[\log(2h)+\gamma].
$$
For every real $x$,
$$
 \Pr(F_n>b+ax)\longrightarrow \exp(-e^x). \tag{2}
$$
More generally the point measure putting one atom at $(j-b)/a$ for each absent internal size $2\le j\le n$ converges on bounded intervals to a Poisson point process of intensity $e^x\,dx$. Counts in disjoint intervals converge jointly. The probability of any earlier gap, at a scaled location below $-K$, vanishes as $K\to\infty$ after $n\to\infty$. Thus the $r$th missing size has scaled limit $\log G_r$ for fixed $r$, where $G_r$ has the gamma distribution with shape $r$ and unit rate.

Robert and Simatos proved a related empty-bin point process for independent balls placed in bins with a deterministic power-law allocation. In the tree model sizes repeat along dependent ancestral paths, and neighboring sizes can be nested. The transfer below controls joint absence even for adjacent target sizes, then uses the independence of subtrees conditional on a shared stopping line. [Robert and Simatos, section on deterministic power-law decay](https://arxiv.org/abs/0810.3079) · [Quantitative single-size comparison](./diversity-correction.md)

## Joint absence in one subtree

For a fixed number $r$ of distinct target sizes $T$ in $[J,CJ]$, take $J=\min T$, $M=\max T$ and $H=H_J$, where $H_j=\sum_{i=1}^j1/i$. Constants may depend on $C,r$. Let $p_v(T)$ be the chance that a $v$-leaf tree contains none of the target sizes. Put
$$
 \phi_t=\frac{H_{t-1}}{zt(t-1)},\qquad \Phi=\sum_{t\in T}\phi_t,\qquad
 \rho_J(d)=\begin{cases}1/(Hd),&1\le d\le J^{1/3},\\ H/d,&d>J^{1/3}.\end{cases}
$$
For all sufficiently large $J$ and $v\ge8M$ we shall use
$$
 \left|p_v(T)-e^{-v\Phi}\right|
 \ \lesssim\ \frac{vH^4}{J^3}+\frac{H}{J}
       +\frac{vH}{J^2}\sum_{u,t\in T:\ u<t}\rho_J(t-u). \tag{3}
$$
The final sum records the possibility of finding a smaller target below a larger target root. Keeping its improved bound at small separations will control clusters of nearby missing sizes.

To prove (3), let $m_{w,t}=\mathbb E N_{w,t}$ count expected size-$t$ clades at host size $w$. For $w<t$ this is zero, and $m_{t,t}=1$. For $w>t$, write $e_{w,t}=m_{w,t}-w\phi_t$. The signed occupation bound is
$$
 0\le e_{w,t}\le \frac{wH_{t-1}}{8t(w-t)}. \tag{4}
$$
For $1\le d\le t^{1/3}$, $m_{t+d,t}\lesssim 1/(d H_t)$ as $t\to\infty$. Indeed a tagged leaf hits size $t$ with probability $t m_{t+d,t}/(t+d)$. Apply Brandenberger, Chin and Mossel, Theorem 1.1(iii), to this hitting probability with $c=6$, $\ell=1$ and exponent $5/14>1/3$. Their estimate addresses precisely the near-target inputs in (3). In particular for $w>t$, $e_{w,t}=O(1/H)$ uniformly. Apply the short-range bound for $w-t\le t^{1/3}$, (4) for $t^{1/3}<w-t<t$ and (4) again for $w\ge2t$. The second range costs at most $O(H/J^{1/3})$. [Brandenberger, Chin and Mossel, Theorem 1.1](https://arxiv.org/html/2505.24821v3#S1) · [Primary harmonic-descent formula](https://arxiv.org/abs/2412.12319) · [Written proof of (4)](https://github.com/RickyDash/unsolved-science/blob/be3e550231dd11ebc9f5be669be02800e30e3e20/submissions/solutions/ARXB-30006/artifacts/rickydash-uniform-occupation/proof.md)

Put $x_w=w\Phi$, $e_w=\sum_{t\in T}m_{w,t}-x_w$ and $g_w=e^{-x_w}(1-e_w)$. Since $e_w\ge-x_w$, $g_w\le1$. For $w<t$ the corresponding residual is negative, and at most one target contributes the exceptional $e_{t,t}=1-t\phi_t$. The preceding uniform bound therefore gives $e_w\le1+O_r(1/H)\le2$, so $|g_w|\le1$. This bound permits comparison of the real numbers $g_w$ with the actual probabilities through each independent split.

Below $J$, $p_w=1$ and $|p_w-g_w|\le x_w^2/2$, by integrating $x e^{-x}$ from zero. At a target $t$, $p_t=0$ and
$$
 |g_t|\le x_t+\sum_{u\in T:\ u<t}m_{t,u}
 \lesssim H/J+\sum_{u<t}\rho_J(t-u).
$$
For the last inequality use the short-range bound when $t-u\le J^{1/3}$, and otherwise (4) and $t\phi_u=O(H/J)$. At every other size $w>J$, let $i,k=w-i$ be the ordered child sizes with probability $q_w(i)=w/[2H_{w-1}i(w-i)]$. The mean recursion gives $\mathbb E_q(e_i+e_k)=e_w$, and therefore
$$
 \mathbb E_q(g_i g_k)-g_w=e^{-x_w}\mathbb E_q(e_i e_k).
$$
The difference of the products for the true and comparison functions is bounded by the sum of the two child errors since all four factors have absolute value at most one. Iterate from the root, stopping at a target or below $J$.

For completeness, bound the resulting error sum. We use $\mathbb E N_{v,w}\lesssim vH_w/w^2$ for $2\le w\le v/2$ from (4), and $\mathbb E\sum_{w>K}N_{v,w}\le vH_K/K$ for $K<v$. The latter follows by induction on the first split. Charging every stopped vertex by its unconditional occupation is an upper bound. The below-$J$ costs sum to $O(vH^3/J^3)$, including $N_{v,1}=v$. Target roots have expected occupation $O(vH/J^2)$ each. [Large-clade bound](./growing-counts.md) · [One-target charging argument](./diversity-correction.md)

On $I=[J,2M)$, $\sum_{w\in I}|e_w|\lesssim H^2$. For one coordinate the terms $w<t$ sum to $O(H)$, the root costs at most one, and (4) gives a harmonic sum $O(H^2)$ above $t$. Outside $I$, $|e_w|\lesssim H/J$. Two children outside $I$ charge their squared errors using $2|e_i e_k|\le e_i^2+e_k^2$. Below $J$ use the same squared bound as before, and above $2M-1$ the expected number of vertices is $O(vH/J)$. Mixed children cost at most $O((H/J)(vH/J^2)H^2)$. For two children in $I$ the parent size is below $4M\le v/2$, with expected occupation $O(vH/J^2)$ and oriented split probability $O(1/(JH))$. Sum $|e_i e_k|$ over the ordered pairs to obtain $O(vH^4/J^3)$. Finally $|g_v-e^{-x_v}|\le|e_v|=O(H/J)$. These estimates prove (3).

## Many independent subtrees on a single cut

Let $L=\log n$, $m=\lfloor n/L^2\rfloor$ and $M_0=\lceil2s\rceil$. Expose all splits of components larger than $m$. The remaining $Q$ components partition the leaves. By the large-clade bound,
$\mathbb E Q\le1+nH_m/m=O(L^3)$, since every split increases the number of components by one. Thus $Q\le L^5$ with probability tending to one. Expose completely the components smaller than $8M_0$. Their total number of leaves is at most $8M_0 Q$. Each such tree contains on average $O(L)$ clades of size in $[s/2,2s]$, again by the large-clade bound. Conditional on the cut with $Q\le L^5$, Markov's inequality shows that these trees represent at most $L^8$ distinct sizes in that interval with probability $1-O(L^{-2})$. Call them the excluded sizes. We henceforth condition on the cut and on those wholly exposed small trees, on this good event. All remaining trees are independent. Their sizes $v$ lie in $[8M_0,m]$ and sum to $n'=n-O(sL^5)$. The exposed upper split vertices have sizes above $m$ and cannot hit the interval.

For a fixed $r$ and target tuple in $[s/2,2s]$ avoiding the excluded sizes, the conditional joint absence probability is $\prod_v p_v(T)$. For each component $v\Phi=O_r(1/L)$. With (3), the individual errors are uniformly $o(1)$ because $H=O(L)$ and $H\rho_J(d)$ is bounded uniformly for $d\le J^{1/3}$ and is $O(L^2/J^{1/3})$ otherwise. Both factors whose logs we compare are consequently bounded below by $1/2$ for large $n$. The accumulated error in the log is at most a constant times
$$
 nH^4/J^3+QH/J+(nH/J^2)\sum_{u<t}\rho_J(t-u).
$$
The first two terms tend to zero. Since $n/J^2=O(1)$, the last term is bounded by a constant depending on $r$. It tends to zero uniformly when the tuple has minimum separation at least $L^4$. In that case short distances give $O(L^{-4})$ per pair and longer distances give $O(L^2/J^{1/3})$. Also $(n-n')\Phi=o(1)$. Writing $q_j^*=e^{-n\phi_j}$, we have obtained the following uniform conditional bounds.

- For every eligible tuple the probability of joint absence is at most $C_r\prod_{j\in T}q_j^*$.
- For tuples with all distances at least $L^4$, and for every individual eligible size, the probability is $(1+o(1))\prod_{j\in T}q_j^*$.

An excluded target already occurs and has zero absence probability. For the left tail we also require a one-sided estimate over a larger interval. Put $J_0=\lfloor\sqrt n/L^{1/4}\rfloor$. For $J_0<j< s/2$, ignore possible presences in the small trees, then apply (3) with one target $J=j$. We still have $v\phi_j=O(L^{-1/2})$. The log errors are at most $O(nL^4/J_0^3+Q L/J_0+(n-n')L/J_0^2)=o(1)$. Thus $(1+o(1))q_j^*$ is a uniform conditional upper bound across this whole interval as well.

## Rare gaps and the centering

For bounded $y$ and $j=\lfloor b+ay\rfloor$, the harmonic-number estimate gives
$$
 n\phi_j=h-\log(2h)-y+o(1)=\log a-y+o(1),\qquad
 a q_j^*\longrightarrow e^y . \tag{5}
$$
Indeed $j=s[1+(\log(2h)+\gamma+y)/(2h)]+O(1)$. Expand $s^2(\log j+\gamma)/j^2$, whose error as an approximation to $n\phi_j$ is $O(h/s)$. The quadratic Taylor remainder in the expansion is $O((\log h)^2/h)$. These estimates are uniform on compact $y$ intervals.

Consider finitely many disjoint bounded intervals in the scaled coordinate. For any fixed collection of factorial moment orders with sum $r$, expand the product of falling factorials into ordered distinct tuples. Before excluding any tuples, summing $\prod q_j^*$ tends by (5) and Riemann summation to the product of the corresponding powers of $\int_I e^y\,dy$. In the union of these intervals there are $O(a)$ candidate sizes, each weighted by $O(1/a)$. The $O(L^8)$ excluded sizes affect the sum by $O_r(L^8/a)$. Tuples with some distance below $L^4$ number $O_r((1+L^4)a^{r-1})$, and hence contribute $o(1)$ even with the factor $C_r$ allowed by the first conditional bound. All other tuples have relative error $o(1)$. Every conditional mixed factorial moment therefore tends, uniformly on good cuts, to that of the independent Poisson counts. The Poisson laws are moment-determinate, so this yields conditional joint convergence along any sequence of good cuts. Since the good event has probability tending to one, the unconditional distributions converge. First conditional moments also give tight counts on compact sets, giving the stated point-process convergence.

To control the first point, the preceding stopping-line coverage theorem yields $\Pr(F_n\le J_0)=o(1)$. The summed upper bound for the sizes $J_0<j<s/2$ tends to zero since $n\phi_{\lfloor s/2\rfloor}=4h+O(1)$ and $\phi_j$ decreases. On $s/2\le j\le2s$ one has
$$
 n(\phi_j-\phi_{j+1})
 =\frac{n[2H_{j-1}-(j-1)/j]}{zj(j-1)(j+1)}\ \ge c/a
$$
with an absolute $c>0$. The sum of $q_j^*$ from $s/2$ to $\lfloor b-Ka\rfloor$ is at most $C a q^*_{\lfloor b-Ka\rfloor}$ by a geometric sum. Its upper limit is at most $C e^{-K}$ by (5). A union bound, the good-event estimate and then $K\to\infty$ exclude earlier points. The limiting void probability over $(-\infty,x]$ is $\exp(-e^x)$, proving (2), then (1) since $a/s\to0$ and $b/s\to1$. Applying $x\mapsto e^x$ gives the unit-rate Poisson arrival times and the assertion for subsequent missing sizes. [Small-size coverage bound, equation (1)](./first-absent.md)

## First-gap moments

Let $Z_n=(F_n-b)/a$. Its absolute moments of every fixed positive order converge to those of $\log E$, $E$ a unit-rate exponential variable. In particular
$$
 \mathbb E F_n=s+a\log(2h)+o(a),\qquad
 \operatorname{Var}F_n\sim z a^2=\frac{n}{[\log(n/z)]^2}. \tag{6}
$$
The mean correction follows because $\mathbb E\log E=-\gamma$ cancels the $\gamma$ in $b$. The variance of $\log E$ is $\pi^2/6$. Both identities follow by differentiating $\mathbb E E^t=\Gamma(1+t)$ at zero.

We give the tail argument since distributional convergence alone leaves (6) undecided. Fix positive $A,K$ and let $L=\log n$. For all $0\le x\le K\log L$, the preceding proof can be made quantitative in the form
$$
 \Pr(|Z_n|>x)\le C_{A,K}e^{-x}+O_{A,K}(L^{-A}). \tag{7}
$$
Choose fixed $B>A+1$, take $J_0=\lfloor\sqrt n/L^B\rfloor$, and replace the cutting threshold by $m=\lfloor n/L^{2B+3}\rfloor$. Then $\mathbb E Q=O(L^{2B+4})$. Markov bounds the probability that $Q>L^{2B+5+A}$ by $O(L^{-A})$. Conditional on this bound, exposing the small components excludes at most $L^{2B+7+2A}$ sizes with exceptional probability $O(L^{-A})$. The lost leaf mass is still at most $8M_0 Q$. The small-size coverage probability through $J_0$ is $O(L^{-2B}+J_0^{-3})$ by the earlier theorem. On the other sizes from $J_0$ to $2s$, the largest single-component exponent $v\phi_j$ is $O(L^{-2})$. The one-target log comparisons have error bounded by a fixed power of $L$ times $n^{-1/2}$. For eligible singletons on $[s/2,2s]$ this gives relative error $O(L^{-A})$. For pairs there with distance at least $L^{A+2}$, the term $H\rho_J(d)$ in (3) is $O(L^{-A})$. The remaining pairs have the uniform constant bound above.

In (5), for $|y|\le K\log L+2$ the error in the exponent remains $O_K((\log L)^2/L)=o(1)$. Thus $a q_j^*$ lies between constant multiples of $e^y$ uniformly on these windows. With the new cut, the same geometric left-tail argument and small-size coverage bound give the negative half of (7). For the positive half, let $Y$ count missing sizes in $x-1<(j-b)/a\le x$. On good cuts its conditional mean $\mu$ is comparable to $e^x$. Indeed the window has order $a$ eligible sites after discarding only a fixed power of $L$, and each eligible site has probability comparable to $e^x/a$. In the conditional variance, diagonal terms cost at most $\mu$. The $O(a L^{A+2})$ close pairs contribute $O((L^{A+2}/a)\mu^2)$. All other pair covariances have absolute value at most $O(L^{-A})q_j^* q_k^*$ by the relative pair and single estimates. Consequently $\Pr(Y=0\mid\text{exposure})\le C e^{-x}+O(L^{-A})$ by Chebyshev. The event $Z_n>x$ requires $Y=0$. Removing the conditioning gives (7).

For any $p\ge1$, $F_n\le D_n+2$ deterministically since all sizes $2,\ldots,F_n-1$ occur. The previously proved moment bound $\|D_n\|_{2p}\le C_p\sqrt{nL}$ therefore gives $\|Z_n\|_{2p}\le C_p' L^{3/2}$. Choose $A,K>3p+2$ in (7). Cauchy–Schwarz bounds $\mathbb E[|Z_n|^p{\bf1}_{\{|Z_n|>K\log L\}}]$ by $C_p' L^{3p/2}(O(L^{-K}+L^{-A}))^{1/2}=o(1)$. Between any large fixed cutoff $R$ and $K\log L$, integrating (7) against $p x^{p-1}$ gives a tail tending to zero as $R\to\infty$, including the boundary term $R^p\Pr(|Z_n|>R)$. Uniform integrability follows, also for $0<p<1$ by domination. Apply (2) to truncated powers and then remove the truncation. [Diversity moment bound](./size-spectrum.md)

## Finite trees and replay

We certify three further medians of the actual first missing size. Real-valued predictions in the third column insert the limiting median $\log\log2$ in $b+ax$. The last column uses the independent finite-intensity proxy $\prod_{j=2}^k(1-e^{-n\phi_j})$ for survival. The finite survival certificates below bound the true tree probabilities.

| Leaves | Certified tree median | Limiting formula | Finite-intensity proxy median |
|---:|---:|---:|---:|
| 128 | 14 | 12.229 | 13 |
| 256 | 19 | 16.997 | 18 |
| 512 | 27 | 23.661 | 25 |
| 1,024 | 36 | 32.987 | 35 |

For proposed median $k$, check both $t=k-1$ and $t=k$. On a band $j_0,\ldots,t$ let $Y$ count absent sizes and set $M_\ell=\mathbb E\binom{Y}{\ell}$. These moments are sums of all $\ell$-target void probabilities. The even and odd Bonferroni sums bracket the band survival. Subtract $\sum_{3\le j<j_0}\Pr(N_{n,j}=0)$ from the fifth-order lower bound to include every earlier size. Size 2 always occurs. The fourth-order upper bound applies to full survival directly. The bounds are strict on the appropriate sides of one half at both thresholds for each host. The Lean file proves the fourth- and fifth-order inequalities for each positive integer number of misses by Pascal's recurrence. [Median and window certificates](./results/gap-limit.json) · [Earlier 128-leaf certificate](./results/first-absent.json) · [Lean identity](./GapLimit.lean)

A second finite test tracks the number of missing sizes in $-1<(j-b)/a\le0$. Its limiting law is Poisson with mean $1-e^{-1}=0.63212\ldots$. The actual mean is 0.20218, 0.29031 and 0.27806 for 256, 1,024 and 4,096 leaves respectively. At 4,096 leaves the exact window consists of sizes 61 through 66, and the total variation from the limiting Poisson law is 0.22933. These finite enclosures show substantial error at the sampled sizes. A finite error bound for the limiting distribution and its moment formulas remains open. All calculations use model trees. Its signed occupation and coverage inputs and the new argument are written mathematics awaiting review.

Run the two commands below from the artifact directory after installing the pinned Python dependencies. The first solves the forbidden-size root recursion by online polynomial convolution with 192-bit Arb enclosures. It uses $f_1=1$ and $f_v=p_v(T)/v$, setting $f_v=0$ at forbidden sizes. Otherwise $f_v=[z^v](\sum_{i\ge1}f_i z^i)^2/(2H_{v-1})$. Each pair of smaller indices contributes once for each orientation when its later index first becomes available. The independent implementation evaluates the raw split probability times the two child probabilities with positive, outward-bounded sums. It inverts subset probabilities to recover all window count laws and verifies the median bounds. Each split sum has at most $v$ positive products. Twelve times $(v+5)$ binary64 epsilons plus an absolute $10^{-200}$ bound rounding and underflow for the reported $v\le4096$. The proxy quantiles are checked independently by their preceding and crossing log hazards. Complete small-tree survival tables also give the first two moments at 8 and 16 leaves. At 16 leaves the mean first missing size is 6.31149 and its variance is 2.53494. A separate exact rational enumeration of represented-size masks checks both host sizes. [Primary computation](./gap_limit.py) · [Independent verifier](./verify_gap_limit.py) · [Verification receipt](./results/gap-limit-verification.json)

~~~sh
python gap_limit.py > gap-replay.json
python verify_gap_limit.py gap-replay.json
~~~
