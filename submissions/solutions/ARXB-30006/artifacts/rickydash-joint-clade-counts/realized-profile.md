# How far is the full clade-size multiplicity distribution from its limit?

Draw one discrete critical beta-splitting tree with $n$ leaves. Count all internal clades, including its root. Let $K_r$ be the number of distinct leaf counts that occur exactly $r$ times among those clades, $D=\sum_{r\ge1}K_r$, and $R_r=K_r/D$. Thus $R$ is the multiplicity distribution observed by choosing a represented size uniformly in that particular tree. Its limiting probabilities are $\pi_r=\binom{2r-2}{r-1}/(2r4^{r-1})$. Writing $L=\log n$, we prove for every fixed $1\le p<\infty$ that
$$
 L\,d_{\rm TV}(R,\pi)\ \longrightarrow\ \tfrac12 \qquad\text{in }L^p.       \tag{1}
$$
The leading excess probability is on sizes occurring once. The first-order change is zero for sizes occurring twice and negative at every larger fixed multiplicity. We also give a second term for the distance and control the whole realized distribution with any weight $r^\beta$ for $0\le\beta<1/2$. At 22 leaves the **mean** distance from the limiting law is 0.34756834. The asymptotic has no numerical onset bound here. The model and the joint clade-size question come from Aldous and Janson. [Original survey, Open Problem 9](https://arxiv.org/html/2303.02529v3#S4.SS8) · [Fixed-size tree theory](https://arxiv.org/abs/2505.24821)

The previous tree results give qualitative total-variation convergence, an all-order expansion for the ratio of expected counts, and corrections for each fixed realized multiplicity. Equation (1) requires control of the sum of the errors across an increasing number of multiplicities in one tree. Related independent-urn results concern counts of boxes hit by independent draws. The nested clades in this tree share leaves. [Qualitative tree spectrum](./size-spectrum.md) · [Expected spectrum](./diversity-correction.md) · [Fixed realized multiplicities](./multiplicity-ratios.md) · [Gnedin, Hansen and Pitman](https://doi.org/10.1214/07-PS092)

## A bound for all realized multiplicities

Put $\mu=\mathbb E D\asymp\sqrt{nL}$ and $Q_r=\mathbb E K_r/\mu$. Define $\|x\|_\beta=\sum_{r\ge1}r^\beta|x_r|$. For every fixed $0\le\beta<1/2$ and $1\le p<\infty$,
$$
 \big\|\,\|R-Q\|_\beta\,\big\|_{L^p}
 \ \le C_{p,\beta}\left(\frac{L^3}{n}\right)^{(1/2-\beta)/5}.              \tag{2}
$$
This is an upper bound. Its exponent need not be optimal.

**Tail in multiplicity.** Let $U(u)=\sum_{r>u}K_r$ and let $T_{n,b}$ be the number of vertices with more than $b$ descendant leaves. There are at most $b$ represented sizes at most $b$. Each larger size of multiplicity greater than $u$ uses more than $u$ vertices counted by $T_{n,b}$. Thus $U(u)\le b+T_{n,b}/u$. The earlier stopping-line estimate gives $\|T_{n,b}\|_{L^p}\le C_p nH_b/b$ for $1\le b<n$, where $H_b$ is the $b$th harmonic number. Take $b=\lfloor\sqrt{nL/u}\rfloor$ for $1\le u\le n$, with $n$ sufficiently large. For $u>n$ the tail vanishes. Dyadic summation, using that $\beta<1/2$, gives
$$
 \|U(u)\|_{L^p}\le C_p\sqrt{nL/u},\qquad
 \left\|\sum_{r>u}r^\beta K_r\right\|_{L^p}
       \le C_{p,\beta}\sqrt{nL}\,u^{\beta-1/2}.                             \tag{3}
$$
In particular $\|Q\|_\beta=O_\beta(1)$, including the $r=1$ term bounded by $\mu$. [Stopping line and moment estimates](./size-spectrum.md) · [Finite count inequality](./RealizedProfile.lean)

**A signed projection.** Fix integers $J\ge2$ and $M\ge1$. Let $K^{\ge J}_r$ count represented sizes $j\ge J$ of multiplicity $r$. For any deterministic signs $\epsilon_r\in\{-1,1\}$, consider $F=\sum_{r\le M}\epsilon_r K^{\ge J}_r$. For each size $j$ this tests its count with a function bounded in absolute value by one, zero at count zero and above $M$.

Write $\nu_{u,j}$ for the full law of the number of $j$-clades in a component of $u$ leaves, and $\phi_j=H_{j-1}/[\zeta(2)j(j-1)]$. Uniformly over $1\le u\le v\le n$, $v\ge J$,
$$
 \sum_{j=J}^n d_{\rm TV}\big(\nu_{u,j},{\rm Pois}(u\phi_j)\big)
 \le C\{L(1+\log(v/J))+vL^4/J^2\}.                                        \tag{4}
$$
For $j\le u/8$ sum the full marginal comparison $C(uH_j^4/j^3+H_j/j)$, by the compensated Poisson bound and the signed mean estimate. For $j>u/8$ compare with zero occurrences. The tree part sums to at most $\mathbb E T_{u,\lfloor u/8\rfloor}=O(L)$ for $u\ge16$, and is bounded for smaller $u$. The Poisson part sums to $O(L)$ by the harmonic tail of $\phi_j$. This argument holds for variable $J$ and gives the displayed dependence on $v/J$. [Full marginal comparison and mean estimate](./diversity-correction.md) · [Split comparison for multiplicities](./multiplicity-ratios.md)

Expose splits in a fixed traversal adapted to the revealed tree, and track the conditional expectation of $F$. At a split $v=i+k$ and target $j\ne v$, the relevant component law changes to $\nu_{i,j}*\nu_{k,j}$. All other count contributions contract total variation. The two child Poisson proxies convolve to the parent proxy. At $j=v$, the contribution of this root to its own size count is one before and after the split. Thus an increment has absolute value bounded by twice the sum of the three errors in (4), and is zero if $v<J$. This estimate is uniform over all the signs and over $M$.

For $q=2^aJ\le n$, the $L^{p/2}$ norm of the number of contributing vertices with $q\le v<2q$ is at most $C_p nL/q$ for $p\ge2$, by the stopping-line bound at $q-1$. The scalar martingale square-function inequality and the triangle inequality therefore give
$$
 \|F-\mathbb EF\|_{L^p}^2
 \le C_p\sum_{q\le n}\frac{nL}{q}
      [L^2(1+a)^2+q^2L^8/J^4]
 \le C_p[nL^3/J+n^2L^9/J^4].                                                \tag{5}
$$
For a fixed vector $x$, averaging $(\sum_{r\le M}\epsilon_rx_r)^2$ over independent fair signs gives $\sum_{r\le M}x_r^2$. Jensen's inequality for the $p/2$ power and (5) give the same norm bound for the Euclidean length of the centered truncated vector. The signs serve only to prove this deterministic projection identity. [Dyadic variance argument](./diversity-variance.md) · [Martingale inequality](https://doi.org/10.1214/aoms/1177699141) · [Lean projection identity](./RealizedProfile.lean)

**Combining sizes and multiplicities.** For $r\le M$, each of the fewer than $J$ omitted small sizes affects just one coordinate. Restoring those sizes costs at most $2JM^\beta$ in the centered weighted norm. Cauchy–Schwarz bounds the remaining centered contribution through $M$ by $M^{\beta+1/2}$ times its Euclidean length. Apply (3) to the rest and its expectation. It follows that
$$
 \big\|\,\|K-\mathbb EK\|_\beta\,\big\|_{L^p}
 \le C_{p,\beta}\!\left[J M^\beta+
 M^{\beta+1/2}\left(\sqrt{nL^3/J}+nL^{9/2}/J^2\right)
 +\sqrt{nL}\,M^{\beta-1/2}\right].
$$
Use $M=\lfloor(n/L^3)^{1/5}\rfloor$ and $J=\lfloor\sqrt{nL/M}\rfloor$. After division by $\mu$, the first, square-root and last terms are $O(M^{\beta-1/2})$. For the remaining term the ratio to this order is $O(n^{-1/2}L^3M^2)=o(1)$. Rounding both cutoffs changes only absolute factors.

On $D\ge\mu/2$ we have $\|R-Q\|_\beta\le 2\|K-\mathbb EK\|_\beta/\mu+2\|Q\|_\beta|D/\mu-1|$. For each fixed $s\ge2$, the previously proved centered diversity estimate gives $\|D/\mu-1\|_{L^s}=O_s(n^{-1/4}L)$. Markov's inequality with $s$ arbitrarily large bounds $\Pr(D<\mu/2)$ by any prescribed inverse power. There $\|R\|_\beta\le n^\beta$. This proves (2), with $1\le p<2$ following from the bound for $p=2$. [Centered diversity estimates](./diversity-variance.md)

## The full weighted expansion

Let $b$ be the large solution of $b^2=nh/\zeta(2)$, where $h=\log b+\gamma$ and $\gamma$ is Euler's constant. With $t=1/h$ we have $2h=L+O(\log L)$. Let $c_k$ be the vector coefficient of $t^k$ obtained by dividing the mean multiplicity series by the mean diversity series. In particular $c_0=\pi$. For each fixed integer $m\ge0$ and the same $p,\beta$ as above,
$$
 \left\|\,\left\|R-\sum_{k=0}^{m}h^{-k}c_k\right\|_\beta\,\right\|_{L^p}
       = O_{m,p,\beta}(h^{-m-1}).                                            \tag{6}
$$

The earlier formulas (9) and (10) give this expansion for $Q$ in ordinary $\ell^1$. Every coefficient belongs to $\ell^1_\eta$ for $\eta<1/2$, $\eta\ge0$. Indeed before normalization each coefficient integrates Poisson masses of mean $v$ against $v^{-3/2}$ times a polynomial in $\log v$. For $0<\eta<1/2$ the sum of their positive-multiplicity masses weighted by $r^\eta$ is at most $\min(v,v^\eta)$ by $r^\eta\le r$ and Jensen's inequality. At $\eta=0$ use $1-e^{-v}$. These bounds are integrable against that weight at both ends. Dividing the series by its scalar denominator preserves this property.

For $\beta>0$ choose $\beta<\eta<1/2$. The remainder in the unweighted expansion of $Q$ through any fixed order $k$ has bounded $\eta$ norm by the coefficient bounds and (3). Hölder gives $\|x\|_\beta\le\|x\|_0^{1-\beta/\eta}\|x\|_\eta^{\beta/\eta}$. Take $k\ge m$ with $(k+1)(1-\beta/\eta)\ge m+1$, then discard the terms above $m$ in the $\beta$ norm. This proves the deterministic assertion for $Q$. Equation (2) transfers it to $R$. In particular (6) applies simultaneously to every test bounded by $r^\beta$, including the empirical mean of multiplicity to any fixed power below $1/2$. At $\beta=1/2$, $\pi_r\asymp r^{-3/2}$ gives infinite weighted norm, so this probability-vector expansion has a genuine endpoint. [Vector mean series (9), scalar series (10)](./diversity-correction.md) · [Critical power law](./size-spectrum.md)

## Computing the distance to the limiting law

With $\tau_m=\binom{2m}{m}/4^m$ and $S_m=\sum_{j=1}^m1/(2j-1)$, the normalized first coefficient is
$$
 (c_1)_r=\tfrac12\pi_r(1-S_{r-1}),\qquad
 \sum_{r\le m}(c_1)_r=\tfrac12\tau_m S_m.                                   \tag{7}
$$
Here $S_0=0$. The first identity follows from the half-integer digamma recurrence in the mean expansion. For the second take successive differences using $\pi_m=\tau_{m-1}-\tau_m=\tau_m/(2m-1)$. In (7) the only positive entry is $(c_1)_1=1/4$. The doubleton entry vanishes. All entries at $r\ge3$ are negative. The limiting signed mass sums to zero, also seen from $\tau_m S_m\to0$. Equation (6) with $\beta=0$ and $2h/L\to1$ now gives (1). It also gives the cumulative first correction in (7) uniformly over the cutoff $m$.

There is a second-order expression. Put $u=\gamma+2\log2$. The earlier mean coefficients give $(c_2)_1=(1-u)/8$ and $(c_2)_2=1/32$. For completeness the relative linear coefficients of diversity and singleton counts are $u/4$ and $1/2+u/4$. Their relative quadratic coefficients are $-(u^2-4u+\pi^2/2)/32$ and $1/4-(u^2+\pi^2/2)/32$. Series division and $\pi_1=1/2$ give the singleton entry. For doubletons the relative linear coefficients agree and the relative second coefficients differ by $1/4$. [Singleton and doubleton series](./multiplicity-ratios.md)

For a zero-mass difference, total variation is the sum of its positive entries. At $c_1$ the right derivative of this sum in direction $c_2$ is the sum of $(c_2)_r$ over positive entries of $c_1$, plus the positive parts on its zero entries. Termwise differentiation follows by domination by $|(c_2)_r|$. Applying (6) and this derivative,
$$
 d_{\rm TV}(R,\pi)=\frac{1}{4h}
          +\frac{5-4(\gamma+2\log2)}{32h^2}
          +o_{L^p}(h^{-2}).                                                  \tag{8}
$$
The second coefficient is approximately $-0.0891887533$. Equations (7)–(8) imply that the signed excess $R_1+R_2-5/8$ captures the full TV distance through second order in $h^{-1}$. The largest-coordinate fluctuations, the optimal rate in (2), and a limiting law for the centered full-profile distance remain open.

## Exact finite calibration

| Leaves | Distinct histograms | Mean TV to $Q$ | Mean TV to $\pi$ | Mean signed excess at one and two | Mean TV less that excess |
|---:|---:|---:|---:|---:|---:|
| 12 | 29 | 0.211709 | 0.375349 | 0.200220 | 0.175129 |
| 16 | 88 | 0.222623 | 0.360909 | 0.178548 | 0.182361 |
| 20 | 255 | 0.227182 | 0.351391 | 0.162112 | 0.189279 |
| 22 | 396 | 0.227382 | 0.347568 | 0.155420 | 0.192149 |

Distances are computed on each tree and then averaged under the original split law. The differences between these columns illustrate the size of the finite remainders. In particular, the mean TV to $Q$ increases across these four host sizes even though (2) implies eventual convergence to zero. No monotonic rate is claimed.

The primary recurrence adds the full clade-size count vectors of the child trees and the known root occurrence, with integer weights. The independent recurrence enumerated all 1,868,275 unordered topologies at the four hosts, accounting for both child orientations when they differ. Both computations recovered the same exact probability of every multiplicity histogram and all 24 scalar means or second moments. The independent TV calculation includes the exact infinite tail of $\pi$ above the maximum finite multiplicity. It also checks 256 exact coefficient partial sums and recomputes the second coefficient both from certified earlier mean intervals and from a harmonic-number bound for Euler's constant. Lean checks the finite sign-projection identity and the multiplicity counting inequality. The stochastic and asymptotic arguments are written proofs for mathematical review. [Exact results](./results/realized-profile.json) · [Independent checks](./results/realized-profile-verification.json)

~~~sh
python realized_profile.py > profile.json
python verify_realized_profile.py profile.json > profile-verification.json
cmp profile.json results/realized-profile.json
cmp profile-verification.json results/realized-profile-verification.json
lean RealizedProfile.lean
~~~
