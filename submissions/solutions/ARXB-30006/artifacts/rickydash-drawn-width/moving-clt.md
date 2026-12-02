# Gaussian widths at levels that rise with tree size

Let $W_n(h)$ count the drawn edges crossing level $h$ in a critical beta-splitting cladogram with $n$ leaves. The asymptotic mean profile is $w_h$, and $\sigma_{n,h}^2=\operatorname{Var}W_n(h)$. Write $\alpha=1/\sqrt{C_{\rm ht}}$, where $C_{\rm ht}$ is the leading constant in the squared-logarithmic tree height. Natural logarithms are used throughout. [Drawing convention and Open Problem 15](https://arxiv.org/html/2303.02529v3#S6.SS1) · [Height theorem](https://arxiv.org/abs/2609.14329)

**Theorem.** For any deterministic integer levels $h=h_n\to\infty$ with $\limsup\alpha\sqrt h/\log n<1$,

$$
\frac{W_n(h)-n w_h}{\sigma_{n,h}}\ \Longrightarrow\ N(0,1).
$$

In particular, with $\Phi$ the standard normal distribution function and any fixed $0<q<1$,

$$
\sup_{1\le h\le q^2 C_{\rm ht}\log^2 n}\ \sup_{x\in\mathbb R}
\left|\mathbb P\left(\frac{W_n(h)-n w_h}{\sigma_{n,h}}\le x\right)-\Phi(x)\right|
\longrightarrow0 .
$$

The variances in these ranges are positive for all sufficiently large $n$. On each interval $0<q_0\le\alpha\sqrt h/\log n\le q_1<1$ the last distributional error is $O_{q_0,q_1}(n^{-c})$ for some $c>0$. These are marginal normal approximations, uniform in the chosen level. Dependence between widths at different rising levels requires a separate argument.

A fixed-height central limit theorem, including one for the entire profile divided by $\sqrt n$, does not determine this law. Here $\sigma_{n,h}^2/n=\exp[-\alpha\sqrt h+o(\sqrt h)]$ tends to zero. The proof works on the smaller fluctuation scale by keeping the clade sizes that supply the variance. [Full-profile result](./fluctuations.md) · [Two-sided growing-level variance bounds](./moving-width.md) · [Svihla's fixed-boundary central limit theorem](https://arxiv.org/html/2611.00347v1#Thmtheorem6)

## 1. Localization in clade size

Write $s=\sqrt h$, $\sigma=\sigma_{n,h}$ and $L_j=1+\log(j+1)$. Fix $\delta\in(0,\alpha/4)$ small enough that $\limsup(\alpha+10\delta)s/\log n<1$. Let $l$ and $m$ be powers of two obtained by rounding $e^{(\alpha-\delta)s}$ down and $e^{(\alpha+\delta)s}$ up. Both cutoffs tend to infinity and $m<n$ eventually. Let $F_n$ count internal clades with more than $l$ and at most $m$ leaves whose height exceeds $h$. Throughout the proof of a single row, $h,l,m$ are held fixed across all its subtree sizes.

The two-sided variance estimate gives $\sigma^2=n\exp[-\alpha s+o(s)]$ and $\sigma\to\infty$. The square of the sum of standard deviations of dyadic ranges above $m$, divided by $n$, is $O(L_m^4/m)$. For the ranges below or at $l$, choose $a\in(\alpha-\delta,\alpha)$ sufficiently close to $\alpha$. Equations (1) and (2) of the growing-level proof bound their summed standard deviations divided by $\sqrt n$ by

$$
C_a L_l^2 e^{-\theta_* a s/4}\,l^{\theta_*/4-1/2}.
$$

The dyadic series converges towards its largest term since $\theta_*>2$. The square has exponential decay rate at least $\theta_* a/2-(\theta_*/2-1)(\alpha-\delta)$ in $s$. This exceeds $\alpha$ when $a$ is close enough to $\alpha$. The root indicator has variance at most one. Applying the triangle inequality to these centered terms gives

$$
\|(W_n(h)-\mathbb E W_n(h))-(F_n-\mathbb E F_n)\|_2=o(\sigma),
\qquad
\operatorname{Var}(F_n)/\sigma^2\to1. \tag{1}
$$

The variance gaps in the clade-size bounds are strict. On an interval $q_0\le\alpha s/\log n\le q_1$ as in the theorem, the squared norm in (1) divided by $\sigma^2$ is $O(n^{-c_1})$ for some $c_1>0$. Indeed $s$ is comparable to $\log n$, the lower variance bound holds uniformly for $n\ge3k_h$ with $\log k_h/s\to\alpha$, and $n/\exp(\alpha s)$ grows polynomially. [Growing-level proof, §§1–2](./moving-width.md)

## 2. The random partition and its conditional mean

Stop each branch at its first subtree of at most $m$ leaves. Write $\mathcal B$ for the exposed skeleton and its boundary sizes. Conditional on $\mathcal B$, the block shapes are independent with laws $T_j$ at their indicated sizes $j$. The entire count $F_n$ is the sum of the corresponding block counts.

We use two estimates for functions of this partition. For a set of deterministic boundary weights $g_1,\ldots,g_m$ with $g_1=0$ and $|g_j|\le G$, write $R_n(g)$ for their sum over boundary blocks. Then

$$
\operatorname{Var}R_n(g)\le C n G^2 L_m^3/m. \tag{2}
$$

On every internal vertex of size $j\le m$ with children of sizes $i,j-i$, put the toll $g_j-g_i-g_{j-i}$. It has absolute value at most $3G$. Summing inside each boundary block telescopes to its weight. Thus $r_j=\mathbb E R_j(g)=j\mu+O(G L_j)$ by the uniform mean bound for bounded expected clade tolls. All implicit constants are independent of the cutoff and of the weights. Above the boundary, variance recursion adds the local quantity $\operatorname{Var}_{I\sim q(k,\cdot)}(r_I+r_{k-I})\le C G^2 L_k^2$ at each size-$k$ split. The boundary weights themselves have zero variance conditional on a single boundary size. Summing these terms and using $\mathbb E\sum_{v:\,|v|>m} L_{|v|}^2\le C n L_m^3/m$ gives (2). [Bounded-toll mean and dyadic visit estimates](./fluctuations.md)

For $M_n=\mathbb E(F_n\mid\mathcal B)$ one gets the stronger bound

$$
\operatorname{Var}M_n\le C n L_m^3/m=o(\sigma^2). \tag{3}
$$

Indeed its mean at every starting size $j$ is $\mathbb E F_j$. This is the expected sum of the original tall-clade indicator tolls bounded by one, so the means are $j\mu_F+O(L_j)$ uniformly. Apply the same split variance recursion above $m$ with this estimate and deterministic block means at the boundary. This argument avoids paying for the maximum possible count inside a block.

## 3. Conditional variance and large block fluctuations

For $j\le m$ write $g_j=\operatorname{Var}F_j$, and set $V_n=\operatorname{Var}(F_n\mid\mathcal B)=R_n(g)$. Equations (1), (3) and total variance give $\mathbb E V_n/\sigma^2\to1$. We must also control how this variance varies between skeletons.

For every tree of $j$ leaves and height $D_j$, the sum of its internal clade sizes is the sum of its leaf depths, bounded by $jD_j$. Thus $F_j\le (j/l)D_j$ and it is zero for $j\le l$. The fourth-moment bound $\mathbb E D_j^4\le C L_j^8$ follows directly from the tagged-leaf tail bound. Hence $0\le g_j\le G=C(m/l)^2 L_m^4$ for $j\le m$. The deterministic counting bound is formalized for every finite tree. [Height moment bound](./fluctuations.md) · [Lean proof, theorem count_large_clades](./Width.lean)

Applying (2) and using the definitions of $m,l$ yields

$$
\frac{\operatorname{Var}V_n}{\sigma^4}
\le \frac{C n G^2 L_m^3}{m\sigma^4}
\le n^{-1}\exp[(\alpha+7\delta)s+o(s)]\longrightarrow0 . \tag{4}
$$

If $X_B$ is the centered count in block $B$, then conditional on $\mathcal B$ its fourth absolute moment is at most $C(m/l)^4 L_m^8$. At most $n/l$ blocks contain more than $l$ leaves. Uniformly for all skeletons,

$$
B_{4,n}:=\sum_B\mathbb E(|X_B|^4\mid\mathcal B)/\sigma^4
\le \frac{C(n/l)(m/l)^4 L_m^8}{\sigma^4}
\le n^{-1}\exp[(\alpha+9\delta)s+o(s)]\longrightarrow0 . \tag{5}
$$

The margins in the choice of $\delta$ imply polynomial decay in $n$ in (4) and (5). On a fixed interval $[q_0,q_1]$ the error from (3), divided by $\sigma^2$, also decays polynomially. The variance comparison in (1) follows from the triangle inequality for norms, so $|\mathbb E V_n/\sigma^2-1|$ likewise decays polynomially on that interval.

## 4. Normal approximation

For a three-times continuously differentiable bounded test function, replace the independent centered block contributions $X_B/\sigma$ one at a time by independent centered normals of the same conditional variance. In a second-order Taylor expansion about the sum of all other terms the first two moments cancel. The total error is at most
$C\|f'''\|_\infty (V_n/\sigma^2)^{1/2} B_{4,n}^{1/2}$, by Cauchy–Schwarz on the third absolute moments. The normal variables' third moments obey the same bound. The resulting sum is normal with variance $V_n/\sigma^2$.

On the event $|V_n/\sigma^2-1|\le1/2$, sandwich each half-line indicator between smooth cutoffs transitioning over distance $t$ with third derivative bounded by $C/t^3$. Such cutoffs follow by integrating a rescaled smooth density supported on $[0,1]$. The normal mass in a transition interval is $O(t)$ uniformly here, and changing its variance to one changes its distribution function by $O(|V_n/\sigma^2-1|)$ uniformly in the argument. On the complementary event use the bound one. Equations (4)–(5) then give a standard normal limit for $(F_n-M_n)/\sigma$, by first taking $n\to\infty$ and then $t\downarrow0$. Adding back the centered skeleton mean and the discarded centered sizes preserves the limit by (1) and (3). Finally $|\mathbb E W_n(h)-n w_h|\le C L_n=o(\sigma)$ because $\limsup\alpha s/\log n<1$.

For the polynomial assertion one can take $t=n^{-\epsilon}$ for a sufficiently small fixed $\epsilon>0$. Equations (1), (3)–(5) and the bound on the mean show that the variance errors, fourth-moment sum, and squared relative $L^2$ norm of the discarded terms are $O(n^{-c_2})$ uniformly over the given interval for some $c_2>0$. Chebyshev's inequality bounds the probability that a discarded term exceeds $t\sigma$ by its relative second moment divided by $t^2$. Shifting the argument of the normal distribution function by $t$ costs $O(t)$. Choosing $\epsilon$ small compared with $c_2$ proves the claim. This proof gives existence of a positive exponent, with no assertion of optimality.

For uniform convergence through all positive levels $h\le q^2 C_{\rm ht}\log^2 n$, argue along an arbitrary sequence of levels. Every subsequence has a further subsequence either tending to infinity, covered above, or constant. On a constant positive level the fixed-height joint central limit theorem and convergence to positive variance per leaf apply. Weak convergence to the continuous normal law gives uniform convergence of distribution functions in both cases. This sequential criterion proves the second display, including eventual positivity of the variances. Level zero has deterministic width $n$.

## Reproduction and questions left open

Run the following in this directory.

~~~sh
python check_moving_clt.py | cmp - moving-clt-checks.json
~~~

The script groups all finite tree shapes by their actual boundary skeleton. In each group it compares the first, second and fourth centered block-sum calculations with conditional enumeration. It also checks the total-variance decomposition and separately evaluates the variance of the conditional variance by deterministic boundary recursion. The Lean kernel checks the all-tree counting inequality used to bound the fourth moments. The limiting normal approximation has a written probability proof. Subsequent arguments give independence at separated positive height fractions and a covariance-matched joint approximation for all subcritical sequences bounded away from the critical height. The critical window at $\alpha\sqrt h/\log n\to1$, the limiting correlations at nearby rising levels and sharp error constants remain open. [Influence bound](./joint-levels.md) · [General joint approximation](./nearby-levels.md)
