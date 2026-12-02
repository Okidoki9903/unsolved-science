# Where the Graybill–Deal estimator loses the most precision

[STAT-10002](https://unsolvedscience.org/problems/#STAT-10002) asks about admissibility of the Graybill–Deal estimator for a common normal mean. This contribution solves a finite-sample benchmark for that problem. It gives the exact worst-case squared-error risk relative to the minimum-variance combination that knows the two population variances, for every equal sample size. Equal variances are the worst case starting at seven observations per population. With four, five or six observations per population, the worst case occurs at a pair of unequal reciprocal variance ratios.

| Observations per population | Smallest variance ratio at the maximum | Largest risk divided by known-variance risk |
| --- | --- | --- |
| 2 | Limit as the ratio tends to zero | Unbounded |
| 3 | Limit as the ratio tends to zero | 2 (supremum) |
| 4 | $7-4\sqrt{3}$, about 0.07180 | $4/3$ |
| 5 | 0.18013158792576784413… | 1.21809782606825132061… |
| 6 | $(8-\sqrt{15})/(8+\sqrt{15})$, about 0.34760 | $2368/2025$ |
| $n\ge 7$ | 1 | $1+1/n$ |

## Exact normalized risk

Let $a=\sigma_1^2/n_1$, $b=\sigma_2^2/n_2$, $t=a/b$, $V_i=S_i^2/\sigma_i^2$, and $R=V_1/V_2$. The two independent normal sample means are independent of the variance estimates, with $\nu_i V_i\sim\chi^2_{\nu_i}$ and $\nu_i=n_i-1$. The Graybill–Deal weight on the first mean is $w=1/(1+tR)$. The optimal fixed weight for known variances is $w_*=1/(1+t)$, and its variance is $ab/(a+b)$. The conditional risk difference is $(a+b)(w-w_*)^2$ by completing the square in $aw^2+b(1-w)^2$. The excess risk divided by the known-variance risk is therefore

$$
F(t)=t\,\mathbb E\!\left[\frac{(R-1)^2}{(1+tR)^2}\right].
$$

The original squared-error risk is finite for every positive pair of population variances and all $n_1,n_2\ge2$, since $0\le w\le1$ implies $aw^2+b(1-w)^2\le\max(a,b)$. It is the **ratio** that can be unbounded over the parameter space. This corrects the finite-risk sample-size qualification in the existing [catalog audit](https://github.com/Okidoki9903/unsolved-science/pull/418).

The basic variance decomposition is standard. Duanmu, Roy and Schrittesser use the same completion of the square in Section 5.1, citing Sinha and Mouqadem, and give a separate restricted admissibility result in Corollary 5.3. Nair and Sathe, Shah and Joshi study the variance and its bounds. Here the objective is the global maximum of the risk ratio over the unknown variance ratio. [Graybill and Deal](https://doi.org/10.2307/2527652) · [Duanmu et al.](https://arxiv.org/abs/2112.14257) · [Nair](https://projecteuclid.org/euclid.aos/1176344904) · [Sathe et al.](https://doi.org/10.1177/0008068319820305)

## Proof of the maximum for equal sample sizes

Let $\nu=n-1$ and $X=(R-1)/(R+1)$. The equal-shape gamma ratio gives $(X+1)/2\sim\operatorname{Beta}(\nu/2,\nu/2)$. We use $z=(1-t)/(1+t)$ and $y=z^2$, so reciprocal $t$ map to the same $y$. The risk excess expressed as a function of $y$ is

$$
G_\nu(y)=(1-y)\,\mathbb E\!\left[\frac{X^2}{(1-zX)^2}\right]
=(1-y)\sum_{k\ge0}(2k+1)M_{k+1}y^k,
\qquad M_k=\mathbb E[X^{2k}].
$$

The expansions and their derivatives converge uniformly on compact subsets of $0\le y<1$. Symmetry removes the odd powers of $z$. Since $X^2\sim\operatorname{Beta}(1/2,\nu/2)$, its moments satisfy $M_0=1$ and $M_{k+1}/M_k=(2k+1)/(2k+\nu+1)$. Consequently the constant is $1/(\nu+1)$ and the coefficient of $y^k$ for $k\ge1$ is

$$
c_k=(2k+1)M_{k+1}-(2k-1)M_k
=M_k\frac{(4-2\nu)k+\nu+2}{2k+\nu+1}.
$$

- For $\nu\ge6$, every $c_k\le0$ and some are strictly negative. The maximum is at $y=0$, which means $t=1$.
- For $\nu=3,4,5$, the $c_k$ start positive and then turn negative once. If $K$ is the last positive index, divide $G_\nu'(y)$ by $y^{K-1}$. The positive terms then have nonpositive powers, and the negative terms have positive powers. The resulting function is strictly decreasing on $(0,1)$. The initial derivative is positive. Also $F(t)\to0$ as $t\downarrow0$ by dominated convergence, since $t(R-1)^2/(1+tR)^2\le(R-1)^2/(4R)$ and both $\mathbb E[R]$ and $\mathbb E[1/R]$ are finite. Thus the derivative turns negative and has just one zero in $0<y<1$. This zero gives two reciprocal risk-maximizing variance ratios.
- For $\nu=2$, every $c_k>0$. The limit of $F$ at $t\downarrow0$ is 1. In this case $R$ has density $(1+r)^{-2}$, and the substitution $u=tr$ gives
  $F(t)=\int_0^\infty (u-t)^2/[(u+t)^2(1+u)^2]\,du\to1$.
- For $\nu=1$, the closed form below diverges as $y\uparrow1$.

For the closed forms, let $s=\sqrt{1-y}$ and $A_\nu(y)=\mathbb E[(1-yX^2)^{-1}]$. Symmetrization gives $G_\nu=(1-y)[2A_\nu'-(A_\nu-1)/y]$, using continuity at $y=0$. The arcsine case gives $A_1=1/s$ from the substitution $X=\sin(\theta)$ and then $u=\tan(\theta)$. The densities for $\nu=3,5$ are successive reweightings by $1-X^2$, with normalizing multipliers 2 and $4/3$. Hence $A_3=2/(1+s)$ and $A_5=4(1+2s)/[3(1+s)^2]$. Substitution yields

$$
G_1=\frac{1}{s}-\frac{s}{1+s},\qquad
G_3=\frac{s(2-s)}{(1+s)^2},\qquad
G_5=\frac{s^2(7-3s)}{3(1+s)^3}.
$$

Differentiating the last two expressions with respect to $s$ gives maxima at $s=1/2$ and $s=7/8$, respectively. For $n=5$ the executable brackets the unique zero of $G_4'$ using rational endpoints. It bounds the 100th-degree remainder by applying $|c_k|\le4k$ to the geometric series and its derivatives. The risk-ratio interval is $(1.21809782606825132060,1.21809782606825132063)$.

## One-sided limit with unequal sample sizes

The finite-sample identity also gives the boundary when the first mean becomes much more precise than the second. Define $\alpha_i=(n_i-1)/2$. For $0<\alpha_2<2$,

$$
\lim_{t\downarrow0}\frac{F(t)}{t^{\alpha_2-1}}
=\alpha_2^{\alpha_2}\,\Gamma(2-\alpha_2)\,\mathbb E[V_1^{\alpha_2}].
$$

To see this, transform the gamma density of $V_2$ conditional on $V_1$ to the density of $R$. It is $C r^{-\alpha_2-1}\mathbb E[V_1^{\alpha_2}\exp(-\alpha_2 V_1/r)]$ at $r>0$, with $C=\alpha_2^{\alpha_2}/\Gamma(\alpha_2)$. In the part with $r\ge1$, substitute $u=tr$. After division by $t^{\alpha_2-1}$, the integrand is bounded by $C\mathbb E[V_1^{\alpha_2}] u^{1-\alpha_2}/(1+u)^2$. The integral of this kernel is $\Gamma(2-\alpha_2)\Gamma(\alpha_2)$. The contribution from $r<1$ is at most $t$ before rescaling and vanishes afterward. For $\alpha_2>1$, convergence $F(t)\to0$ also follows by bounding the $r\ge1$ integrand by $r/4$, which has finite expectation.

Thus at $t\downarrow0$ the excess ratio diverges if $n_2=2$, tends to 1 if $n_2=3$, and tends to zero if $n_2\ge4$. Interchanging the two populations gives the other boundary. The interior maximum for general unequal sample sizes and the unrestricted admissibility question remain outside this benchmark.

## Verification

```sh
python3 verify.py > actual.json
cmp results.json actual.json
```

The verifier uses exact fractions for the conditional-risk identity, moment recurrence, closed-form controls, and the $n=5$ enclosure. It also independently integrates the original conditional variance with Simpson quadrature for 70 parameter pairs. The all-$n$ claim follows from the proof above.
