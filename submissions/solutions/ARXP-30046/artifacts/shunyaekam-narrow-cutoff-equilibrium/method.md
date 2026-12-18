# Non-Gaussian equilibrium fluctuations at narrow exchange cutoffs

In the common-draw convention of §V.B, the paired fractions are $U=s+dZ$, $V=s-dZ$, where $s=(a+b)/2$, $d=b-a$, and $Z$ is uniform on $[-1/2,1/2]$. Fix $0<s<1$ and take $0<d\le2\min(s,1-s)$. Normalize mean wealth to one. The mean-field kinetic update of a tagged holding is $X'=(1-U)X_1+VX_2$, with independent copies $X_i$ independent of the draw. The prior board contribution derived the exact moment-matched gamma shape and classified when the stationary law is exactly gamma. Here we obtain the nontrivial narrow-cutoff limit on the scale of the stationary standard deviation. [Source §V.B](https://arxiv.org/pdf/physics/0611245v3) · [Prior accepted contribution](https://github.com/Okidoki9903/unsolved-science/pull/2027)

## Limit and rate

Write a stationary holding as $X_d=1+dY_d$. The centered transform on laws is
$$
Y'=(1-s-dZ)Y_1+(s-dZ)Y_2-2Z.
$$
Put $\lambda_d=[(1-s)^2+s^2+d^2/6]^{1/2}<1$. Couple input differences using independent copies of an optimal coupling of centered input laws, and use the same $Z$ on both sides. The cross term in the second moment vanishes. The transform contracts $W_2$ by at most $\lambda_d$, so there is a unique centered finite-variance stationary law $\nu_d$ for each $d$, including the centered transform at $d=0$. For $d>0$ the uncentered transform maps nonnegative mean-one inputs to nonnegative inputs. Starting from one and using closedness under $W_2$ proves that $\nu_d$ is a rescaled wealth equilibrium.

The variance identity is $\operatorname{Var}(Y_d)=\lambda_d^2\operatorname{Var}(Y_d)+1/3$ because the additive noise has zero cross term against centered inputs. It reproduces the prior exact moment fit $1/\operatorname{Var}(X_d)=6s(1-s)/d^2-1/2$.

Couple the two adjacent transforms at the same centered input law $\nu_0$ and the same $Z$. The resulting random difference is $-dZ(Y_1+Y_2)$, with squared norm $d^2\operatorname{Var}(Y_0)/6$. Thus
$$
W_2(\nu_d,\nu_0)
\le\frac{d\,\sqrt{\operatorname{Var}(Y_0)/6}}{1-\lambda_d},
\qquad \operatorname{Var}(Y_0)=\frac{1}{6s(1-s)}.
$$
The denominator stays positive at fixed $s$ as $d\downarrow0$. In particular, the original equilibrium converges to consensus and its fluctuations converge at order $d$ on the rescaled axis.

## Exact shape of the limiting fluctuations

With $\alpha=1-s$, $\beta=s$, index a binary tree by finite words in two letters. Multiply the factors $\alpha$ and $\beta$ along a path to obtain a weight $w_u$ at its vertex $u$, with root weight 1. Then $Y_0$ is the $L^2$ limit of $-\sum_u 2w_u Z_u$ with independent uniform draws. At depth $k$, squared weights sum to $(\alpha^2+\beta^2)^k$, implying $L^2$ convergence, and splitting the tree at the root verifies the stationary transform. The fourth moment also converges. For independent centered bounded variables the fourth moment of the tail is bounded by a constant times the square of the sum of squared tail weights.

The fourth cumulant of $-2Z$ is $1/5-3(1/3)^2=-2/15$. Additivity of cumulants across independent branches yields
$$
\kappa_4(Y_0)=-\frac{2}{15[1-(1-s)^4-s^4]}.
$$
The excess kurtosis is strictly negative for every interior midpoint. At $s=1/2$, the limiting variance is $2/3$, the fourth moment is $124/105$, and the excess kurtosis is $-12/35$. Its characteristic function at this midpoint is $\prod_{k\ge0}[\operatorname{sinc}(t/2^k)]^{2^k}$, using $\operatorname{sinc}(x)=\sin(x)/x$ and continuity at zero.

The fourth moments also converge at order $d$ for fixed $s$. Use independent copies $D_1,D_2$ of a centered coupling difference and write $A=1-s-dZ$, $B=s-dZ$. Conditional on $Z$, the odd mixed terms vanish and $(\mathbb E D_1^2)^2\le\mathbb E D_1^4$. Consequently
$$
\mathbb E(AD_1+BD_2)^4\le \mathbb E[A^4+6A^2B^2+B^4]\,\mathbb E D_1^4.
$$
At $d=0$ this factor equals $1-4\alpha\beta(\alpha^2+\beta^2)<1$, since $\alpha+\beta=1$. It stays below 1 for all sufficiently small $d$ by continuity. The transform takes centered laws with a finite fourth moment to laws in the same complete $W_4$ space. Banach's theorem gives a centered fixed point in that space, and its $W_2$ uniqueness identifies it as $\nu_d$. The same fixed-point comparison as for $W_2$ gives $W_4(\nu_d,\nu_0)=O(d)$ because $Z(Y_1+Y_2)$ has finite fourth moment at $\nu_0$. The reverse triangle inequality for $L^4$ norms then gives convergence of fourth moments, and the explicit variance gives convergence of standardized kurtosis, both at that rate.

The moment-matched gamma distribution behaves differently on this scale. Its shape tends to infinity as $d^{-2}$, and its standardized characteristic function converges to that of the standard normal, by expanding $-\log(1-it/\sqrt{k})$ at shape $k\to\infty$. The actual standardized distribution converges to the standardized $Y_0$ by the $W_2$ bound and the variance identity. Hence any agreement between the two unscaled laws as they approach consensus does not extend to their leading fluctuation distributions.

## Validation

The standard-library checker computes exact moments directly by expanding the three-term fixed-point transform and integrating polynomials of the uniform draw. It verifies the limiting second and fourth cumulants and the earlier finite-width variance formula at four midpoints, with no simulation.

~~~bash
python3.12 submissions/solutions/ARXP-30046/artifacts/shunyaekam-narrow-cutoff-equilibrium/check_moments.py
~~~
