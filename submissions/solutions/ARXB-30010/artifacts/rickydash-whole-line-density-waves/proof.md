# Whole-line waves in a scalar model of animal movement

Wang and Salmaniw’s Open Problem 49 asks whether the three detection kernels in their equation (2.9) admit travelling waves, and what determines their speed. This analysis uses one space dimension, an infinite habitat, positive diffusion $d$, perception range $R>0$, advection coefficient $\gamma\in\mathbb R$, and the published equation without growth or death. A wave is a bounded nonnegative classical profile $u(x,t)=w(x-ct)$. Results on the whole line below concern profiles with finite limits at both ends. A separate construction covers periodic profiles. [Wang and Salmaniw, §4.5](https://arxiv.org/abs/2201.09150v3)

Write $v=K*w$. Equation (2.9) is $u_t=(d u_x-\gamma u(K*u)_x)_x$. The three detection functions are the uniform density on $[-R,R]$, a centered normal density with variance $R^2$, and the exponential density $e^{-|x|/R}/(2R)$. In the convention used here, positive $\gamma$ means attraction to higher perceived population density.

## 1. A flux identity on the line

Let $a=w(-\infty)$ and $b=w(+\infty)$. Each kernel has a finite signed distributional derivative $\nu=DK$ which is odd, has total mass zero, finite absolute first moment, and $\int z\,d\nu(z)=-1$. The last identity follows by integration by parts with $\int K=1$ and vanishing boundary term. For the uniform kernel it follows directly from $(\delta_{-R}-\delta_R)/(2R)$. Convolution gives $v'=\nu*w$, $v(\pm\infty)=a,b$ respectively and $v'(\pm\infty)=0$, by dominated convergence. Integrate the travelling-wave equation once to obtain

$$d w'-\gamma wv'=C-cw. \tag{1}$$

The right side and $wv'$ have limits, so $w'$ has limits. A finite limit of $w$ forces the corresponding derivative limit to be zero. Hence $C=ca=cb$.

One more boundary term contains the information on fronts. Set $I_L=\int_{-L}^L wv'\,dx$ and $F_z(x)=w(x)w(x-z)$. Changing $z$ to $-z$, using oddness and then translating the interval yields

$$2I_L=\int \left(\int_{-L}^{L} F_z(x)\,dx-\int_{-L+z}^{L+z} F_z(x)\,dx\right)d\nu(z).$$

For fixed $z$, the difference tends to $z(a^2-b^2)$ because the two end intervals have signed length $z$. Its absolute value is at most $2|z|\|w\|_\infty^2$. Dominated convergence against the variation measure gives the identity

$$\lim_{L\to\infty} I_L=(b^2-a^2)/2. \tag{2}$$

This proof allows profiles of infinite total variation.

**Distinct endpoint densities are impossible.** If $a\ne b$, then $C=c=0$. Equation (1) gives a constant $w\exp(-\gamma v/d)$, positive for every nontrivial nonnegative profile. Bounded $v$ then forces both endpoints positive. Reflect the profile to arrange $b>a$. Comparing the integrating factor at both ends and independently integrating (1) using (2) gives

$$b=a\exp(\gamma(b-a)/d),\qquad d(b-a)=\tfrac12\gamma(b^2-a^2). \tag{3}$$

Set $t=2(b-a)/(a+b)>0$. The second relation says $t=\gamma(b-a)/d$ and the first gives $b=a e^t$. Substitution would give $(t-2)e^t+t+2=0$. This expression and its first derivative vanish at zero, and its second derivative is $t e^t>0$ for $t>0$. The contradiction is formalized in the companion Lean file.

**Equal positive endpoints imply zero speed for every nonconstant profile.** Let $a=b>0$. If $w$ touches zero it has derivative zero at that minimum. Equation (1) then gives $C=ca=0$, and the stationary integrating factor forces $w$ to vanish identically, contradicting its background. Thus $w>0$ and, by its two limits, it is bounded away from zero. Multiply (1) by $1-a/w$ and integrate over $[-L,L]$. The diffusion contribution is the endpoint difference of $d(w-a\log w)$, which tends to zero. The interaction term is proportional to $I_L-a(v(L)-v(-L))$, which tends to zero by (2). Thus $c\int_{-L}^L(w-a)^2/w\,dx\to0$. For $c\ne0$ the nonnegative integrand must vanish on every finite interval. This result requires only the two limits.

**Zero background forces the zero profile.** If $a=b=0$ then (1) gives $w=A\exp((\gamma v-cx)/d)$. Bounded $v$ excludes a nonzero $A$ for a solution tending to zero at both ends. Together these facts classify the possible speed and endpoints for all three kernels.

The singular zero-range limit also has only constant classical profiles with finite endpoints. With $K=\delta_0$ set $A(w)=dw-\gamma w^2/2$. Then $(A(w))'=C-cw$ and the limits give $C=ca=cb$ as above. For distinct endpoints, $c=0$ and a continuous function taking values in a single level set of this nonconstant polynomial is constant. For equal endpoints, a nonconstant profile has an interior extremum differing from its background. There $(A(w))'=0$ also forces $c=0$, giving the same conclusion.

## 2. A standing pulse for all three perception rules

Let $a>0$ be the background, $\lambda=\gamma a/d$, $\delta=1-\lambda$, and $\ell^2=\frac12\int x^2 K(x)\,dx$. For each of the three kernels and all sufficiently small positive $\delta$, there is an even nonconstant profile on the whole line with $w(x)>a$ and $w(\pm\infty)=a$. Its scaled excess $H$ has the expansion

$$w(x)=a[1+\delta H(y)],\quad y=\sqrt\delta\,x/\ell,\qquad H(y)=Q(y)+O_{H^3}(\delta),\quad Q(y)=3\,\mathrm{sech}^2(y/2). \tag{4}$$

Here $\ell=R/\sqrt6$, $R/\sqrt2$, and $R$ for the uniform, Gaussian, and exponential kernels respectively. The height above background is $3a\delta+O(a\delta^2)$ and the full width at half the excess height is $[4\operatorname{arcosh}(\sqrt2)+O(\delta)]\ell/\sqrt\delta$. The fixed-point argument below uses the continuum-limit method developed by Friesecke and Pego in a different wave equation. [Friesecke and Pego](https://doi.org/10.1088/0951-7715/12/6/311)

**Proof.** By (1), a positive standing profile on background $a$ satisfies $\log(w/a)=\lambda K*(w/a-1)$. In the scaled variable write $K_\delta$ for the probability convolution operator with Fourier symbol $\widehat K(\sqrt\delta\,\xi/\ell)$. Define on $X=H^3_{\rm even}(\mathbb R)$

$$B_\delta=\delta[I-(1-\delta)K_\delta]^{-1},\qquad
 N_\delta(H)=[\delta H-\log(1+\delta H)]/\delta^2.$$

The profile equation is exactly $H=B_\delta N_\delta(H)$. Take $B_0=(1-\partial_y^2)^{-1}$ and $N_0(H)=H^2/2$. We have $\|B_\delta-B_0\|_{X\to X}=O(\delta)$. To see this, put $z=\sqrt\delta\,\xi/\ell$. For $|z|$ small, evenness and the fourth moment give $\widehat K(z)=1-\ell^2z^2+O(z^4)$. Thus the reciprocal symbol of $B_\delta$ differs from $1+\xi^2$ by at most $C\delta(\xi^2+\xi^4)$ and is bounded below by $1+c_0\xi^2$ uniformly for $0<\delta<1/2$ after shrinking the fixed small-frequency interval. Taking reciprocals gives the stated uniform $O(\delta)$ difference there. For $|z|$ outside the interval, the supremum of $\widehat K(z)$ is strictly less than 1. This follows from positivity of the density on an interval, continuity of its transform, and its decay at infinity. Both inverse symbols are then $O(\delta)$. The Fourier multiplier bound on $H^3$ follows. The algebra property of $H^3$ and the power series for the logarithm show $N_\delta\to N_0$ with $O(\delta)$ error in value and first derivative on a fixed bounded neighborhood of $Q$.

Direct differentiation gives $Q-Q''=Q^2/2$. The derivative of $H-B_0N_0(H)$ at $Q$ is $T=I-B_0 M_Q$, where $M_Q$ is multiplication by $Q$. The second term is compact on $X$. Smooth decay of $Q$ and local Rellich compactness make $M_Q:H^3\to H^2$ compact, and $B_0:H^2\to H^4$ is bounded. To show the kernel of $T$ is zero, let $T\eta=0$. Then $-\eta''+(1-Q)\eta=0$. Another solution is the odd function $Q'$. The Wronskian vanishes at infinity since these functions and their derivatives tend to zero, so it vanishes on the positive half-line. There $Q'$ is nonzero, hence $\eta=kQ'$. Evenness gives $\eta'(0)=0$, and $Q''(0)=-3/2$ forces $k=0$. Fredholm index zero now gives bounded invertibility.

For small fixed $\delta>0$, the map $H\mapsto H-T^{-1}(H-B_\delta N_\delta(H))$ is a contraction on a small fixed closed ball about $Q$. Indeed its derivative is bounded by $1/2$ after first shrinking the ball about $Q$ and then $\delta$, and its value at $Q$ differs from $Q$ by $O(\delta)$. It maps the ball into itself. Its unique fixed point there satisfies (4) and tends to zero in the scaled tails by Sobolev embedding. Positivity follows from $N_\delta(H)\ge0$ and $B_\delta=\delta\sum_{j\ge0}(1-\delta)^jK_\delta^j$. The source is positive on an open set since $H$ is close to $Q$. Convolution reaches every finite position in some number of steps for all three kernels. Thus $H>0$ throughout. The logarithm is defined throughout the ball for sufficiently small $\delta$. The embedding $H^3\hookrightarrow C^2$ gives a classical stationary profile and convergence of the derivatives. Strict curvature near the peak of $Q$, the isolated maximum, and its nonzero slope at the half-height crossing justify the stated peak and width. Uniqueness here is local in scaled even profiles centered at the peak.

**The first shape correction depends on the fourth moment.** Put $q=\int x^4K(x)\,dx/(24\ell^4)$, equal to $3/10$, $1/2$, and $1$ respectively. For the three kernels,

$$H=Q+\delta V+O_{H^3}(\delta^2),\qquad
 V=\tfrac{1-q}{2}\,y Q'+(3-7q/2)Q+(-1/2+5q/4)Q^2. \tag{5}$$

In particular $w(0)/a=1+3\delta+(9/2+3q/4)\delta^2+O(\delta^3)$. For a smooth rapidly decaying test function the finite sixth moment gives
$B_\delta^{-1}=1-\partial_y^2+\delta(\partial_y^2-q\partial_y^4)+O(\delta^2)$ when applied to that function in $H^3$. This follows by Taylor expansion of the translated function in $H^3$, with sixth-derivative remainder. Also $N_\delta(H)=H^2/2-\delta H^3/3+O(\delta^2)$. Matching terms requires $(-\partial_y^2+1-Q)V=-Q''+qQ''''-Q^3/3$. Substituting the displayed $V$ verifies it using $Q''=Q-Q^2/2$ and $(Q')^2=Q^2-Q^3/3$. Therefore $Q+\delta V$ leaves residual $O_{H^3}(\delta^2)$ in the original scaled equation, and in the fixed-point equation because $\|B_\delta\|\le1$. The same contraction bound gives (5).

## 3. Complete positive-background classification for exponential perception

For $K(x)=e^{-|x|/R}/(2R)$, the convolution satisfies $v-R^2v''=w$. If $\gamma=0$, bounded stationary solutions are constant. For $\gamma\ne0$, equations (1) and (2) reduce any nonconstant finite-end wave to $w=a e^s$, $s=\gamma(v-a)/d$ with $s(\pm\infty)=s'(\pm\infty)=0$. The remaining second-order equation and its first integral are

$$R^2s''=s-\lambda(e^s-1),\qquad
 (Rs')^2=s^2-2\lambda(e^s-1-s)=s^2[1-2\lambda\phi(s)],\qquad
 \phi(s)=\int_0^1 (1-y)e^{ys}\,dy.$$

The integral formula also defines $\phi(0)=1/2$. Its derivative is strictly positive and its range is $(0,\infty)$. A nontrivial homoclinic solution cannot cross zero because the energy would give $s'=0$ there, followed by the unique zero solution. It has a nonzero turning value since it tends to zero at both ends. For $\lambda\le0$ the energy has no such root. For $\lambda>1$ it is negative at all sufficiently small nonzero $s$. For $\lambda=1$, its only root is zero. For $0<\lambda<1$ the unique nonzero turning value $s_*>0$ is specified by $2\lambda\phi(s_*)=1$, with positive energy between zero and $s_*$. There is exactly one pulse up to translation. It is even about its peak and strictly decreases away from it. Its two halves are given by

$$\frac{|x|}{R}=\int_{s(x)}^{s_*}\frac{du}{u\sqrt{1-2\lambda\phi(u)}}.$$

The integral converges at the simple turning point, where the second-order equation gives a smooth strict maximum, and diverges logarithmically at zero. This gives a solution on all of $\mathbb R$, with tail decay exponent $\sqrt{1-\lambda}/R$. Recover $v=a+ds/\gamma$. The difference $v-K*w$ solves $z-R^2z''=0$ and is bounded on the line, hence vanishes. The construction therefore solves the original nonlocal problem. Every other nonzero excursion of this energy would have to use the same turning point, and an excursion takes infinite distance to return to zero. This proves the classification. Related spike quadratures for general classes of chemotaxis systems were studied by Pogan and Scheel. [Pogan and Scheel](https://doi.org/10.1007/s00033-010-0058-3)

## 4. Periodic wave trains under repulsion

For completeness, every nonconstant nonnegative classical periodic travelling profile for these kernels has $c=0$. On one period of length $P$, $\int wv'=0$ by oddness of $DK$ and periodicity. Integrating (1) gives $C=c\overline w$. If $w$ touches zero then $w'=0$ there, so $C=0$. A nontrivial profile has positive mean, which gives $c=0$ and then the integrating factor forces positivity. For positive $w$ divide (1) by $w$ and integrate over the period to obtain $0=C\int(1/w)-cP$. The strict arithmetic–harmonic mean inequality for nonconstant positive profiles yields $c=0$. This periodic speed result was previously established in the catalog. [Earlier contribution by RPinho](https://github.com/Okidoki9903/unsolved-science/pull/2236)

There are nonconstant periodic solutions for repulsive uniform perception. Take $P=4R/3$, $\theta=2\pi x/P$, and write $w=a(1+h)$ with $a$ now the period mean. On the space of even $H^3$ periodic functions of zero mean, define $P_0f=f-\overline f$ and $F(h,\lambda)=P_0[\log(1+h)-\lambda K*h]$. In a neighborhood of zero this map is analytic. Its zeros give the stationary equation, since an additive constant in the chemical potential has zero derivative. On the cosine of frequency $k$, $K$ acts by

$$\mu_k=\frac{\sin(3\pi k/2)}{3\pi k/2},\qquad \mu_1=-\frac{2}{3\pi},\quad \mu_2=0,\quad |\mu_k|\le |\mu_1|/2\quad(k\ge2).$$

At $\lambda_*=1/\mu_1=-3\pi/2$ the derivative has one-dimensional kernel spanned by $\cos\theta$. It is invertible on the higher modes by the displayed gap. The mixed derivative on the kernel is $-\mu_1\cos\theta$, which is transverse to the range. Simple-eigenvalue bifurcation therefore gives a branch of nontrivial solutions. Analyticity follows directly by solving the complementary equations by the analytic implicit function theorem, dividing the remaining scalar equation by the first Fourier coefficient $e$, and applying the same theorem using the nonzero mixed derivative. A shift by $\pi$ changes the sign of $e$ and preserves evenness, hence local uniqueness gives $\lambda(e)=\lambda(-e)$. Expanding the logarithm yields

$$h=e\cos\theta+\tfrac14 e^2\cos(2\theta)+O_{H^3}(e^3),\qquad
\lambda(e)=-\tfrac{3\pi}{2}-\tfrac{3\pi}{16}e^2+O(e^4).$$

Indeed the second harmonic coefficient $b_2$ solves $(1-\lambda_*\mu_2)b_2=1/4$. At third order the first harmonic gives $-\lambda_2\mu_1-b_2/2+1/4=0$. Small nonzero $e$ gives positive densities with repulsive $\gamma$. This specializes the periodic McKean–Vlasov bifurcation theory to the kernel and wavelength in the question. [Crandall and Rabinowitz](https://doi.org/10.1016/0022-1236%2871%2990015-2) · [Carrillo, Gvalani, Pavliotis and Schlichting](https://arxiv.org/abs/1806.01719)

## Relation to earlier work and remaining questions

RPinho derived the speed obstruction for periodic profiles, for fronts under derivative assumptions, and for pulses with a square-integrable perturbation and derivative. Their analysis explicitly left open the three questions about unequal-ended stationary fronts, rigorous pulse existence on the line, and repulsive uniform perception. Section 1 removes the localization assumptions for finite-end speed and rules out the unequal-ended stationary profiles. Sections 2 and 3 construct pulses on the line, and Section 4 constructs the repulsive periodic branch. The argument extends familiar convolution, bifurcation and solitary-wave methods. Stability, profiles without limits or periodicity, and global classification of Gaussian and uniform whole-line pulses away from the small-amplitude branch remain open here. [Earlier catalog proof and numerical study](https://github.com/Okidoki9903/unsolved-science/pull/2236)
