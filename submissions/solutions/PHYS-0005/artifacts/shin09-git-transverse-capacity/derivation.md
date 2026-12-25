# A sharp transverse-energy bound for an Alcubierre wall between fixed spheres

**PHYS-0005 · Reduction · 1 December 2026**  
Derivation and computational checks by OpenAI Codex. Submitted under the public handle SHIN09-git for mathematical review.

Fix a spherical cabin of radius $R$ and an exterior cutoff of radius $S>R$. A scalar shift in a fixed direction can vary arbitrarily between them. At $S=2R$, dropping radial symmetry lowers the infimum of the magnitude of the integrated Eulerian energy by **13.66%**. This comparison holds both radii and the speed fixed.

## Assumptions and observable

Use $G=c=1$, a constant speed $v\ne0$, a unit lapse, a flat spatial slice, and the metric

$$
ds^2=-dt^2+(dx-vf\,dt)^2+dy^2+dz^2 .
$$

The smooth, real function $f$ is expressed in bubble-centred coordinates on the slice ($x$ below is displacement from its centre). Impose $0\le f\le1$, $f=1$ on the closed ball $B_R$ and $f=0$ at and beyond the sphere of radius $S$. No symmetry or monotonicity is imposed on the wall. These are prescribed regions: the profile may become constant sooner in some directions. A rigidly translated profile gives the other time slices.

For the future unit normal $n$, write $\rho_E=T_{\mu\nu}n^\mu n^\nu$. With shift $\beta=(-vf,0,0)$ the flat-slice Hamiltonian constraint gives $16\pi\rho_E=K^2-K_{ij}K^{ij}=-v^2(f_y^2+f_z^2)/2$. Indeed, $K_{xx}=-vf_x$, $K_{xy}=-vf_y/2$, $K_{xz}=-vf_z/2$, up to the common sign convention for $K$. Hence the positive magnitude of the negative Eulerian volume integral is

$$
\mathcal N[f]=-\int_{\mathbb R^3}\rho_E\,d^3x
=\frac{v^2}{32\pi}\int_{\mathbb R^3}(f_y^2+f_z^2)\,d^3x .
$$

## The infimum

Put $s=\sqrt{y^2+z^2}$. For $|x|<R$, define $a(x)=\sqrt{R^2-x^2}$ and $b(x)=\sqrt{S^2-x^2}$. Over all the smooth admissible profiles,

$$
\boxed{\displaystyle
\inf_f\mathcal N[f]
=\frac{v^2}{16}\int_{-R}^{R}\frac{dx}{\log(b(x)/a(x))}
=\frac{v^2R}{4}\int_0^1
\frac{dt}{\log\!\left((\lambda^2-t^2)/(1-t^2)\right)},\qquad \lambda=S/R .}
$$

The endpoint integrand at $t=1$ is defined by its zero limit. The infimum is positive for every fixed $R,S$ and is strictly below the infimum in the radial subclass. No globally $C^1$ admissible profile attains it.

### 1. A lower bound on each plane

Fix $|x|<R$ and a polar angle $\theta$ in the $y,z$ plane. The boundary conditions give $\int_a^b f_s\,ds=-1$. With $L=\log(b/a)$, completing the square yields

$$
\int_a^b s f_s^2\,ds=\frac{1}{L}
+\int_a^b s\left(f_s+\frac{1}{sL}\right)^2 ds .
$$

The angular energy $\int_a^b f_\theta^2\,ds/s$ is nonnegative. Integration around the circle therefore gives a transverse energy of at least $2\pi/L$ on this plane. Equality forces the logarithmic profile $u=\log(b/s)/L$ throughout the annulus. This is the classical capacity of a planar annulus. Planes with $|x|>R$ have no prescribed unit disk, so their lower bound is zero. Integrating these estimates gives the displayed bound for arbitrary non-axisymmetric competitors.

### 2. Sharpness for globally smooth walls

First take $u=1$ for $s\le a$, $u=\log(b/s)/L$ for $a<s<b$, and $u=0$ for $s\ge b$ on $|x|<R$. Take $u=0$ on $|x|>R$ and assign immaterial point values at the tips. The weak $y,z$ derivatives are square integrable. This follows by slicing and integration by parts in each plane: the values match across both circular interfaces and the total slice energy has just been computed. No weak $x$ derivative is needed in this argument.

To recover the same infimum for smooth walls **with exact boundary values**, start with this profile for the stricter radii $R+\epsilon,S-\epsilon$, where $0<\epsilon<(S-R)/2$. Convolve it in all three coordinates with a nonnegative, unit-integral smooth kernel supported in the ball of radius $\epsilon/2$. The convolution is smooth, remains between zero and one, equals one throughout $B_R$, and vanishes at and beyond $S$. Its transverse gradient is the convolution of the weak transverse gradient. The $L^2$ contraction of a unit-mass convolution bounds its energy above by the stricter-radii formula.

As $\epsilon\downarrow0$, that formula converges to the one at $R,S$. In the dimensionless integral the aspect ratio stays bounded away from one for all sufficiently small $\epsilon$, and the integrand is bounded above by $1/\log(\lambda_\epsilon^2)$. Dominated convergence applies. The lower and upper bounds now agree. Global $C^1$ matching would require the radial derivative in each transverse slice to vanish at $s=a$. The logarithmic equality profile has derivative $-1/(aL)$ there on every $|x|<R$ slice. This proves strict nonattainment.

### 3. Why the radial comparison is strictly larger

For $f=g(r)$, integration over angles gives $\mathcal N=(v^2/12)\int_R^S r^2g'(r)^2\,dr$. Cauchy–Schwarz gives the sharp radial value $v^2RS/[12(S-R)]$, approached by smoothing the constant extensions of $g_*(r)=R(S-r)/[(S-R)r]$. This is the quantity in the project's earlier radial-wall result.

In the polar caps $R<|x|<S$, this radial extremal profile has nonzero transverse gradient on a set of positive volume. The unrestricted slice minimum costs zero there. On the remaining slices $g_*$ already costs at least the annular lower bound. This proves the strict comparison for **every** $S>R$ without relying on rounding or a selected numerical example.

### 4. Thin and extended walls

Let $C(\lambda)=\inf\mathcal N/(v^2R)$. As $\lambda\downarrow1$, $(\lambda-1)/\log[(\lambda^2-t^2)/(1-t^2)]\to(1-t^2)/2$ for $t<1$. It is bounded by its value at $t=0$ uniformly near one. Integration gives $C(\lambda)\sim1/[12(\lambda-1)]$, the same leading thin-wall cost as in the radial subclass.

As $\lambda\to\infty$, the ratio $2\log\lambda/\log[(\lambda^2-t^2)/(1-t^2)]$ tends pointwise to one for $t<1$ and stays between zero and one. Thus $C(\lambda)\sim1/(8\log\lambda)$. A lower bound depending only on cabin radius and speed, with no bound on the exterior radius, can therefore be no larger than zero in this class. The distinct positive bound at fixed $R,S$ depends essentially on the finite outer cutoff.

## Reproduction

All energies in the table are divided by $v^2R$. Quadrature values are approximate. The right/left sum enclosures in `results.json` certify the gaps independently of any adaptive error estimate.

| $S/R$ | Radial infimum | Unrestricted infimum | Decrease |
|---:|---:|---:|---:|
| 1.1 | 0.916667 | 0.910482 | 0.675% |
| 2 | 0.166667 | 0.143900 | 13.660% |
| 10 | 0.092593 | 0.048877 | 47.213% |

Run `python verify.py` in this directory with `mpmath`, `numpy` and `scipy` installed. The output includes the versions used. The program performs three checks.

1. Fifty-digit working-precision quadrature uses $t=1-u^2$ near the pole.
2. A 65,536-interval Darboux enclosure uses the monotonic decrease of the original integrand. The log argument is a ratio of exact integers. Decimal division is rounded outwards and the correctly rounded natural log is widened by one unit in the last place. At $S/R=2$ this gives $0.14389849<C(2)<0.14390125$ with the printed endpoints rounded outwards.
3. An independent Cartesian finite-difference solve imposes only the two spheres and solves the discrete Dirichlet problem on each transverse plane. It uses neither the continuum log profile nor transverse rotational symmetry. At 8, 16 and 32 cells per cabin radius, the coefficients are 0.129814, 0.137016 and 0.140492. These are convergence diagnostics on stair-stepped spheres. The certified interval comes from item 2.

## Physical scope and related work

The observable is tied to the standard flat slice and its Eulerian observers. Its functional does not control longitudinal derivatives, peak stresses, quantum energy inequalities or the supply of a stress tensor. Establishing an energy budget for constructing a physical drive would require such additional conditions. The parent problem remains open.

- The project supplies the pointwise density for arbitrary scalar shapes and a prior sharp bound for radial profiles. This reduction preserves the core and exterior matching regions while enlarging the set of admissible walls. [Density calculation](https://github.com/Okidoki9903/unsolved-science/blob/3659cd2a572de338338ebf9c51543e7b9771a236/submissions/solutions/PHYS-0005/ihatesas-warp-metric-exact-energy-conditions.json) · [Radial bound, PR 349](https://github.com/Okidoki9903/unsolved-science/pull/349)
- Bobrick and Martire derive the axisymmetric transverse integral and lower it by flattening the geometry in the direction of travel. Their rescaling also changes the longitudinal size of the flat cabin. Here the entire ball $B_R$ remains available along every such deformation. [Introducing Physical Warp Drives, §4.2 and Appendix A](https://arxiv.org/abs/2102.06824)
- The two-dimensional capacity used in the proof is classical. [Nasser and Vuorinen, §2.6, Eq. 2.7](https://doi.org/10.1016/j.jmaa.2021.125050)
- Bolívar, Vasilev and Abellán optimize a divergence-free vector shift with spherical matching. That constraint couples the components and gives a different variational problem for Natário metrics. [arXiv:2609.36211](https://arxiv.org/abs/2609.36211)

This is a mathematical reduction with numerical checks. No claim of literature priority or formal proof-assistant verification is made.
