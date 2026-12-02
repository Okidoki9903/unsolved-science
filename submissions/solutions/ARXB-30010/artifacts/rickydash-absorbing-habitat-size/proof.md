# Absorbing boundaries in the nonlocal animal-movement model

## The stated habitat-size problem

Wang and Salmaniw’s Open Problem 54 specifies a one-dimensional interval, absorbing endpoints, a normalized top-hat perception rule, and their equation (2.9). Write $u$ for population density, $d>0$ for diffusion, $K_Ru$ for the perceived density, and $V=\gamma K_Ru$. The quoted equation moves animals within the domain. Its population balance is $u_t=(d u'-uV')'$ with $u(0)=u(L)=0$. There is no source of individuals in (2.9). [Equation (2.9), boundary rule (4.3) and Open Problem 54](https://arxiv.org/abs/2201.09150v3)

**Theorem.** For every finite $L>0$, every $d>0$ and either sign of $\gamma$, the only bounded finite-energy steady state is $u=0$. This holds for every positive sensing radius for which the clipped average is defined. It also holds componentwise for the multispecies system (2.10) when all species have positive diffusion and absorbing endpoints.

**One-dimensional proof.** At equilibrium $J=d u'-uV'$ is spatially constant in the distributional sense. Define $w=u\exp(-V/d)$. Then
$$
w'=\frac{J}{d}\exp(-V/d).
$$
Both endpoints of $w$ are zero. Integrating from 0 to $L$ gives $0=(J/d)\int_0^L \exp(-V/d)\,dx$. The integrand is strictly positive, forcing $J=0$. Thus $w$ is constant, and its zero boundary value gives $u=0$.

For the normalized clipped top-hat put $a(x)=\max(0,x-R)$, $b(x)=\min(L,x+R)$, and $K_Ru=(b-a)^{-1}\int_a^b u$. This is the source rule when $R<L/2$ and agrees with direct interval clipping for larger radii. A function in $H^1(0,L)$ is continuous and bounded. The interval length has a positive lower bound for fixed $L,R>0$, and its endpoints are Lipschitz. Hence $K_Ru$ is Lipschitz. The product and chain rules used above hold weakly, including at the clipping points. Since the displayed derivative of $w$ has a continuous representative, $w$ has the stated integral primitive. For species $i$, take $V_i=\sum_j\gamma_{ij}K_{ij}u_j$ and apply the same proof to its own constant flux $J_i$.

The [Lean formalization](DirichletFlux.lean) checks the integrated stationary flux argument for real-valued functions, its fundamental-theorem-of-calculus version, and the differentiable drift-diffusion corollary. The Sobolev reduction for the top-hat is given above.

## A bound for approximate stationary profiles

The same argument has an energy form on a bounded Lipschitz domain with zero Dirichlet trace, assuming the potential is Lipschitz and the profile has finite energy. For $w=u\exp(-V/d)$ the flux is $d\exp(V/d)\nabla w$. Test the weak stationary equation by $w$. Its energy is $\int d\exp(V/d)|\nabla w|^2$. An exactly zero residual forces $w=0$ by Poincaré’s inequality.

More generally write $f=-\nabla\cdot(d\nabla u-u\nabla V)$ and use the dual $H^{-1}$ norm defined by test functions with $\|\nabla v\|_2\le1$. On $(0,L)$ the energy inequality and the Dirichlet Poincaré constant $L/\pi$ give
$$
\|u\|_2\ \le\ \frac{L}{\pi d}\exp\!\bigl((\sup V-\inf V)/d\bigr)\,\|f\|_{H^{-1}} .
$$
This is a stationary residual estimate. It imposes no uniform time-dependent extinction rate.

## What changes when local growth is included?

Consider the explicitly modified equation with $r u-\kappa u^2$ added to its right-hand side, $\kappa>0$. Its zero-density linearization is $d u''+ru$. The changes in linear stability occur at $r_0=d(\pi/L)^2$ for the principal mode. That calculation alone does not decide what finite-amplitude steady states exist.

In fact a positive equilibrium can exist **below** this linear threshold. The following local bifurcation calculation gives an example with the same clipped top-hat. Fix $L=\pi$, $d=\kappa=1$, $R=1/4$ and $\gamma=3$. Let $\phi(x)=\sin x$.

Work in $X=H^1_0(0,\pi)$ with the stationary residual in $X^*=H^{-1}$. With the weak equation paired against a test function $v$, the nonlinear terms are $\gamma\int u(K_Ru)'v'-\kappa\int u^2v$. The clipped average maps $X$ boundedly into $W^{1,\infty}$ for fixed positive radius, so these are continuous quadratic maps and the residual is smooth. The linearization at $(0,r_0)$ is the Dirichlet Laplacian plus $r_0$ times the mass operator, a self-adjoint Fredholm operator of index zero with simple kernel spanned by $\phi$. This follows also from the Dirichlet sine eigenbasis. The mixed derivative in $r$ and $u$ evaluated on $\phi$ is the functional $v\mapsto\int\phi v$, outside the range since it pairs positively with $\phi$. The simple-eigenvalue bifurcation theorem gives a local smooth curve with $u=A\phi+O(A^2)$ in $X$ and $r=r_0+r'(0)A+O(A^2)$. Choose $A=\int u\phi/\int\phi^2$. [Crandall and Rabinowitz, 1971](https://doi.org/10.1016/0022-1236(71)90015-2)

Pair the stationary equation with $\phi$. The linear part at $r_0$ vanishes identically. Dividing the terms of order $A^2$ gives
$$
r'(0)=\frac{\kappa\int_0^\pi\phi^3-\gamma B_R}{\int_0^\pi\phi^2},
\qquad B_R=\int_0^\pi\phi\,\phi'(K_R\phi)' .
$$

On $R\le x\le\pi-R$ the average is $K_R\phi=(\sin R/R)\sin x$. For $x<R$, the average of the increasing sine on $[0,x+R]$ increases, since $2R<\pi/2$. Symmetry handles the other boundary. Thus the boundary strips contribute nonnegative terms to $B_R$. The exact interior contribution gives
$$
B_R\ge\frac{2}{3}\frac{\sin R}{R}\cos^3R.
$$
At $R=1/4$ the bounds $\sin R/R\ge95/96$ and $\cos R\ge31/32$ imply $(\sin R/R)\cos^3 R>2/3$. Consequently $3B_R>4/3=\int_0^\pi\phi^3$ and $r'(0)<0$.

For completeness, the small branch is positive for $A>0$. The Sobolev expansion gives $u/A\to\phi$ uniformly and $\|(K_Ru)'\|_\infty=O(A)$. The flux $J=d u'-\gamma u(K_Ru)'$ satisfies $J'=-ru+\kappa u^2$ and $\int J=-\gamma\int u(K_Ru)'=O(A^2)$ from the endpoint values. Thus $J/A\to d\phi'$ uniformly, since the derivatives converge uniformly and the limiting mean is zero. It follows that $u'/A\to\phi'$ in essential supremum. This enforces the inward signs next to the two boundaries, and uniform convergence enforces positivity on any remaining compact interior. For sufficiently small positive $A$ there are therefore positive steady states at $r<1$. At these parameter values the principal linearized growth rate at zero is negative.

If perception covers the entire interval and the clipped average is constant, the taxis term vanishes. The logistic model then has its usual linear threshold. The explicit short-radius example shows why extrapolating that persistence criterion to self-attracting movement requires additional global analysis. Dynamical stability of the positive branch and the global nonlinear persistence diagram remain open here.
