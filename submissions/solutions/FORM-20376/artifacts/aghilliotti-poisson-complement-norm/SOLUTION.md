# Exact \(L^p\) Poisson complement norms and Hardy compact approximation constants

For every $1<p<\infty$ and $0\le r<1$, the operator norm of $I-P_r$ on $L^p(\mathbb T)$ is the explicit Franchetti constant $C_p$. This answers the $L^p$ Poisson question in Karlovych and Shargorodsky's Open Problem 5.2. We also prove the equality $M(H^p)=\|I-K_0\|_{H^p\to H^p}$ asked immediately after Open Problem 5.5. Here $P_r$ is Poisson convolution, $K_0=P_0$ is the mean projection, and $B$ is the backward shift.

$$
\|I-P_r\|_{L^p\to L^p}=C_p \quad (1<p<\infty),
\qquad
\|I-P_r\|_{H^p\to H^p}=\|B\|_{H^p\to H^p}\quad (1\le p\le\infty).
$$

In particular the Hardy norms for every radius are $2/\sqrt3$, $1$, $\varphi^{1/4}$, and $2$ at $p=1,2,4,\infty$, respectively, with $\varphi=(1+\sqrt5)/2$. The same argument answers the comparison asked immediately after Open Problem 5.5:

$$
M(H^p)=\|B\|_{H^p\to H^p}\quad (1\le p<\infty),
\qquad
M^*(H^p)=\|B\|_{H^p\to H^p}\quad (1<p<\infty).
$$

[Karlovych–Shargorodsky, (1.5), Open Problems 5.2 and 5.5](https://research.unl.pt/ws/portalfiles/portal/99961220/Bounded_compact_and_dual_compact_approximation.pdf) · [Brevig–Seip, $H^1$](https://arxiv.org/abs/2309.11360) · [Bampouras–Llinares, $H^4$](https://arxiv.org/abs/2605.10469)

## The upper bound by harmonic measure

Let $m$ be normalized arclength on $\mathbb T$. For $z,y\in\mathbb T$ and $0\le s<1$ put

$$
k_s(z,y)=\frac{1-s^2}{|y-sz|^2},
\qquad (P_s f)(z)=\int_{\mathbb T} f(y) k_s(z,y)\,dm(y).
$$

The kernel is symmetric in $z,y$, and both its one-variable integrals are one. The semigroup identity $P_sP_s=P_{s^2}$ follows by multiplying the absolutely summable Fourier multipliers $s^{|k|}$, with the constant multiplier equal to one. In particular, for $s=\sqrt r$ and $f\in L^p$,

$$
f(y)-P_rf(y)=\int_{\mathbb T}
\big(f(y)-P_sf(z)\big)k_s(z,y)\,dm(z).
\tag{1}
$$

For each $z$ define $\phi_z(w)=(w+sz)/(1+\overline{sz}w)$. This disk automorphism sends normalized arclength on $\mathbb T$ to harmonic measure at $sz$, namely $k_s(z,y)\,dm(y)$. In fact the inverse boundary map has arclength derivative of absolute value $(1-s^2)/|1-\overline{sz}y|^2=k_s(z,y)$. Thus the probability mean of $f$ against this measure is the ordinary arclength mean of $f\circ\phi_z$. Let $X$ be either $L^p$ or $H^p$, and put $D_X=\|I-P_0\|_{X\to X}$. Then for each $z$,

$$
\int_{\mathbb T}|f(y)-P_sf(z)|^p k_s(z,y)\,dm(y)
\le D_X^p \int_{\mathbb T}|f(y)|^p k_s(z,y)\,dm(y).
\tag{2}
$$

For $L^p$ this follows from the definition of $D_X$ by using $f\circ\phi_z$. For $H^p$ first take analytic polynomials. Their compositions with $\phi_z$ are analytic on a neighborhood of the closed disk, and therefore belong to $H^p$. This justifies (2) at every $1\le p<\infty$ for these polynomials. At finite $p$ we extend the final estimate by polynomial density and the boundedness of $P_r$, obtained directly from Jensen's inequality, symmetry and the kernel masses.

Apply Jensen's inequality to (1) with the probability kernel in $z$, integrate in $y$, switch the integrals, and use (2). Integrating the right side of (2) in $z$ gives $D_X^p\|f\|_p^p$ by the other kernel mass identity. We have proved $\|I-P_r\|_{X\to X}\le D_X$ for finite $p$. At $p=\infty$ the Hardy bound follows from $\|P_r\|\le1$ and the known value $\|I-P_0\|_{H^\infty\to H^\infty}=2$.

The $L^p$ upper bound also follows from Shargorodsky and Sharia's sharp conditional centering theorem for complex functions. Give $(Z,Y)$ the joint law $k_s(z,y)\,dm(z)\,dm(y)$. Its two marginals are $m$, and $\mathbb E[f(Y)\mid Z]=P_sf(Z)$. By (1), $\mathbb E[f(Y)-\mathbb E[f(Y)\mid Z]\mid Y]=(I-P_r)f(Y)$. Apply their Theorem 2.1 to the inner centering and use contractivity of the outer conditional expectation. For the Hardy estimate, (2) uses the sharper constant on the analytic class through the disk automorphism. [Shargorodsky–Sharia, Theorem 2.1](https://doi.org/10.1002/mana.202100217)

## Optimality

The map $w\mapsto w^m$ preserves normalized arclength for each positive integer $m$. Given $f$ put $f_m(w)=f(w^m)$. The map $f\mapsto f_m$ is isometric in every $L^p$ and preserves $H^p$ by the Fourier characterization. Comparison of Fourier coefficients gives

$$
(I-P_r)f_m=\big((I-P_{r^m})f\big)\circ(w\mapsto w^m).
$$

This identity uses only uniqueness of Fourier coefficients for $L^1$ functions, and applies even to $L^\infty$ data. The kernels $P_{r^m}$ converge uniformly to the constant kernel as $m\to\infty$ for fixed $r<1$. Consequently $P_{r^m}f\to P_0f$ uniformly, with error at most $\|f\|_{L^1}$ times the uniform kernel error. The operator norm of $I-P_r$ is at least $\|f-P_0f\|_p/\|f\|_p$ for every nonzero $f\in X$. Taking the supremum proves equality with $D_X$. For $L^p$ the known centering constant is

$$
C_p=\max_{0\le a\le1}
\big(a^{p-1}+(1-a)^{p-1}\big)^{1/p}
\big(a^{1/(p-1)}+(1-a)^{1/(p-1)}\big)^{1-1/p}.
$$

For $H^p$, the shift identity $Bf(w)=\overline w(f(w)-P_0f(w))$ on $\mathbb T$ gives $D_X=\|B\|$.

## Compact approximation constants

For finite $p$, $P_r$ is compact because its convolution kernel is the uniform limit of its partial Fourier sums, which induce finite-rank operators. It converges strongly to the identity as $r$ increases to one by polynomial density and contractivity. The upper bound $M(H^p)\le D_{H^p}$ follows from the norm identity. When $1<p<\infty$, let $q=p/(p-1)$. Every bounded functional on $H^p$ extends to $L^p$ by Hahn–Banach and is represented by some $g\in L^q$. Symmetry of $P_r$ shows that the functional precomposed with $P_r$ is represented by $P_rg$, and $P_rg\to g$ in $L^q$ by trigonometric polynomial density. This yields $M^*(H^p)\le D_{H^p}$.

For $1\le p<\infty$, the dilated functions $f_m$ used above converge weakly to $P_0 f$. Indeed they are norm-bounded, and approximating $f$ by analytic polynomials reduces the pairing against a representing $g\in L^q\subseteq L^1$ to the Riemann–Lebesgue lemma. This also handles $p=1$ with $q=\infty$. If $T$ is compact, then $Tf_m\to (P_0f)T1$ in norm. Thus for every nonzero $f\in H^p$,

$$
\|I-T\|\|f\|_p
\ge \|f-P_0f\|_p - |P_0f|\|T1-1\|_p.
$$

Since $|P_0f|\le\|f\|_p$, this gives $\|I-T\|\ge D_{H^p}-\|T1-1\|_p$. Taking the finite test set $\{1\}$ in the definition (1.3) proves $M(H^p)\ge D_{H^p}$. Finally $M(H^p)\le M^*(H^p)$: a bounded net of compact maps whose adjoints approximate the identity pointwise in norm also approximates the identity weakly on every finite list of primal vectors. Taking finite convex combinations brings the images of that list arbitrarily close in norm, by weak and norm closure agreeing for convex sets. The convex combinations stay compact and preserve the upper bound on $\|I-T\|$.

The source's Theorem 5.1 already gives the $L^p$ lower bound $C_p$. The dilation proof above extends the lower-bound method of their Lemma 5.3 to Poisson convolution on both scales. The sharp upper bound uses the Poisson semigroup and transport of harmonic measure by disk automorphisms. The 2025 work of Karlovych and Shargorodsky on essential norms introduces dual compact approximation results for broader Hardy spaces, while their 2026 work concerns minimal projection norms. The exact $L^p$ Poisson clause is settled for all requested exponents, and the radius is removed from the Hardy-space Poisson clause. Determining the Hardy backward-shift norm at other exponents and determining the Fejér norms are separate questions. [Essential norms of Toeplitz operators, 2025](https://run.unl.pt/server/api/core/bitstreams/59830fe3-947d-4b4b-a375-2cdd72c68899/content) · [Minimality of the Riesz projection, 2026](https://doi.org/10.1007/s00041-026-10245-3)

## Verification

`KernelBounds.lean` proves `PoissonComplement.lp_poisson_norm_eq_mean_complement` for the actual Poisson convolution complement on Mathlib's complex $L^p$ space of the circle, with finite $p\ge1$. The proof constructs the operators by bounded extension from continuous functions with normalized Haar arclength, verifies the Möbius pushforward and the square semigroup identity, and proves the matching lower bound by circle dilation. The identification of the mean-complement norm with $C_p$ is the published identity (1.5). The Hardy-space results are proved in the manuscript.

```sh
python3 tools/lean_check.py --require-compile submissions/solutions/FORM-20376/artifacts/aghilliotti-poisson-complement-norm/KernelBounds.lean
```
