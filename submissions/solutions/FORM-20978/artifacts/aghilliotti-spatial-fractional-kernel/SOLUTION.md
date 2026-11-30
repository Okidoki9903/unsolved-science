# Square-integrability of the continuous fractional walk kernel

We answer Problem 1 in [Surgailis, Fractal and Fractional 10 (2026), 100, §2, p. 2](https://www.mdpi.com/2504-3110/10/2/100). Let \(p\) be any probability density on \(\mathbb R^\nu\), \(a=|d|\in(0,1)\), and
\[
 \phi(\xi)=\int_{\mathbb R^\nu}e^{i\xi\cdot x}p(x)\,dx,\qquad
 f(x)=\sum_{j\ge1}\frac{(a)_j}{j!}p^{*j}(x).
\]
The \(j=0\) term in source equations (3) and (5) is the identity atom \(\delta_0\), since \(S_0=0\). Thus the kernel as a measure is \(\delta_0+f(x)\,dx\) and cannot itself have a square-integrable density. The square-integrability question for the density in (5) applies to \(f\), the part of the kernel away from the identity atom.

The exact answer is
\[
 f\in L^2(\mathbb R^\nu)
 \quad\Longleftrightarrow\quad
 \int_{\mathbb R^\nu}\frac{|\phi(\xi)|^2}{|1-\phi(\xi)|^{2a}}\,d\xi<\infty.
\tag{1}
\]
Equivalently, this requires \(\phi\in L^2\) and local integrability of \(|1-\phi|^{-2a}\) at zero. For \(d=0\) the regular part vanishes.

When (1) holds, the Fourier transform of \(f\) in \(L^2\) is \((1-\phi)^{-a}-1\), using the branch of the power continuous in the right half-plane. The constant subtraction accounts for the identity atom.

## Abel approximation

The proof follows the lattice regularization of [Pilipauskaitė–Surgailis 2024, Theorem 1](https://www.mdpi.com/2504-3110/8/6/353). In the Euclidean problem the atom contributes a constant Fourier term, and the frequency domain has infinite volume. These features necessitate the atom subtraction and the high-frequency condition in (1).

Write \(c_j=(a)_j/j!\). All \(c_j\) are positive and \(c_1=a\). For \(0<r<1\), let \(f_r=\sum_{j\ge1}c_jr^j p^{*j}\). The sum converges in \(L^1\), since each convolution power has integral 1 and \(\sum_{j\ge1} c_j r^j=(1-r)^{-a}-1\). Hence its ordinary Fourier transform is
\[
 m_r(\xi)=(1-r\phi(\xi))^{-a}-1.
\tag{2}
\]
The nonnegative functions \(f_r\) increase to \(f\) as \(r\uparrow1\), including at points where the undamped series diverges.

Two elementary analytic facts give uniform domination in (2). First, for \(|z|<1\),
\[
 1-(1-z)^a=\sum_{j\ge1}b_jz^j,\qquad b_j=(-1)^{j-1}{a\choose j}>0,\qquad \sum b_j=1.
\]
The last identity follows by monotone convergence along the real radius to 1. Thus \(|1-(1-z)^a|\le |z|\). Second, if \(|z|\le1\) then \(\operatorname{Re}(1-z)\ge0\), so
\[
 |1-rz|^2=|(1-r)+r(1-z)|^2\ge r^2|1-z|^2 .
\]
For \(z\ne1\) this yields the uniform bound
\[
 |(1-rz)^{-a}-1|
 \ \le\ r|z|\,|1-rz|^{-a}
 \ \le\ |z|\,|1-z|^{-a},
\tag{3}
\]
since \(r^{1-a}\le1\).

Suppose the integral in (1) is finite. Then (3) gives square-integrability of every \(m_r\) with a uniform bound. The \(L^1\)-\(L^2\) form of Plancherel gives \(f_r\in L^2\) with the corresponding uniform bound. Monotone convergence applied to \(f_r^2\) gives \(f\in L^2\).

Conversely, suppose \(f\in L^2\). The term \(j=1\) gives \(ap\le f\), so \(p\in L^2\) and \(\phi\in L^2\). The bounds \(0\le f_r\le f\) give \(L^2\) convergence by dominated convergence. For \(\xi\ne0\), \(\phi(\xi)\ne1\): equality in \(\operatorname{Re}\phi(\xi)\le1\) would force the density to be supported on the measure-zero union of hyperplanes \(\xi\cdot x\in2\pi\mathbb Z\). Thus \(m_r\to(1-\phi)^{-a}-1\) almost everywhere, and \(L^2\) convergence on the spatial side identifies this limit with the \(L^2\) Fourier transform of \(f\). Put \(D=|\phi||1-\phi|^{-a}\) and \(m=(1-\phi)^{-a}-1\). Pointwise away from zero,
\[
 D\le 2(|\phi|+|m|).
\tag{4}
\]
Indeed, where \(|1-\phi|^a\le1/2\), the reverse triangle inequality gives \(|m|\ge |1-\phi|^{-a}/2\); on the complementary region \(D\le2|\phi|\). Hence \(\phi,m\in L^2\) imply (1). Outside every neighborhood of the origin, \(|1-\phi|\) is bounded away from zero by continuity, the absence of other zeros, and the Riemann–Lebesgue lemma. This and \(|\phi|\to1\) at zero establish the equivalent split criterion.

## Sharp finite-variance thresholds

Suppose also that \(p\in L^2\) and \(\mathbb E|S_1|^2<\infty\). Write \(m=\mathbb E S_1\) and \(R=\mathbb E[S_1S_1^\mathsf T]\). The second-moment expansion gives
\[
 1-\phi(\xi)=-i m\cdot \xi+\tfrac12\xi^\mathsf T R\xi+o(|\xi|^2).
\]
The matrix \(R\) is positive definite because a nonzero linear functional of an absolutely continuous random vector cannot vanish almost surely. The real part therefore bounds \(|\xi|^2\) from below near zero. The imaginary part controls \(|m\cdot\xi|\) up to \(O(|\xi|^2)\). Hence the modulus is comparable to \(|m\cdot\xi|+|\xi|^2\).

If \(m=0\), the singularity in (1) is comparable to \(|\xi|^{-4a}\), giving the sharp threshold \(a<\nu/4\). If \(m\ne0\), rotate coordinates so that \(\xi=(t,z)\in\mathbb R\times\mathbb R^{\nu-1}\) with \(t\) along \(m\). Near zero the modulus is comparable to \(|t|+|z|^2\). Its sublevel set at height \(\rho\) has volume a positive constant times \(\rho^{(\nu+1)/2}\), by scaling \(t=\rho t'\) and \(z=\sqrt\rho z'\). Summing the integrals over dyadic sublevel shells gives convergence precisely when \(2a<(\nu+1)/2\), and divergence at equality. The sharp nonzero-drift threshold is therefore \(a<(\nu+1)/4\).

## Sharp uniform sufficient thresholds without variance assumptions

For any probability density, truncate \(S_1\) to a bounded ball having positive probability. Its unnormalized second-moment matrix on that ball is positive definite, since a hyperplane has Lebesgue measure zero. For all sufficiently small \(|\xi|\), the inequality \(1-\cos u\ge c u^2\) for \(|u|\le1\) applied only on this ball implies \(\operatorname{Re}(1-\phi(\xi))\ge c'|\xi|^2\). Hence the local condition always holds when \(a<\nu/4\), even with no finite moments. Centered Gaussian increments show that this guarantee is sharp.

If a finite first moment exists and \(m\ne0\), write \(\xi=(t,z)\) in drift coordinates. The map \(\phi\) is continuously differentiable by dominated convergence. The derivative of \(\operatorname{Im}\phi(t,z)\) with respect to \(t\) is \(|m|\) at zero, so after reducing the neighborhood it is at least \(|m|/2\). A sublevel set \(|1-\phi|\le\rho\) in this neighborhood has \(|z|\le C\sqrt{\rho}\) by the same truncated second-moment estimate. For each fixed \(z\), its \(t\)-section lies in \(\{t:|\operatorname{Im}\phi(t,z)|\le\rho\}\), an interval of length at most \(4\rho/|m|\) by the mean-value theorem. Thus the sublevel volume is \(O(\rho^{(\nu+1)/2})\). Dyadic summation gives the local condition whenever \(a<(\nu+1)/4\), with no finite variance assumption. Gaussian increments with nonzero drift attain the integrability threshold.

The high-frequency condition is independent of these thresholds. For example, a normalized density proportional to \(|x|^{-3/4}\mathbf 1_{|x|<1}\) on the real line is centered and has finite variance, but \(p\notin L^2\). For \(0<a<1/4\) it passes the local criterion and fails (1), consistently with \(f\ge ap\).

Remark 2 of the 2024 lattice paper already identifies the parabolic anisotropy of the drift direction via its fractional heat kernel. The finite-first-moment sublevel bound above uses that scaling without the local-limit or exponential-moment hypotheses of the lattice kernel asymptotics. The usual potential-kernel multiplier \(\phi/(1-\phi)\) for the ordinary, undiscounted random-walk Green kernel occurs at the endpoint \(a=1\). The derivation here uses the exact absolutely continuous fractional coefficients \(0<a<1\) and requires no mean, variance or symmetry assumption for (1).

## Checked theorems

The file EuclideanAbel.lean contains the full equivalence (1) in
the theorem \(\texttt{euclidean\_fractional\_kernel\_criterion}\), with no
moment, symmetry, or Fourier integrability hypotheses on \(p\).
It uses Mathlib's self-dual Fourier normalization \(e^{-2\pi i x\cdot\xi}\).
Changing frequency variables by \(\xi\mapsto-2\pi\xi\) gives the source
normalization and preserves the finiteness criterion.
The code builds the convolution powers from \(p\), checks their mass
and nonnegativity, derives the Abel multiplier from the binomial series,
and proves the classical \(L^1\)-\(L^2\) Plancherel bridge from Mathlib's
tempered-distribution and \(L^2\) Fourier transforms. It applies monotone
convergence and Fatou directly to the damped square energies.
It also proves the signed coefficient identity, the order-zero case,
and the failure of absolute continuity when the identity atom is retained.
The equivalent split criterion, limiting Fourier identification, and
moment thresholds above are accompanying written results.
