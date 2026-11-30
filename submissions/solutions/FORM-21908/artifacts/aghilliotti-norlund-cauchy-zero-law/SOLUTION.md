# The Cauchy limit and Hermite splitting of the extreme Nörlund zeros

Section 12.2, p. 43, of [Oury’s English working note](https://doi.org/10.5281/zenodo.22301589) asks for the limiting empirical law of the imaginary parts of the zeros at each fixed positive integer order. It also asks how the largest zeros cluster. We prove the Cauchy law with a uniform error bound and give the first two orders of every fixed-rank extreme zero.

Fix an integer \(n\ge1\), write \(c=n/2\) and \(m=p+n\), and take \(p\to\infty\). Let \(\tau_{m,1}>\cdots>\tau_{m,p}\) be the imaginary parts in decreasing order. The Cauchy distribution function is \(F_c(t)=\tfrac12+\pi^{-1}\arctan(t/c)\). Then
\[
\sup_{t\in\mathbb R}\left|p^{-1}\#\{j:\tau_{m,j}\le t\}-F_c(t)\right|
 =O_n(p^{-1/2}).
\]
For every fixed \(k\ge1\) and \(1\le j\le n\), let \(h_{n,j}\) be the \(j\)-th smallest zero of the probabilists’ Hermite polynomial \(\operatorname{He}_n\). Then
\[
 \tau_{m,(k-1)n+j}
 = \frac{m}{2\pi k}-\frac{\sqrt m}{2\pi k}\,h_{n,j}+O_{n,k}(1).
\tag{1}
\]
The positive extreme clusters are separated by order \(p\), and the members of each cluster are separated by order \(\sqrt p\). The reflected formula gives the negative extremes.

## Exact polynomial and real coordinate

By the source’s §2.4 the zeros on \(\operatorname{Re}z=-c\) correspond to zeros of
\[
 H_m(t)=\sum_{\ell=0}^n w_\ell(a_\ell+it)^m,\qquad
 w_\ell=(-1)^{n-\ell}{n\choose\ell},\qquad a_\ell=\ell-c.
\]
The source polynomial at \(z=-c+it\) is \(H_m(t)/m!\). The \(n\)-th finite difference lowers the degree from \(m\) to \(p\) and gives a nonzero polynomial. [Katkova–Tyaglov–Vishnyakova, Prop. 2.5](https://doi.org/10.1007/s00365-020-09507-0) proves that the degree-\(m-n\) polynomial \(\Delta^n z^m\), \(1\le n\le m-1\), has simple roots on \(\operatorname{Re}z=-n/2\). Substituting \(z=-n/2+it\) gives precisely \(H_m(t)=(\Delta^n z^m)|_{z=-n/2+it}\). This affine substitution is invertible over \(\mathbb C\). It preserves degree and multiplicity and sends the roots to the real \(t\)-axis. Thus the \(p\) roots of \(H_m\) are real and distinct. At \(p=0\), the difference is the constant \(n!\), so the zero list is empty. Also \(\overline{H_m(t)}=(-1)^p H_m(t)\) on real \(t\), by replacing \(\ell\) with \(n-\ell\), so \(i^{-p}H_m(t)\) is real there.

## The empirical law

For real \(t\), put \(R=\sqrt{c^2+t^2}\), \(\theta=\arctan(t/c)\), and \(u=(\theta+\pi/2)/\pi=F_c(t)\). The two endpoint summands before division by \(i^p R^m\) are \(R^m(e^{im\theta}+(-1)^p e^{-im\theta})\), since \((-c+it)^m=(-1)^m(c-it)^m\). Use the phase
\[
 \eta(t)=m\theta(t)-p\pi/2.
\]
Then the normalized endpoint sum is \(2\cos\eta(t)\) exactly, and \(\eta(b)-\eta(a)=m\pi(F_c(b)-F_c(a))\).

[López–Temme, eq. (2.5)](https://arxiv.org/abs/0909.3184) already isolates these two endpoint powers for fixed ordinate. The following explicit error bound controls the sign samples across an interval growing with \(p\). For \(n=1\) there are no interior terms. For \(n\ge2\) and \(0<\ell<n\) one has \(a_\ell^2\le(c-1)^2\). The normalized remainder therefore has absolute value at most
\[
 (2^n-2)\left(1-\frac{n-1}{c^2+t^2}\right)^{m/2}
 \le (2^n-2)\exp\!\left(-\frac{(n-1)m}{2(c^2+t^2)}\right).
\tag{2}
\]
For any interval \((a,b)\) on which (2) is less than \(1\), there is a distinct real zero between each pair of consecutive sample points \(\eta(t)\in\pi\mathbb Z\) inside \((a,b)\). The intermediate value theorem applies to the real normalized polynomial, whose signs alternate at these points. An open phase interval of length \(m\pi(F_c(b)-F_c(a))\) contains at least \(m(F_c(b)-F_c(a))-1\) such points. Thus the interval contains at least \(m(F_c(b)-F_c(a))-2\) distinct zeros.

Choose a fixed \(\epsilon_n>0\) small enough that the right side of (2) is less than \(1\) on \([-T,T]\), \(T=\epsilon_n\sqrt m\), for all sufficiently large \(m\). This is possible because \(m/(c^2+T^2)\to\epsilon_n^{-2}\). In the case \(n=1\) take any positive \(\epsilon_1\). For \(-T<t<T\), apply the root lower bound separately to \((-T,t)\) and \((t,T)\) and use the total count \(p=m-n\). The empirical distribution function \(G_m\) satisfies
\[
 F_c(t)-F_c(-T)-2/p \le G_m(t)
 \le F_c(t)+(1-F_c(T))+2/p .
\]
At the two boundary points use the lower count in \((-T,T)\), and extend to the exterior by monotonicity. Each Cauchy tail mass is \(O_n(T^{-1})\), giving the claimed bound and proving weak convergence.

## Exact clusters at the extreme scale

Define the reciprocal polynomial
\[
 J_m(s)=\sum_{\ell=0}^n w_\ell (1-i a_\ell s/m)^m.
\]
For \(s\ne0\), its roots correspond exactly to \(t=m/s\), since \(J_m(s)=H_m(m/s)/(im/s)^m\). At \(s=0\), \(J_m\) has exactly order \(n\) by the finite-difference identities \(\sum_\ell w_\ell a_\ell^q=0\) for \(q<n\) and \(=n!\) for \(q=n\). These follow by applying \(\Delta^n\) to a degree-\(q\) monomial at \(-c\). By the reciprocal exponential-limit argument already used in [Katkova–Tyaglov–Vishnyakova, arXiv:1901.06398, §2 after (2.3)](https://arxiv.org/abs/1901.06398), the convergence
\[
 J_m(s)\longrightarrow\sum_{\ell=0}^n w_\ell e^{-i a_\ell s}
                   =(-2i\sin(s/2))^n
\]
is locally uniform on \(\mathbb C\). Each \(s_k=2\pi k\), \(k\in\mathbb Z\), is a zero of multiplicity \(n\) of the limit. Applying Rouché on small circles yields \(n\) roots of \(J_m\) near each fixed \(s_k\). At zero all \(n\) roots are the already accounted-for root at zero. Compact real gaps between these neighborhoods have no zeros for large \(m\), by uniform convergence. This gives exactly the first \(kn\) positive \(s\)-roots in the first \(k\) neighborhoods, corresponding in the reverse variable to the \(kn\) largest \(t\)-roots in descending order.

## Hermite splitting within each cluster

Fix \(k\ge1\), \(s_0=2\pi k\), and put \(h=m^{-1/2}\), \(s=s_0+uh\). The following expansion is uniform for complex \(u\) in any compact set:
\[
 h^{-n}J_m(s_0+uh)
   =(-1)^{kn}(-i s_0)^n\operatorname{He}_n(u/s_0)+O_{n,k,K}(h).
\tag{3}
\]
To justify every order in this expansion, for a real parameter \(a\) from the fixed list \(a_\ell\) expand
\[
 h^{-2}\log(1-i a(s_0+uh)h^2)+i a s_0
 =-i a u h+\tfrac12 a^2s_0^2 h^2
   +\tfrac12 a^2(2 s_0 u h+u^2h^2)h^2
   +\sum_{q\ge3}\frac{(-1)^{q-1}(-i a)^q}{q}(s_0+uh)^q h^{2q-2}.
\]
For \((h,u)\) in a sufficiently small neighborhood of \(\{0\}\times K\) this uses the analytic logarithm at 1. It extends holomorphically at \(h=0\), with uniform Taylor remainders there. The last two terms contribute only monomials \(a^d h^r\) with \(d<r\). The first two terms have \(d=r\). After exponentiation, every coefficient of \(h^r\) is a polynomial in \(a\) of degree at most \(r\). Its coefficient of \(a^r\) is that of \(z^r\) in \(\exp(-iuz+s_0^2z^2/2)\). Since \(e^{-i a_\ell s_0}=(-1)^{kn}\), the weighted sum over \(a_\ell\) kills all terms of order below \(n\) and multiplies the surviving leading coefficient by \(n!\). The generating function \(\exp(xv-v^2/2)=\sum \operatorname{He}_r(x)v^r/r!\), with \(v=-is_0z\), gives (3).

The Hermite zeros are simple and real. Small disjoint complex disks about \(s_0h_{n,j}\) in the \(u\)-variable each contain one root for sufficiently large \(m\), by (3) and Rouché. All are real by the established line property and the reciprocal change of variable. In a sufficiently small disk the limiting polynomial has absolute value bounded below by a positive constant times distance from its simple zero. The uniform \(O(h)\) in (3) therefore places the root within \(O(h)\) in \(u\) of \(s_0h_{n,j}\). It follows that the corresponding \(s\)-root is
\[
 s=s_0+h\,s_0 h_{n,j}+O(h^2).
\]
Expanding \(m/s\) gives (1). In particular when \(n=1\), the Hermite correction is zero, consistent with the source’s exact cotangent roots. For \(n=2\) the corrections have \(h_{2,j}=\pm1\).

The previously published cited finite-difference results supply the line and simplicity facts and the leading reciprocal-scaling limit. The uniform Cauchy estimate and the Hermite splitting above concern the fixed-order, growing-degree question posed in §12.2. The separate general moment-polynomial conjecture in §12.1 is outside this result.

## Lean verification and scope

The statement \(\texttt{source\_zero\_cauchy\_law}\) in RootGrid.lean uses
the actual source polynomial after the affine change above, and obtains
the finite root set from its complex root multiset. Its explicitly stated
premises are nonvanishing, degree \(p\), multiplicity one, and reality of
all roots of the rotated polynomial. These premises are supplied in
writing by KTV Proposition 2.5 and the elementary order-\(p=0\) case.
Lean verifies the exact polynomial scaling, endpoint phase identity,
uniform control on each interior angle interval, alternating signs,
construction and count of disjoint root cells, and convergence of the
empirical CDF at every real cutoff. The standard CDF characterization of
weak convergence applies because the limiting Cauchy CDF is continuous.
The written rate on a growing interval and the fixed-rank extreme
splitting supplement the formal Cauchy law. The fixed-rank result and
bulk bound leave open a uniform description for arbitrary growing ranks.
