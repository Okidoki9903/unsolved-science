# Sharp conditions for the fractional-integral ratio

[Dahmani and Metakkel El Ard, 2011, §4 p. 45, Open Problem 1, equation (28)](https://web.archive.org/web/20231023014951id_/https://www.i-csrs.org/Volumes/ijopcm/vol.4/vol.4.4.5.S.11.pdf) asks for conditions on the powers in the comparison
\[
\frac{J_\alpha(f^{\delta+\beta})(t)}{J_\alpha(f^{\delta+\gamma})(t)}
\ \ge\
\frac{J_\alpha(s^\mu f^\beta)(t)}{J_\alpha(s^\mu f^\gamma)(t)}, \qquad t>0.
\tag{1}
\]
The power \(s^\mu\) is evaluated at the integration variable \(s\). The problem is reproduced as Problem 1.1 in [Meftah–Boukerrioua, 2012](https://www.researchgate.net/publication/294628148_On_open_questions_regarding_an_fractionnal_integral_inequality) and as Open Problem 1 in [NChama, 2019](https://www.researchgate.net/publication/341553039_On_open_problems_concerning_Riemann-Liouville_fractional_integral_inequality).

Write \(d=\beta-\gamma\). The source asks for conditions on the parameters without stipulating monotonicity. For fixed \(\alpha>0\), \(\mu>-1\), and arbitrary real \(\delta,\beta,\gamma\), inequality (1) holds for **every** positive continuous \(f:[0,\infty)\to(0,\infty)\) and **every** \(t>0\) if and only if
\[
d=0\quad\text{or}\quad(\mu=0\ \text{and}\ d\delta\ge0).
\tag{2}
\]
For the subclass of positive continuous **nondecreasing** functions considered in the 2012 follow-up, the corresponding sharp criterion is
\[
d\delta\ge0\quad\text{and}\quad d\mu\le0.
\tag{3}
\]
Every excluded parameter tuple in either classification admits a counterexample at \(t=1\). When \(\alpha=0\), both ratios equal \(f(t)^d\) for all real powers at every \(t>0\). For \(\alpha>0,\mu\le-1\), the two weighted integrals diverge for this function class, so their ratio as printed is undefined.

## Error in the published proposed answer

Meftah–Boukerrioua Theorem 3.1 asserts (1) for \(\alpha\ge0,\beta\ge\gamma\ge0,\delta,\mu\ge0\) and positive continuous nondecreasing \(f\). Set \(f(s)=1+s\), \(t=\alpha=\beta=\mu=1\) and \(\delta=\gamma=0\). The left ratio is \(3/2\). The right ratio is \((1/2+1/3)/(1/2)=5/3\). In their proof, (3.4) was derived for \(s\le\tau\), and (3.5) integrates that comparison over \((0,t)^2\). The exact criterion on the theorem's parameter range is \(\alpha=0\), \(\beta=\gamma\), or \(\mu=0\).

NChama's Theorem 5 gives a separate sufficient condition involving signs of differences and is compatible with the distinction between individual functions and uniformity over a specified class. The basic covariance argument used below is the classical Chebyshev integral inequality. Equivalently, the sufficient comparison is an instance of the 2011 paper's Theorem 3.1 with its \(f,h,g\) replaced by \(f^{\delta+\beta},f^{\delta+\gamma},s^\mu/f^\delta\), extending its endpoint continuity hypothesis when the resulting weighted integrals converge. The sharpness argument classifies the parameters for each fixed fractional order, including the boundary and zero-order cases.

## Proof

For \(\alpha>0\) use the finite measure \(dm(s)=(t-s)^{\alpha-1}\,ds\) on \((0,t)\). The common factor \(1/\Gamma(\alpha)\) cancels from both ratios. Since \(f\) is continuous and strictly positive on \([0,t]\), every fixed real power of \(f\) is bounded above and below by positive constants. The weighted kernel \(s^\mu (t-s)^{\alpha-1}\) is integrable: split at \(t/2\) and use \(\mu>-1\) and \(\alpha-1>-1\) at the two endpoints. The identical estimate shows divergence at \(s=0\) if \(\mu\le-1\). In particular all four integrals in (1) are finite and positive in its declared positive-order domain.

Let \(\nu\) be the probability measure proportional to \(s^\mu f(s)^\gamma\,dm(s)\), and let \(U=f^d\) and \(H=f^\delta/s^\mu\). Then (1) says
\[
E_\nu[HU]/E_\nu[H]\ \ge\ E_\nu[U],
\]
equivalently \(\operatorname{Cov}_\nu(H,U)\ge0\). The following identity holds because \(U\) is bounded and \(H\) is integrable:
\[
2\operatorname{Cov}_\nu(H,U)
=\int\!\!\int (H(s)-H(r))(U(s)-U(r))\,d\nu(s)d\nu(r).
\tag{4}
\]
When \(d=0\), \(U\) is constant and (1) is equality. When \(d>0,\delta\ge0,\mu\le0\), both factors \(f^\delta,s^{-\mu}\) are nondecreasing positive functions, so \(H\) and \(U\) are nondecreasing. When \(d<0,\delta\le0,\mu\ge0\), both factors and \(U\) are nonincreasing. The integrand of (4) is nonnegative in each case. For \(\mu=0\) and \(d\delta\ge0\), the integrand is pointwise nonnegative without a monotonicity assumption on \(f\), since \(f^\delta\) and \(f^d\) are functions of \(f\) with the same direction of monotonicity (or one is constant).

For necessity fix \(t=1\). First consider the two-level function \(f=1\) on \(L=(0,1/2)\) and \(f=M>1\) on \(R=(1/2,1)\). Define \(A_E=\int_E dm\) and \(B_E=\int_E s^\mu dm\) for \(E=L,R\). All four masses are finite and positive. The conditional means of \(H\) on the two intervals are \(A_L/B_L\) and \(M^\delta A_R/B_R\), because the constant \(f^\gamma\) cancels within each interval. Since \(U\) is constant on each interval, the covariance is exactly
\[
\nu(L)\nu(R)(M^d-1)(M^\delta A_R/B_R-A_L/B_L).
\tag{5}
\]
If \(\mu>0\), then \(B_L/A_L<(1/2)^\mu<B_R/A_R\); if \(\mu<0\) both inequalities reverse. Thus whenever \(d\mu>0\), (5) is strictly negative for \(M>1\) sufficiently near 1. Whenever \(d\delta<0\), (5) is strictly negative for sufficiently large \(M\): for \(d>0\) the upper conditional mean of \(H\) tends to zero and for \(d<0\) it tends to infinity. Each strict violation persists when the jump is replaced by a continuous nondecreasing linear ramp of width \(2\varepsilon\) centered at \(1/2\), with the function extended constantly beyond 1. Indeed the four defining integrals converge by dominated convergence, as all powers on \([1,M]\) are bounded and their common kernels are integrable. This proves necessity of both signs.

If no monotonicity of \(f\) is required, the same necessity proof applies to \(d\delta\). Whenever \(d\ne0\) and \(\mu\ne0\), use \(M>1\) close to 1 with an increasing ramp when \(d\mu>0\) and a decreasing ramp when \(d\mu<0\). For the latter, put the level \(M\) on \(L\) and 1 on \(R\); the \(U\)-difference reverses sign while the \(H\)-difference approaches the same nonzero \(A_R/B_R-A_L/B_L\). Equation (5) with the new levels again has negative sign. At \(\alpha=0\) use the defining convention \(J_0 g(t)=g(t)\), so there is no integration or endpoint singularity.

## Additional weights

If \(s^\mu\) is replaced by a fixed positive weight \(h(s)\) integrable against \(dm(s)\), set \(d\nu\) proportional to \(h f^\gamma\,dm\) and \(H=f^\delta/h\). The covariance identity remains exact, including for unbounded \(h\). Thus \(f^\delta/h\) and \(f^d\) being synchronous gives a sufficient condition for each \(f\). There is no uniform sign condition on \(\delta,\beta,\gamma\) alone if one quantifies over **all** positive continuous \(h\) and \(d\ne0\). For \(d>0\), take \(h=1+s\) and \(f\) an increasing ramp between levels 1 and \(M\) close to 1. For \(d<0\), take \(h=(1+s)^{-1}\) and again take an increasing ramp. The ratios \(A_E/B_E\), now computed with \(B_E=\int_E h\,dm\), give the same strict violations through (5). The weight in (1) is specifically a power, for which (2) and (3) give the complete sign criteria.

## Reproducing the certificate

The pinned Lean certificate, \(\texttt{Fractional.lean}\), proves the exact strict violation of the 2012 theorem by evaluating the four first-order source integrals. The theorem \(\texttt{power\_weight\_necessity}\) proves the sharp necessary conditions in (2) for two finite kernel measures on the real line. It constructs globally positive continuous ramps in both orientations, applies dominated convergence to all four moments, computes the determinant signs, and derives the exponent sign and equality of the relative half-masses. The latter equality is impossible when \(\mu\ne0\), by the formal theorem \(\texttt{power\_mass\_order}\).

For equation (28) at \(t=1\), take the measures with densities \((1-s)^{\alpha-1}\) and \(s^\mu(1-s)^{\alpha-1}\) on \(0<s<1\), and the cut \(c=1/2\). The endpoint integrability argument above establishes finiteness and integrability of the weight. The densities are strictly positive on both open halves and singletons have measure zero. The real masses of the two halves under the second measure are the integrals of the power over the same halves under the first. These facts give the kernel hypotheses in the Lean theorem. The formula comparing the four moments is the result of multiplying (1) by its two positive denominators. A positive continuous function on the real line restricts to an admissible function on \([0,\infty)\).

The written proof also supplies sufficiency, the endpoint cases and the refinement (3) for the nondecreasing subclass. For unrestricted sufficiency at \(\mu=0\), one may apply the 2011 paper's Theorem 3.1 directly with the positive continuous functions specified above. Run the repository's pinned checker with \(\texttt{python tools/lean\_check.py --require-compile <path>/Fractional.lean}\).
