# PHYS-0005 · Sharp Alcubierre wall bound with a pointwise density cap

The least integrated negative energy can be calculated when the magnitude of the local Eulerian density is capped. For an outer radius twice the inner radius, a transverse-gradient cap 10% above its minimum raises the sharp energy cost by **1.13%** relative to the uncapped nonradial wall. When the outer radius is five times the inner radius, the same relative cap raises the cost by **15.20%**. The calculation uses the unit-lapse, flat-slice, one-direction Alcubierre shift and the same spherical inner and outer boundaries. [Eulerian energy density in the Alcubierre geometry](https://doi.org/10.1088/0264-9381/21/24/011)

## Sharp infimum

Let the shift profile be one inside radius \(R\) and zero beyond radius \(S\). In geometrized units with \(v\ne0\), imposing \(|\rho|\le v^2 q^2/(32\pi)\) is equivalent to \(|\nabla_\perp f|\le q\). Smooth profiles are feasible exactly when \(q(S-R)>1\). On any radial ray in the central transverse plane, the change in \(f\) over the wall is one over a length of \(S-R\). Equality would require a nonzero constant derivative along the entire wall, which conflicts with smoothness where the wall meets the constant regions.

For \(|x|<R\), set \(a=\sqrt{R^2-x^2}\) and \(b=\sqrt{S^2-x^2}\). Along each transverse ray write \(h=-\partial_r f\), so \(\int_a^b h\,dr=1\). The minimum of \(\int_a^b r h^2\,dr\) subject to \(|h|\le q\) is attained on the ray by
\[
h_*(r)=\min(q,C/r)
\]
with \(C>0\) chosen to satisfy the integral. Indeed, \(h_*\) minimizes \(rh^2-2Ch\) over \([-q,q]\) at every radius, and the linear term integrates to the same value for every feasible profile. The gap \(b-a\) is smallest at \(x=0\), so the slice problem is feasible everywhere under the strict condition above.

If \(q a\log(b/a)\ge1\), the cost \(e(a,b;q)\) is \(1/\log(b/a)\). Otherwise, put \(r_0=C/q\) and solve the strictly increasing scalar equation
\[
q\,[r_0-a+r_0\log(b/r_0)]=1.
\]
Then the cost is
\[
e(a,b;q)=q^2\left[\frac{r_0^2-a^2}{2}+r_0^2\log(b/r_0)\right].
\]
The sharp smooth infimum of \(-\int\rho\,d^3x\) is \(\frac{v^2}{16}\int_{-R}^{R}e(a,b;q)\,dx\). Dropping the nonnegative angular derivative and integrating the ray bound proves the lower bound. The rotationally symmetric profile obtained by integrating \(h_*\) in each plane achieves that energy in the relaxed class. Choose zero on the planes \(|x|>R\). Its bounded weak transverse gradient is sufficient for the energy even if the profile jumps in \(x\).

To approach the infimum with a smooth profile that obeys the exact support and cap, construct the relaxed solution with inner radius \(R+\epsilon\) and outer radius \(S-\epsilon\). The strict margin in \(q(S-R)>1\) allows this for small \(\epsilon\). Convolve in all three coordinates with a nonnegative unit-mass smooth kernel supported within radius \(\epsilon\). The support and plateau are then exact. Convolution preserves the gradient cap and can only decrease the squared \(L^2\) norm of the transverse gradient. The tightened-radius bound tends to the original bound by dominated convergence, since the slice costs are bounded by \(q^2 b^2/2\).

## Numerical checks

Here \(\eta=q(S-R)\) is the gradient cap relative to the infimum feasible value. Energies are in units of \(v^2R\).

| \(S/R\) | Uncapped | \(\eta=1.01\) | \(\eta=1.1\) | \(\eta=2\) |
|---:|---:|---:|---:|---:|
| 2 | 0.143900 | 0.147886 | 0.145524 | 0.143913 |
| 5 | 0.067679 | 0.082400 | 0.077964 | 0.068334 |
| 10 | 0.048877 | 0.070551 | 0.065431 | 0.051916 |

The code independently integrates the fitted ray profile at representative radii, checks monotonicity in the cap, and splits the outer quadrature at the points where the cap becomes active. This is a classical pointwise density constraint. A quantum energy inequality would instead impose a sampling constraint along an observer trajectory and requires a separate analysis.

Reproduce with Python 3.12 and SciPy 1.15.3 by running `python density_cap.py capped_results_replay.json` from the archive directory.
