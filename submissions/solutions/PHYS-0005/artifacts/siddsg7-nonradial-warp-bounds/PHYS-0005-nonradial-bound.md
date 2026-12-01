# PHYS-0005 · Sharp Alcubierre energy bound without radial symmetry

For an Alcubierre shape equal to one in a ball of radius \(R\) and zero beyond a concentric ball of radius \(S>R\), allowing the wall profile to vary with direction can reduce the integrated negative energy. With \(S=2R\), the sharp infimum is **13.66% lower** than the best radial profile. A nonzero lower bound on the negative-energy magnitude remains at every fixed finite \(S>R\).

The calculation applies to the unit-lapse flat-slice Alcubierre metric with a shift in one spatial direction. The negative energy is measured by observers normal to those slices. Related catalog contributions establish the generic density identity and the optimal radial wall. This calculation retains the spherical inner and outer boundaries and removes the radial-profile restriction. [Lobo and Visser](https://doi.org/10.1088/0264-9381/21/24/011) · [Catalog radial result](https://github.com/Okidoki9903/unsolved-science/blob/main/submissions/solutions/PHYS-0005/nathanielshorb-sharp-spherical-wall-bound.json)

## Sharp bound

In geometrized units, write the metric as

\[
ds^2=-dt^2+(dx-vf\,dt)^2+dy^2+dz^2.
\]

On a spatial slice centered at the bubble, the Eulerian density is \(\rho=-v^2[(\partial_y f)^2+(\partial_z f)^2]/(32\pi)\). Define \(\mathcal N=-\int\rho\,d^3x\). Its infimum over smooth shapes satisfying the support constraints is

\[
\inf_f \mathcal N
=\frac{v^2}{8}\int_{-R}^{R}
  \frac{dx}{\log[(S^2-x^2)/(R^2-x^2)]}.
\]

The density penalizes transverse gradients. Fix \(x\), and set \(a=\sqrt{R^2-x^2}\) and \(b=\sqrt{S^2-x^2}\) for \(|x|<R\). Along each transverse ray, \(f\) falls from one at \(a\) to zero at \(b\). Weighted Cauchy–Schwarz gives

\[
\int_a^b (\partial_\varrho f)^2\varrho\,d\varrho
\;\ge\;
\frac{1}{\int_a^b d\varrho/\varrho}
=\frac{1}{\log(b/a)} .
\]

The angular derivative adds nonnegative energy. Integrating over directions and slices yields the stated lower bound. The log profile \(f=\log(b/\varrho)/\log(b/a)\) on each annulus, extended by the prescribed constants and by zero on \(|x|\ge R\), meets the bound in the class with square-integrable weak transverse derivatives. This profile is piecewise smooth. Its nonzero radial derivative on each annulus does not match the constant interior at the boundary, so a globally smooth profile cannot attain the bound when \(v\ne0\).

To approach the bound with smooth profiles, construct the annular minimizer for inner radius \(R+\epsilon\) and outer radius \(S-\epsilon\). Convolve it on the spatial slice with a nonnegative, smooth, mass-one mollifier supported in a ball of radius \(\epsilon\). The result equals one through \(R\) and vanishes from \(S\) outward. Transverse derivatives commute with convolution, and convolution does not increase their squared \(L^2\) norm. The relaxed minimum is continuous in the two radii. The lower bound and the smoothed upper sequence therefore have the same limit.

## Numerical and asymptotic checks

The best radial value is \(v^2RS/[12(S-R)]\). The table divides both values by \(v^2R\).

| Outer-to-inner radius \(S/R\) | Arbitrary profile | Radial profile | Reduction |
|---:|---:|---:|---:|
| 1.01 | 8.415581 | 8.416667 | 0.013% |
| 1.10 | 0.910482 | 0.916667 | 0.675% |
| 1.50 | 0.233586 | 0.250000 | 6.566% |
| 2.00 | 0.143900 | 0.166667 | 13.660% |
| 5.00 | 0.067679 | 0.104167 | 35.028% |
| 10.00 | 0.048877 | 0.092593 | 47.213% |

Two quadratures, one using an endpoint-regularizing exponential change of variables, agree to the reported precision. Direct annular integration verifies the per-slice cost. Smooth transverse profiles with progressively shorter transition ramps approach that cost, and the mollification argument establishes sharpness in the full smooth class.

For \(S-R\ll R\), both bounds have the same leading term \(v^2R^2/[12(S-R)]\). At large \(S/R\), the unrestricted value is asymptotic to \(v^2R/[8\log(S/R)]\). These follow by dominated convergence in the one-dimensional integral. The result optimizes this exact metric family with prescribed spatial support and leaves the quantum-energy-inequality question open.

## Reproduce

```sh
python -m pip install -r requirements.txt
python warp_bound.py replay.json
diff results.json replay.json
```
