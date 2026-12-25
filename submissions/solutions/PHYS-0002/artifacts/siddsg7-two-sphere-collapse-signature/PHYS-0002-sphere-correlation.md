# Orientation contrast for a two-sphere collapse-noise test

December 1, 2026 · PHYS-0002

Mass-proportional continuous spontaneous localization predicts a cross-correlation between the forces on two nearby test masses. For two identical uniform spheres, the difference between the transverse and longitudinal force cross-spectra gives a distance-dependent prediction. When the sphere radius equals the collapse correlation length \(r_c\), the largest calculated contrast is **73.77%** of one sphere’s collapse-force auto-spectrum at center separation **\(2.209r_c\)**. The point-particle result is **73.58%** at **\(2r_c\)**. This extends the two-particle diffusion calculation to the two force orientations and retains each sphere’s finite mass distribution. [Two-nanosphere CSL model](https://arxiv.org/html/2604.21705v1#A1.SS2) · [Mechanical force-noise context](https://arxiv.org/abs/2002.09782)

| Sphere radius | Separation at largest contrast | Contrast as a fraction of the single-sphere CSL auto-spectrum | Contrast with at least \(0.5r_c\) surface gap |
| ---: | ---: | ---: | ---: |
| Point-particle limit | \(2.000r_c\) | 0.73576 | — |
| \(0.5r_c\) | \(2.051r_c\) | 0.73589 | 0.73589 |
| \(r_c\) | \(2.209r_c\) | 0.73768 | 0.71328 |
| \(1.5r_c\) | \(3.000r_c\) | 0.68404 | 0.54502 |
| \(2r_c\) | \(4.000r_c\) | 0.55561 | 0.40599 |
| \(3r_c\) | \(6.000r_c\) | 0.38604 | 0.27067 |

Around \(R=1.136r_c\), the stationary maximum reaches the contact boundary. Beyond it, in the radii scanned, the greatest contrast occurs at the smallest allowed separation. At \(R=r_c\) and the optimum separation, the longitudinal cross-spectrum is **−0.371** and the transverse cross-spectrum is **+0.367**, both in units of the single-sphere CSL auto-spectrum. Subtracting the two cross-spectra cancels any isotropic contribution with identical force calibration. Directional environmental correlations could also give a contrast. These values describe a particular stochastic collapse model and idealized masses. They provide no measured collapse rate or derivation of Born’s rule.

## Calculation

Work in units of \(r_c\) and define \(F(x)=3j_1(x)/x\), the normalized uniform-sphere form factor. The Fourier radial weight is \(w(k)=k^4e^{-k^2}F(kR)^2\). The angular factors in the longitudinal and transverse cross-spectra are respectively \(j_0(kd)-2j_1(kd)/(kd)\) and \(j_1(kd)/(kd)\). Their difference is \(j_2(kd)\), which gives the normalized orientation contrast

\[
\frac{S_\perp-S_\parallel}{S_0}
=3\frac{\int_0^\infty w(k)j_2(kd)\,dk}{\int_0^\infty w(k)\,dk}.
\]

The point-particle longitudinal kernel is \((1-d^2/2)e^{-d^2/4}\) and the transverse kernel is \(e^{-d^2/4}\). Direct differentiation gives the maximum contrast \(2/e\) at \(d=2\). For finite spheres I scanned stationary points and the minimum allowed separation in an interval extending 14 correlation lengths beyond the minimum. A Gaussian real-space bound limits the contrast beyond the scanned intervals to less than \(1.9\times10^{-16}\) of \(S_0\) over the table and larger radii tested. The stationary-point search is numerical.

For large spheres with fixed surface gap \(g=(d-2R)/r_c\), the leading contrast is

\[
\frac{S_\perp-S_\parallel}{S_0}
\sim \frac{3\sqrt\pi}{4}\frac{r_c}{R}\operatorname{erfc}(g/2).
\]

To obtain this limit, put \(\rho=R/r_c\) and use the overlap density of the two sphere interiors in the real-space Gaussian Hessian. The density of the dimensionless distance \(s\) between independent interior points is \(3s^2\rho^{-3}(1-s/(2\rho))^2(1+s/(4\rho))\). At fixed \(t=2\rho-s\), it approaches \((9/2)t^2\rho^{-3}\). The leading angular integral from near opposite directions makes the transverse term vanish at order \(\rho^{-5}\). The leading longitudinal term, in point-mass auto-spectrum units, is \((9/8)\rho^{-5}\int_0^\infty t^2[1-(g+t)^2/2]e^{-(g+t)^2/4}\,dt\). Two integrations by parts give \(-(9/2)\rho^{-5}\sqrt\pi\operatorname{erfc}(g/2)\). The same-mass single-sphere auto-spectrum is \(6\rho^{-4}[1-2\rho^{-2}+(1+2\rho^{-2})e^{-\rho^2}]\) in these units. At \(R=256r_c\), the numerical coefficient of \(r_c/R\) is 1.32643 at zero gap, approaching the limit 1.32934. The numerical coefficients agree with the large-radius limit within 0.52% at each gap tested from zero through \(2r_c\).

## Reproduction

The numerical bundle includes Fourier quadrature, independent real-space Gaussian averaging, and a real-space calculation with the angular integral done analytically. Across 480 scalar comparisons, the largest discrepancy was \(6.7\times10^{-14}\) in point-particle auto-spectrum units. The independent analytic control recovers the point-particle peak and the most negative point-particle longitudinal correlation.

```sh
python sphere_correlation.py reproduced.json
python plot.py reproduced.json reproduced.png
```

The calculation used Python 3.12, NumPy 2.2.6 and SciPy 1.15.3. Plotting uses Matplotlib. `results.json` contains the gap scans and the full numerical checks.
