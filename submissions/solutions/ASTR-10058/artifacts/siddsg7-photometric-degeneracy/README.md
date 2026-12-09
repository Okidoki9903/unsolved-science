# How much CatWISE velocity information survives free photometric zero points?

In the real CatWISE quasar release, a photometry-only test of motion along
the CMB dipole axis has an expected signal of **0.384 standard deviations**
for the primary 799,800-source sample after freeing gray and differential
zero-point dipoles. With those zero points fixed the forecast is 0.573
standard deviations. The ratio of Fisher information is 0.450. At the same
distribution of positions and photometry, an expected three standard
deviations would require 48.8 million independent sources. This is a local
precision forecast for the specified binned experiment under independent
sampling. It gives no measured astronomical velocity or significance of
the observed count dipole.

## Identification

Let m be W1 magnitude and c be W1−W2 color. For a power-law spectrum
Fν proportional to ν to the power −α, motion multiplies both band
fluxes by δ^(1+α). It thus translates m by −q(c) ln δ, where
q(c) = (2.5/ln 10)(1+α(c)), and preserves c. With the nominal W1 and
W2 passband wavelengths and Vega zero points, α(c) is affine in c.
For a fixed CMB axis, ln δ = βz + O(β²), where z is its dot product
with the direction to the source. Distinct zero points in W1 and W2
span two local shifts m→m−g and c→c−h. A fixed α makes the conditional
Doppler effect exactly collinear with the gray zero point to first
order. Indeed if the calibration model also allows a common
color-dependent magnitude shift linear in c with unrestricted
directional coefficients, it can absorb the entire power-law Doppler
shift even at finite β. Conditional on position, arbitrary
flux-independent angular completeness or an intrinsic count dipole
cannot distinguish the resulting two mark distributions. Aberration
changes the marginal rate on the sky and is absorbed by this
conditioning under a spatially common intrinsic mark law.
[Planck 2018 dipole](https://doi.org/10.1051/0004-6361/201833880) ·
[WISE magnitude calibration](https://irsa.ipac.caltech.edu/data/WISE/docs/release/All-Sky/expsup/sec4_4h.html)

For a fixed rectangular bin, the derivative of its unnormalized count
under a small negative magnitude shift is the flux of density through the
faint boundary minus that through the bright boundary. Weight that density
by q(c) for velocity. A color shift instead uses the two color boundaries.
Dividing by the bin count gives the log-count score for each shift.
Subtract each score's average over bin probabilities to condition on
membership in the full rectangle. Write the three resulting centered
mark vectors G, H and V.

The efficient mark score is R = V minus its weighted projection on
(G,H), with weights equal to bin probabilities. In the local product
model, a position-dependent calibration perturbation has score a(z)G
or b(z)H. R is orthogonal to both for every position, so allowing
arbitrary angular calibration shapes gives the same local information
as freeing their two coefficients along the velocity axis. An
unspecified common mark distribution absorbs the mean in z.
The efficient conditional Fisher information is therefore
sum((zᵢ−mean(z))²) times E(R²). This calculation also obtains the same
answer by taking the Schur complement of the two calibration parameters
in the joint Fisher matrix.

## Replay and sensitivity

The source is the 1,604,392-row Zenodo FITS release. The primary sample
uses finite W1 and W2 photometry, |b| ≥ 30°, 13.4 ≤ W1 ≤ 16.2, and
0.88 ≤ W1−W2 ≤ 1.68. Density at each face is estimated using the
photometry in a strip centered on that face. The half-width varies
from 0.02 to 0.06 mag. The table uses 0.04 mag. The primary grid has
7 magnitude × 8 color bins.

| Design | Sources | Information retained | CMB expected sigma, free zero points | Independent sources for expected 3σ |
|---|---:|---:|---:|---:|
| Primary | 799,800 | 45.0% | 0.384 | 48.8 million |
| Coarse | 799,800 | 39.0% | 0.303 | 78.6 million |
| Fine | 799,800 | 34.8% | 0.429 | 39.2 million |
| Brighter, W1 ≤ 15.8 | 462,950 | 18.2% | 0.224 | 83.3 million |

Over the 12 combinations of binning and strip width the
calibration-free signal ranges from 0.220 to 0.458 standard
deviations. For the primary design it ranges from 0.377 to 0.393.
The fitted calibration projection of the Doppler response corresponds
to 2.65 mmag gray and −0.24 mmag color shifts at the CMB speed.
Directly shifting the original photometry by equal positive and negative
steps recovers 1.03–1.05 of the projected first-order Doppler
derivative in the primary case. Gray and color leakage are each below
0.04 of a unit velocity response in these dimensionless checks, where
the injected magnitude shifts are numerically the same as the
dimensionless velocity step. These are derivative checks on the source
catalog, with the original catalog selection held fixed.

Run with Python 3.11+, NumPy and Astropy. The input file is about 390 MB.

```sh
curl -fL 'https://zenodo.org/records/8303800/files/catwise_agns_masked_final_w1lt16p5_alpha.fits?download=1' -o catwise.fits
python verify.py catwise.fits
```

The model uses independent sampled sources, a single power law within the
two bands, a spatially common rest-frame mark law, and small additive
zero-point shifts. Angular completeness can vary freely if it is
independent of magnitude and color after the fixed sample selection.
Spatially varying mark-dependent completeness, spectral curvature,
clustering and population changes require additional modeling. The
information here concerns the specified subcatalog and binned
conditional experiment. External calibration, other bands, or the
unconditioned count data can carry additional information.

[Secrest et al. source analysis](https://doi.org/10.3847/2041-8213/abdd40) ·
[Source release](https://doi.org/10.5281/zenodo.8303800) ·
[Earlier flux and spectral-index dipoles](https://doi.org/10.1140/epjc/s10052-024-12417-1) ·
[Earlier color-binned count dipoles](https://doi.org/10.1093/mnrasl/slae093)
