# Opposite-azimuth checks on the IBEX ribbon radius

At the three lowest IBEX-Hi energies, the mean fitted radius change from 2009–2011 to 2017–2019 is between **−0.12° and +0.98°** across the two viewing directions. In the same maps, the change after pairing opposite azimuths has substantial structure. After subtracting each viewing direction's own best-fitting circle change, the paired residual profiles have RMS **2.40°–5.90°**. The two viewing directions disagree with each other at **3.48°–5.51°** RMS on the same paired azimuths. The comparable differences from the archived pixel maps are **3.11°–5.04°** RMS. The large profile residuals are descriptive features of the reconstructed maps. Their view sensitivity matters if they are used to discriminate among source models. [Swaczyna, Dayeh and Zirnstein (2023)](https://doi.org/10.3847/1538-4365/accf0f) · [Archived maps and covariances](https://doi.org/10.5281/zenodo.7683357).

| Energy | Pairs, both views | Ram mean paired change | Anti-Ram mean paired change | Ram shape residual RMS | Anti-Ram shape residual RMS | Between-view profile difference RMS |
|---|---:|---:|---:|---:|---:|---:|
| 0.71 keV | 35 | +0.68° ± 0.84° | −0.11° ± 0.86° | 3.89° | 5.12° | 4.87° |
| 1.11 keV | 35 | −0.11° ± 0.56° | +0.59° ± 0.78° | 2.40° | 5.90° | 5.51° |
| 1.74 keV | 34 | +0.48° ± 0.70° | +0.98° ± 0.81° | 4.11° | 3.89° | 3.48° |

Mean-change uncertainties are conditional first-order propagation of the full harmonic covariance matrices. Each annual map has equal weight. The propagation assumes independent annual coefficient errors within a view and holds the selected pairs and location of each quadratic peak fit fixed. It covers local statistical errors in the mean and gives no significance level for the shape comparisons. No covariance between views is assumed or estimated.

## Circle geometry

Let the reference axis be the unit vector (a) and let (t_	heta) be a unit tangent at azimuth (	heta) about (a). A direction at radius (r) is (acos r+t_	hetasin r). A circular ribbon of radius (R) centered at unit vector (b) crosses this ray when
[
(acdot b)cos r+(t_	hetacdot b)sin r=cos R.
]
With (D_	heta=sqrt{(acdot b)^2+(t_	hetacdot b)^2}), one crossing near the fitted ribbon is
[
r(	heta)=operatorname{atan2}(t_	hetacdot b,acdot b)+arccos(cos R/D_	heta).
]
The other azimuth reverses the tangent term. Thus their mean is exactly (arccos(cos R/D_	heta)), with the tilt entering only through (D_	heta). Write (delta) for the separation of the axes. Since (cosdeltale D_	hetale1), the magnitude by which remapping one circle can shift the paired mean from (R) is bounded by (lvertarccos(cos R/cosdelta)-R
vert) for the small offsets and radii tested here. The two-epoch sum of these bounds is at most **0.054°** in the 12 comparisons. The saved profiles subtract the complete paired-circle prediction rather than only a constant or linear approximation.

Earlier work estimated circle geometry, azimuth-dependent width, and ellipse parameters. Here opposite-azimuth sampling puts an exact bound on the apparent radial change from center movement, and the Ram and anti-Ram profiles provide separate checks on the residual shape. Comparing a physical model with these profiles would require synthetic maps through both viewing geometries, with the separation and peak measurements replayed. [Zirnstein et al. (2023), model and circle comparisons](https://doi.org/10.3847/1538-4357/acc577) · [Dayeh et al. (2023), azimuth profiles](https://spacephysics.princeton.edu/sites/g/files/toruqf1376/files/documents/Dayeh_2023_ApJ_952_19.pdf) · [Noh et al. (2026), ellipse fits](https://collaborate.princeton.edu/en/publications/global-characteristics-of-the-ibex-ribbon-and-its-temporal-variat/).

## Sampling and replay

The fixed ecliptic axis is longitude 218.33°, latitude 40.38°, from the Dayeh data release. Sample azimuths every 5° and radii from 56° to 98° in increments of 0.5°. For each view, energy and era, find the interior maximum of the average flux profile along each ray. Refine it with the quadratic through the maximum and adjacent grid points. Compare only azimuth pairs for which both endpoints have interior peaks in both eras and both views. Estimate each free circle with equal weight per sampled azimuth. The second measurement interpolates the archived 6° pixel maps periodically in longitude, then applies the same peaks and common coverage rule. The analysis covers ESA 2–4 and uses the same years in every band. [Dayeh et al., IBEX Data Release 15](https://ibex.princeton.edu/DataRelease15).

On all 36 annual maps the archived basis matrix applied to the archived coefficients recovers the pixel fluxes within 0.00360 in the archived flux units. The real harmonic signs agree with the archived basis. The independent geometric checks cover 288 synthetic circle crossings and their antipodal means. The underlying harmonic decomposition uses a regularized ribbon/background separation, and changing peak estimators, separation or viewing configurations can change the residual profiles. The cause of the ribbon remains open.

Use Python 3.12, NumPy and SciPy. Download the two public archives into a directory of your choice. The script checks the archived SHA-256 digests before reading. Results with a different BLAS may vary in the final printed digits.

```sh
curl -fL https://zenodo.org/api/records/7683358/files/hvset_tabular_ram_cg.zip/content -o ram.zip
curl -fL https://zenodo.org/api/records/7683358/files/hvset_tabular_antiram_cg.zip/content -o anti.zip
python3 -B verify.py . > replay.json
```
