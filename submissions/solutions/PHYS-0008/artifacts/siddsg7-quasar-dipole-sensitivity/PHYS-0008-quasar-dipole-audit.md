# Fine-structure constant dipole in calibrated quasar measurements

December 1, 2026 · PHYS-0008

I reconstructed 29 published absorption measurements across 13 quasar sightlines and tested the direction of the historical fine-structure constant dipole. With a free sky-wide offset and a covariance model for shared calibration errors, the fitted signed amplitude was **−5.29 ± 2.95 ppm**. Its 95% interval is **[−11.07, +0.49] ppm**. The historical **+10.2 ppm** amplitude lies **5.25 standard errors** above the fit along this fixed direction. Adding two illustrative 2 ppm uncertainty components reduces that gap to **3.83 standard errors**. Fitting all three dipole coefficients freely gives **(p=0.17)** against zero for the shared-error model. [Historical dipole, Table 2](https://arxiv.org/abs/1202.4758) · [Calibrated compilation, Section 5.3](https://arxiv.org/abs/2112.05819)

| Error model, with a free offset | Dipole amplitude and 1σ error | Difference from +10.2 ppm |
| --- | ---: | ---: |
| Independent reported errors | −5.32 ± 2.88 ppm | 5.39σ |
| Shared calibration sensitivity | −5.29 ± 2.95 ppm | 5.25σ |
| Shared calibration plus 2 ppm per sightline and 2 ppm per instrument | −6.84 ± 4.45 ppm | 3.83σ |
| Shared calibration and a free linear redshift term | −5.84 ± 3.30 ppm | 4.86σ |

These fits hold the historical axis at right ascension 17.4 hours and declination −58°. With the alternative historical axis at 17.3 hours and −61°, the data put its published +9.7 ppm amplitude 5.18 standard errors above the fit. A grid spanning the published marginal one-standard-error ranges in direction, using the lower historical amplitude of 8.3 ppm, gives minimum discrepancies of 4.36 and 3.30 standard errors in the two correlated models. This grid varies the historical template. The quoted distances measure conditional fit discrepancies and do not incorporate the original survey’s joint parameter likelihood. Some recalibrated measurements use archival spectra, so this is a test of a fixed claim on a better-calibrated compilation. [Historical models and angular uncertainties](https://arxiv.org/abs/1202.4758)

HE 0515−4414 lies roughly 78° from the historical pole. Even so, deleting it removes **65%** of the fixed-axis amplitude information when the offset is free, because those precise measurements help anchor the offset. Removing this entire sightline gives a **4.17σ** discrepancy under the shared-error model. Across all 13 leave-one-sightline-out fits, the weakest discrepancy is **4.10σ**. With the direction unrestricted, the simultaneous 95% upper bound on dipole magnitude is **18.54 ppm**, increasing to **21.26 ppm** with the added systematic terms. The sample contains no sightlines within roughly 43° of either historical pole, which limits the inference about other directions. [Geometry and comparison with the archival result](https://arxiv.org/abs/2112.05819)

For another sensitivity check, I allowed each sightline or instrument to introduce an arbitrary fixed additive bias of bounded magnitude. Under the shared calibration covariance, the +10.2 ppm template first enters the two-sided 95% amplitude interval when the allowed bound reaches **3.21 ppm per sightline**, **4.04 ppm per instrument**, or **1.79 ppm each** when both sets of biases are allowed. These are worst-case perturbations of this estimator. The data do not provide evidence for those specific bias patterns.

## Data and reproduction

The measurement CSV has 11 observations from the Zn/Cr erratum, 9 from Evans and colleagues, 6 from Subaru and 3 instruments observing the absorber at redshift 1.1508 toward HE 0515−4414. Coordinates come from the observing tables and SIMBAD for J1551+1911. The three HE measurements reproduce the published pooled central value of −0.62 ppm. Directly combining all 29 rows with independent quadrature uncertainties gives **−0.423 ± 0.627 ppm**, compared with the published **−0.51 ppm** and approximately **0.64 ppm** combined uncertainty. Those weighting results are distinct. The directional analysis uses the original 29-row inputs and its explicitly specified covariance. [Zn/Cr observing table](https://academic.oup.com/view-large/46421272) · [Zn/Cr erratum](https://doi.org/10.1093/mnras/stw2535) · [Evans et al., Table 2](https://arxiv.org/abs/1409.1923) · [Murphy and Cooksey, Tables 1 and 2](https://arxiv.org/abs/1708.00014) · [J1551+1911 astrometry](https://simbad.idia.ac.za/simbad/sim-id?Ident=%407952075) · [HE 0515 UVES](https://doi.org/10.1093/mnras/stw2543) · [HE 0515 HARPS](https://arxiv.org/abs/2008.10619) · [HE 0515 ESPRESSO](https://arxiv.org/abs/2112.05819)

I fit the signed fixed-axis model by generalized least squares. The shared calibration model includes the tabulated signed covariance contribution for J0120+2133 and takes half the product of systematic uncertainties as covariance for measurements sharing an Evans spectrum. That half-correlation is a sensitivity assumption because the underlying covariance is unavailable here. The extra-floor model also raises it to one and adds independent Gaussian shifts shared within each sightline and within each instrument. The signed worst-case bias calculation uses the sum of the absolute generalized least-squares coefficient weights after grouping by sightline or instrument. In 20,000 simulated datasets from the extra-floor model, the reported 95% interval covered the injected amplitude 94.875% of the time. The replay uses Python 3.12, NumPy 2.2.6 and SciPy 1.15.3.

```sh
python fit_dipole.py . reproduced.json
```
