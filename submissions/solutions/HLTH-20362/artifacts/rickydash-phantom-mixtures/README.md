# What fat–water MRI phantoms can identify from signal magnitude

At five held-out sites, a spectral correction calibrated on two mixture vials at a sixth site reduced fat-fraction error from **2.576 to 1.378 percentage points**. A fixed correction from the published room-temperature model reached **1.365 points**, and the dataset authors’ released reconstruction reached **1.210 points**. The measured advantage is over the uncorrected spectrum. The experiment used a single oil–water phantom with nominal construction fractions. [Original multi-site study](https://doi.org/10.1002/mrm.26228) · [Hernando et al. public data](https://zenodo.org/records/48266) · [Temperature correction](https://doi.org/10.1002/mrm.24951)

![Calibration profiles, results on held-out scanners and measured fat fraction estimates](phantom-validation.png)

## Why pure vials leave a parameter unidentified

Let the complex fat spectrum be $F(t)=\sum_j a_j e^{i2\pi\nu_j t}$. A common frequency shift multiplies it by $e^{-i2\pi\delta t}$. For water fraction $1-f$ and fat fraction $f$, the fitted magnitude is

$$
M(t)=A e^{-R_2^*t}\left|(1-f)+fF(t)e^{-i2\pi\delta t}\right|.
$$

For pure water, $f=0$ removes the fat term. For pure oil, $f=1$ places the phase multiplier outside the modulus and its magnitude equals one. Neither pure vial can identify this shift, even with perfect magnitude measurements at many echo times. Interference between components in a mixture can convey information about the shift. For eight measured pure-vial curves the fitted sum of squared errors varies by only $4.1\times10^{-16}$ across the entire shift grid. For eight mixed-vial curves the fitted shift is 0.09424 ppm. Its value can also absorb spectral-model or reference-fraction errors.

## Held-out scanner test

The original CC0 release contains 28 six-echo acquisitions from six sites, each with two magnets at nominal fields of 1.5 and 3 T and two protocols. Site 1 also acquired scans on a subsequent visit. Only its first visit and the **5.3% and 41.3%** reference mixtures determine the fit. At the five external sites the evaluation excludes both calibration fractions and the 100% vial. It includes eight other vial fractions, two magnets and two protocols per site, for **160 external curves**. Another 32 curves come from the later visit to Site 1.

| Method | Five-site RMSE (pp) | Five-site MAE (pp) | Later Site 1 RMSE (pp) |
| --- | ---: | ---: | ---: |
| Uncorrected spectrum | 2.576 | 1.669 | 2.696 |
| Published fixed room-temperature shift | 1.365 | 0.963 | 1.391 |
| Shift estimated from the two mixtures | 1.378 | 0.971 | 1.422 |
| Released per-pixel reconstruction, region median | 1.210 | 0.953 | 1.311 |

The learned shift improved on the uncorrected spectrum at all five external sites. Resampling whole sites gives a descriptive 95% interval of 0.881–1.522 points for the 1.198-point reduction. The two-sided exact sign-flip probability is 0.0625 under site exchangeability. Compared with the published fixed shift, the estimated *reduction* is −0.0127 points with interval −0.0382 to +0.0100. Changing mask radius or using a median magnitude produced similar results. Masks use mean magnitude images. Vial identities use the order of region medians in the released fat-fraction maps, so evaluation is conditional on identity. Site and vial exclusions were built into the numerical calibration, while the overall investigation was exploratory.

The calculation fits amplitude and decay independently for each curve, with $0\leq f\leq0.60$ and $0\leq R_2^*\leq300$ per second. The 100% vial is used only in the pure-vial shift test. Individual fat peak spacings and amplitudes are fixed, and the physical conversion from ppm to frequency uses each acquisition's recorded magnetic field.

## Why signal residuals alone cannot choose the right solution

For the nominal 51.4% vial at site 2, 1.5 T, protocol 1, the fixed room-temperature model has fitted fractions of 53.5367% and 59.1064% at two local minima. Their normalized squared residuals are 0.0031864 and 0.0003221, respectively. The second residual is 9.89 times smaller, while its absolute departure from the nominal fraction grows from 2.14 to 7.71 percentage points. An independently searched grid and two local search methods reproduced this alternative. It is enough to exhibit the two fits for this comparison. Their existence gives no global-optimality guarantee and does not identify which physical model discrepancy caused the effect. [Prior work on magnitude ambiguity](https://pmc.ncbi.nlm.nih.gov/articles/PMC6593794/)

The workshop behind HLTH-20362 includes quantitative MRI and phantom metrology among its themes. This test supplies a specific calibration criterion under that scope. The nominal fractions have no independent chemical assay or uncertainty certificate here. Results on one phantom in head coils do not establish performance on patients, torso coils or clinical diagnostic thresholds. Earlier catalog contributions describe why pooled errors or synthetic benchmarks can be misleading. [Workshop](https://doi.org/10.1002/mrm.70055) · [Multi-site reporting audit](https://github.com/Okidoki9903/unsolved-science/pull/1819) · [Benchmark audit](https://github.com/Okidoki9903/unsolved-science/pull/3520)

## Reproduction

The first script verifies and extracts the original 183 MB archive, checks all 28 scan hashes, identifies the vial regions, estimates the correction, evaluates held-out scans, and runs an independent fit audit. The audit compares 259,812 original complex samples and 840 fitted cases. The search uses 29,161 grid points per case plus local refinements. The second script generates the figure. Full per-vial predictions and site-level errors are written under `rerun/results`.

```sh
python -m pip install -r requirements.txt
python reproduce.py cache rerun
python figure.py rerun
```

Use Python 3.13 and a CPU. The calibrated-parameter checks allow small cross-platform optimization differences. A download from an empty cache needs network access to Zenodo. The committed benchmarks and figure derive from a complete original-archive replay.
