# Same-order pattern-speed contrasts in Saturn ring seismology

The differentially rotating model of Mankovich, Dewberry and Fuller improves the RMS pattern-speed residual from 1.082 to 0.652 degrees per day on 14 high-order ring waves that were compared after fitting. It still misses the pattern-speed separation of two observed order-10 waves by about 1.196 degrees per day. The separation is invariant under a common additive rotation correction. In the alternative model fit with the low-order constraints dropped, this discrepancy increases to 1.307 degrees per day even as the RMS across the 14 waves falls to 0.516 degrees per day. [Mankovich, Dewberry and Fuller (2023)](https://doi.org/10.3847/PSJ/acc253)

## Reconstruction

Identify the plotted modes using Table 1 of the arXiv preprint, and read the residuals (model minus Cassini) from Figures 2, 9 and 15. These figures show the optimized rigid model, optimized differential model, and differential model refit after omitting the order-3, 4 and 5 constraints, respectively. The stated best-fit deep periods are 632.9, 634.8, and 634.0 minutes. The latter two wind decay depths are 0.132 and 0.140 equatorial radii. The 24 common modes with azimuthal order \(m\ge6\) are all f-modes. Ten were included in model fitting and 14 are post-fit comparisons. The same 24 waves enter every calculation. Lower-order markers are provided where visible for reference. The off-scale \((\ell,m)=(4,4)\) marker is unscored. [Preprint, Table 1 and Figures 2, 9 and 15](https://arxiv.org/html/2303.16219v1)

The extraction code reads the original rasters embedded in the PDF and calibrates the axis using its printed ticks. The identity of each marker is given by its row and color, corresponding to \(m\) and \(\ell-m\). To avoid horizontal error bars, centers are read from strips above and below each marker. Altering the strip boundaries recovers the same markers and changes a center by at most 0.0122 degrees per day. We use 0.02 per marker for the reported digitization sensitivity. This allowance represents the extraction sensitivity. The article's approximate 0.1-degree-per-day fiducial observational uncertainty and 0.3-degree-per-day likelihood setting are separate.

## Matched comparisons

All entries below are in degrees per day.

| Published model | Fitted-mode RMS | Post-fit mode RMS | Post-fit RMS after subtracting mean residual of fitted modes | Minimum RMS after allowing one additive offset per order |
| --- | ---: | ---: | ---: | ---: |
| Rigid | 1.224 | 1.082 | 1.023 | 1.027 |
| Differential | 0.416 | 0.652 | 0.445 | 0.306 |
| Differential, omit low-order constraints | 0.294 | 0.516 | 0.477 | 0.328 |

The differential model improves absolute residuals on ten post-fit waves and worsens four, all by more than the combined digitization allowance. In the alternate differential model, eleven improve and three worsen. Its smaller raw post-fit RMS partly reflects a change in the overall offset, and the main differential model has a slightly smaller post-fit RMS after subtracting each model's fitted-mode mean residual. These are post-fit comparisons within the paper's observed spectrum and model family.

## An additive correction cannot change a same-order separation

Write an inertial pattern speed as \(\Omega_{p,i}=\Omega_{\mathrm{ref}}+\omega_{\mathrm{co},i}/m_i\) with the positive prograde convention. Fixing the co-rotating frequencies, a change in the reference rotation adds a common offset to the pattern speeds. Even if an independent arbitrary offset \(c_m\) is allowed at each azimuthal order, any two residuals of that order have the same separation before and after this correction. A necessary condition for both to lie within tolerance \(\tau\) is that their separation be at most \(2\tau\). The sharp smallest worst absolute residual is half the within-order range. The midpoint offset attains it, since it gives opposite residuals of equal size at both extremes and every other residual lies between them.

For both differential models, the largest such bound occurs at \(m=10\) and uses two post-fit waves. W81.87 has \(\ell-m=1\), and W75.14 has \(\ell-m=6\). Their residuals in Figure 9 are about +0.009 and +1.205 degrees per day. Even after an arbitrary order-10 offset, at least one retains a residual of about 0.598 degrees per day, with 0.578 surviving the extraction allowance. The corresponding figure for the alternative model is 0.654, with 0.634 surviving the allowance. Each exceeds the paper's adopted 0.3-degree-per-day scale. The rigid configuration's largest bound is 2.003 at \(m=11\). Across the 18 model-by-order cases with at least two modes, an independent linear programming calculation reproduces the midpoint bounds within \(10^{-10}\).

This is a residual diagnostic for published best-fit models. A physical recalculation of rotation, structure and winds changes the co-rotating frequencies themselves. The pair therefore identifies a target for such calculations while leaving the cause of the discrepancy and any revised spin estimate open. In particular, the two waves sample different latitudes and may be sensitive to the mode calculation or assumptions about the envelope.

## Reproduction

Use Python 3, pypdf, Pillow and NumPy. The calculations are deterministic for the pinned PDF hash. The table is keyed to the published wave IDs.

```sh
curl -fL 'https://arxiv.org/pdf/2303.16219v1' -o rotation.pdf
python3 extract.py rotation.pdf --output /tmp/astr-10004-residuals.json
cmp residuals.json /tmp/astr-10004-residuals.json
python3 analyze.py /tmp/astr-10004-residuals.json --output /tmp/astr-10004-results.json
cmp results.json /tmp/astr-10004-results.json
```
