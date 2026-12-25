# JuMBO 24 radio astrometry and centroid sensitivity

The six points in Rodríguez et al. (2025) Figure 2 include an epoch near 2016.69 that is absent from the cited 2024 astrometry table. Recovering the six measurements from the original PDF vectors gives an eastward motion of **0.991 ± 0.946 mas/yr** and northward motion of **0.663 ± 1.025 mas/yr** for a common radio centroid. The estimated transverse speed relative to Orion depends materially on whether the 6.1 and 10 GHz measurements share the same centroid. The motion analysis alone leaves the component masses and gravitational binding undetermined.

## Reconstruction

The 2024 journal article gives three astrometric positions in Table 1. The 2025 paper gives two more and refers to four earlier positions. Its Figure 2 makes the sixth position recoverable. The archived arXiv v1 source contains separate PDF plots for right ascension and declination. The script decodes their vector paths and uses the labeled ticks as an affine calibration. It uses the midpoint between the two error-bar endpoints for each error length. For the five cross-check rows the largest differences from the printed tables are 0.0052 year, 0.0000030 seconds of right ascension, and 0.000030 arcseconds of declination in the centers. [2024 journal article, Table 1 and §3.2](https://doi.org/10.3847/2041-8213/ad18ac), [2025 journal article, Table 1 and Figure 2](https://doi.org/10.3847/1538-4357/adceaa), [arXiv v1 source archive](https://arxiv.org/src/2504.15519v1)

The sixth mark is approximately **2016.687**, at **05h35m19.50520s ± 0.00100s**, **−05°23′39.7300″ ± 0.0220″**. Its frequency and observing project are unspecified in the cited tables. The 2025 Table 1 right ascension footnote gives a prefix of 05h19m. We use 05h35m, which agrees with the 2024 table and both figures in the 2025 analysis. Declination increases northward, so the tabulated positive arcsecond magnitude enters the fit with a minus sign. Right ascension seconds are converted into milliarcseconds east using the cosine of the field declination.

The 2025 text reports east **+1.01 ± 0.94** and north **+0.66 ± 1.03** mas/yr. Our six-point weighted reconstruction differs by 0.019 and 0.003 mas/yr, respectively. Measuring the dashed vector segments themselves gives **+0.840** east and **+0.663** north. The plotted east line therefore has a different slope from both the stated value and the fit to the plotted points. Independently, fitting the three 2024 table rows with that paper's 10 mas quadrature floor gives **−0.062 ± 2.823** east and **+3.063 ± 2.549** north, compared with the paper's **+1.8 ± 2.8** east and **−3.0 ± 2.5** north. The stated errors are consistent with the calculation, while the central values differ. The origin of either discrepancy remains unestablished. [2024 journal article, Table 1 and §3.2](https://doi.org/10.3847/2041-8213/ad18ac), [2025 paper, §3.1 and Figure 2](https://arxiv.org/html/2504.15519v1)

## Motion and frequency

| Observations and fit | East (mas/yr) | North (mas/yr) | Maximum speed in joint 95% ONC ellipse (km/s) |
| --- | ---: | ---: | ---: |
| Six figure points, common intercept | 0.991 ± 0.946 | 0.663 ± 1.025 | 7.44 |
| Six figure points, common intercept, 10 mas floor | 1.054 ± 1.354 | 0.766 ± 1.397 | 9.29 |
| Five table points, common intercept | 0.807 ± 0.961 | 0.609 ± 1.065 | 7.55 |
| Five table points, one intercept per band | −0.013 ± 2.195 | 2.677 ± 1.855 | 15.39 |
| Five table points, one intercept per band, 10 mas floor | 0.000 ± 2.487 | 2.563 ± 2.200 | 16.68 |
| Five table points plus 2016.69 assigned 6.1 GHz, one intercept per band | −0.534 ± 2.073 | 2.626 ± 1.853 | 15.62 |
| Five table points plus 2016.69 assigned 10 GHz, one intercept per band | 1.546 ± 1.539 | 2.152 ± 1.557 | 12.62 |

Each coordinate is fitted by inverse-variance weighted least squares with a common motion and either one or two intercepts. A free offset between the bands can represent an instrumental offset or a change in the relative contributions to the unresolved source. The five known-band points estimate a 10-minus-6.1 GHz offset of **+10.58 ± 25.48 mas east** and **−26.51 ± 19.48 mas north**. These are sensitivity fits with unconstrained coordinate offsets. The unknown frequency of the sixth epoch is treated by two illustrative assignments. This exercise does not measure the actual frequency or show that an offset exists.

For the speeds we subtract the reported motion of the Orion Nebula Cluster (ONC) radio stars, propagate its stated errors, and maximize the speed over the simultaneous two-coordinate 95% Gaussian ellipse at a fixed distance of 388 pc. The calculation assumes independent Gaussian errors in both coordinates, takes the stated errors as known, and omits epoch covariance, annual parallax, orbital motion, and distance uncertainty. The joint ellipse is a different statistical quantity from the study's approximate per-axis three-standard-error scale. [Orion cluster reference motion](https://doi.org/10.3847/1538-4357/834/2/139), [2025 paper, §3.1](https://arxiv.org/html/2504.15519v1)

## Sharp sensitivity to changing component flux

For two unresolved components at fixed projected separation $s$ along a coordinate, the first moment of their combined emission has a shift $s f_i$ in epoch $i$, where $f_i$ is the fraction emitted by the component in the positive direction. This ideal centroid model assumes point sources measured with the same centered beam. In a weighted slope fit, put $z_i=t_i-\bar t$, with the time mean computed within each band when intercepts differ. The slope is a linear combination of positions with coefficients $h_i=w_i z_i/\sum_j w_j z_j^2$. The coefficients sum to zero, and changing fractions produce a slope bias of $s\sum_i h_i f_i$. Over fractions in an interval of width $d$, its sharp absolute maximum is $|s|d\sum_i |h_i|/2$. Assigning the upper endpoint to positive $h_i$ and the lower endpoint to negative $h_i$ attains it. Interchanging the endpoints attains the opposite sign.

The six-point common-centroid east fit has $\sum_i |h_i|/2=0.0873$ yr⁻¹. At 100 mas projected east separation, the worst-case bias is **8.73 mas/yr** for unrestricted fractions and **4.36 mas/yr** for fractions between 0.25 and 0.75. The latter is attainable in the ideal model even when the sum of the component fluxes stays constant. The bounds describe the sensitivity to possible flux changes. A 100 mas scale is consistent with the nearly east–west separation reported for JuMBO 24. [2025 paper, §3.2 and §3.3](https://arxiv.org/html/2504.15519v1)

## Radio and infrared context

O'Kelly et al. reported a compact **0.29 ± 0.02 mJy/beam** VLBA detection of ONC441 in BF131C on 2021-10-30 at 7.196 GHz, with signal-to-noise 12.2 and a variability factor greater than 2.2 across their survey epochs. The same radio counterpart had a **0.018 mJy** upper limit on recovered compact flux at 5 GHz with the HSA on 2024-01-22. These are separate frequency, resolution, and epoch measurements. They support the presence of a compact radio component at one epoch and cannot be converted into a same-band flux ratio or a correction to a VLA centroid. Luhman reports unresolved M5.5 spectroscopy for this pair, and Amiot et al. find that its infrared spectral energy distribution resembles that of an irradiated disk. Evidence for this individual counterpart and evidence for the broader candidate population should be evaluated at their respective scales. [O'Kelly et al., §§2 and 4.3](https://arxiv.org/html/2609.26466), [2025 HSA analysis, §2.2](https://arxiv.org/html/2504.15519v1), [Luhman, §4](https://doi.org/10.1093/mnrasl/slaf072), [Amiot et al., §5.2 and Appendix F](https://arxiv.org/html/2602.16262v4)

## Reproduction

```sh
python3 analyze.py > reproduced.json
diff -u results.json reproduced.json
```

The numerical replay uses only the standard library. For a full source check with `pypdf` installed:

```sh
curl -fL https://arxiv.org/src/2504.15519v1 -o radio-source.tar.gz
python3 analyze.py --arxiv-source radio-source.tar.gz > reproduced.json
diff -u results.json reproduced.json
```

The source check hashes both figure files and re-extracts the six markers and both ends of each error bar from each PDF content stream. The fit uses the known frequencies from the journal tables and gives the two assumptions for the figure-only epoch explicitly. An independent NumPy check reproduced 24 coordinate fits, enumerated flux-fraction endpoints for each fit, and checked the velocity maximization against 200,001 angles for each of 12 models.
