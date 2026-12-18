# How much disagreement is unavoidable in the 24 Boston glucose-monitor experiments?

The 2014 Boston study followed 24 people wearing Navigator, Dexcom G4 Platinum and Medtronic Enlite for 48 hours. If each pair of devices retains every reading in its shorter stream, its average absolute disagreement across the three comparisons and 24 people is **at least 8.09 mg/dL**, even with free choice of readings from the longer stream and free reordering. This conservative result assigns a zero lower bound to two entire experiments whose figure images could not be independently rendered. Using the published legend text for all 24 gives **9.0358 mg/dL**. These are lower bounds. The attained minimum and its fraction of the original same-clock disagreement need the individual readings. [Study and methods](https://doi.org/10.1177/1932296814532203) · [Publisher supplement](https://journals.sagepub.com/action/downloadSupplement?doi=10.1177/1932296814532203&file=supplementfinal.pdf) · [Protocol fixed before the cohort calculation](https://github.com/RickyDash/unsolved-science/blob/ba6635676e0caef2386314a0e46db1092f13a274/submissions/solutions/HLTH-20620/artifacts/rickydash-retiming-glucose-monitors/damiano-2014/protocol.md)

For the single participant whose trace is also in the open university article, two PDF engines recovered 1,729 individually timed readings. Among 1,088 initial pair observations at two minutes, 99.59% of disagreement remained within a 15-minute reassignment window and 62.79% remained with unrestricted reassignment. [Timed example and threshold sensitivity](./example.md)

## Effect of discarding readings

For each device pair and person, let $m$ be the count in the shorter stream. Each side supplies $k=\lceil pm\rceil$ distinct readings. Both selections may use glucose values, and any bijection between them is allowed. Each participant and each pair within participant receive equal weight. All values below are in mg/dL and have been rounded down. The rounding allowance for each printed mean, standard deviation and range endpoint is 0.5 mg/dL.

| Fraction $p$ retained | All 24 legend texts | Zero contribution from figures 18 and 24, with denominator 24 | All 24 using only counts, means and ranges |
| --- | ---: | ---: | ---: |
| 100% | 9.0358 | 8.0932 | 8.2710 |
| 95% | 2.4557 | 2.2665 | 1.9806 |
| 90% | 0.4062 | 0.4062 | 0.2801 |

At full retention, the 24-legend lower bounds are 4.8915 for Navigator–G4, 12.7921 for Navigator–Enlite and 9.4238 for G4–Enlite. Respectively, 20, 23 and 17 of their 24 experiment-specific bounds are positive. The three comparisons allow 13,731, 13,400 and 13,364 pairs when only cardinality is constrained. A reading can participate in two different comparisons. Widening each rounding allowance to 1 mg/dL gives 8.1848 across all legends or 7.3128 with the two zero contributions. These bounds concern retained observations. Removing more readings changes the question. [Numeric figure legends](./legends.csv) · [All sensitivities and individual full-retention bounds](./results.json)

## Proof

For a stream of $N$ measurements let $[a,b]$ contain the full observed range, let $[u,v]$ contain its mean, and let $s$ be an upper bound on its population standard deviation. The printed values enlarged by the rounding allowance give these intervals. A reported sample standard deviation with divisor $N-1$ also upper-bounds the population standard deviation before rounding.

Fix any $k$ retained observations. Their mean $t$ lies in $[a,b]$. Subtracting the largest or smallest possible sum of the discarded observations from bounds on the original total gives
$$
\frac{Nu-(N-k)b}{k}\le t\le\frac{Nv-(N-k)a}{k}.
$$
For $k<N$, write $\mu$ for the full mean. The means of the retained and discarded groups differ from $\mu$ by $t-\mu$ and $-k(t-\mu)/(N-k)$. The corresponding between-group variance is $k(t-\mu)^2/(N-k)$, which is at most $s^2$. Intersect the two intervals above with $[u-s\sqrt{(N-k)/k},v+s\sqrt{(N-k)/k}]$. At $k=N$ the full mean interval applies directly. The primary calculation rounds the square root upwards on a rational grid of spacing $10^{-12}$.

For any bijection, the mean absolute paired difference bounds the absolute difference of the selected means by the triangle inequality. It therefore bounds the distance between the feasible intervals of the two selected means, including zero if the intervals overlap. The two intervals can contain means that no actual sample attains. A bound of zero gives no certificate of exact agreement. The inequality, the variance decomposition and the set-intersection calculation below are elementary. The empirical application is to these specific 24 experiments.

## What the source establishes

The published plot legends report **13,801 Navigator, 13,776 G4 and 13,435 Enlite** readings. The paper describes a five-minute sensor interval. The legends give 4,657 venous reference events and agree with the article totals of 4,645, 4,634 and 4,521 reference–device pairs. Within a figure, if $N$ reference events have device-specific coverage counts $c_1,\ldots,c_j$, the common count lies between $\max(0,\sum c_i-(j-1)N)$ and $\min c_i$. These limits are attainable from set sizes alone by arranging missing events disjointly where possible or nesting them. Applying the bounds within each person gives **4,486–4,490 reference events with all three monitors**, 4,622 with Navigator and G4, 4,509–4,513 with Navigator and Enlite, and 4,498 with G4 and Enlite. These are events matched by the study to venous reference glucose. The counts do not identify device-to-device time differences or a two-minute match. [Main article Figure 2](https://pmc.ncbi.nlm.nih.gov/articles/PMC4764229/) · [Supplemental Figures 1–24](https://journals.sagepub.com/doi/suppl/10.1177/1932296814532203/suppl_file/supplementfinal.pdf)

The publisher's indexed, 26-page PDF exposed the legend text for all 24 figures. A separate visual rendering was available for 22. Figures 18 and 24 returned rendering errors. The conservative column keeps those people in the denominator with zero lower bounds. The direct supplement download returned HTTP 403 in the execution environment. The freely downloadable 11-page university article contains the same experiment as supplemental figure 8, and its extracted plot legend reproduces all three CSV rows exactly. Its Figure 1 caption says 193 reference pairs per device, while the plotted legend in both publications gives 197. The legend counts reconcile to the article-wide totals. Using the 577 scheduled positions shown in each figure gives reporting percentages of 99.7%, 99.5% and 97.0% to one decimal place. The article reports 99.7%, 99.5% and 97.1%. The calculation uses the printed observation counts. [University PDF](https://sites.bu.edu/bionicpancreas/files/2014/07/G4__Enlite__Nav_comparison_Damiano_JDST_2014.pdf) · [Publisher listing](https://journals.sagepub.com/doi/10.1177/1932296814532203)

All three sensors used venous calibration measurements. Medtronic postprocessed the Enlite sensor signal using the Veo/530G algorithm. This is a different 2014 experiment series from the earlier six-adult Boston study, and cross-study participant overlap is unknown. These summaries do not establish clinical accuracy, a biological lag, the original time-matched disagreement or a finite-window optimum.

## Reproduce

Python 3.11 or later runs the arithmetic with the standard library. Poppler provides the independent article-figure check. The verifier uses high-precision decimal arithmetic, a centered retained-mean formula and 4,896 exact small-stream partial-matching minima. It checks 967 subset means and 440 sharp reference-coverage intervals. The article PDF, SHA-256 `f8c56d4124621674bef4562874df2fa504e158f17d61f904d5a24ac934c03125`, is linked above. [Primary calculation](./bounds.py) · [Independent verifier](./verify.py) · [Verification receipt](./verification.json)

```sh
curl --fail --location --output article.pdf 'https://sites.bu.edu/bionicpancreas/files/2014/07/G4__Enlite__Nav_comparison_Damiano_JDST_2014.pdf'
python bounds.py > replay.json
cmp replay.json results.json
python verify.py article.pdf > verification-replay.json
cmp verification-replay.json verification.json
```

If the original publisher supplement is available as a file, `python extract_legends.py supplementfinal.pdf > direct.csv` and `diff -u legends.csv direct.csv` compare its text layer to the 72 archived rows. The extraction program was exercised on the university article figure. The complete publisher-file replay remains outstanding. [PDF extraction program](./extract_legends.py)
