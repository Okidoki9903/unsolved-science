# Flock size and speed correlations across three starling campaigns

The 45 acquisitions in Cavagna et al.'s Supplementary Table S1 give a speed-correlation-length exponent of 0.621 in a pooled log–log fit. The exponent falls to 0.554 with campaign intercepts, and the three separate campaign estimates are 0.821, 0.615 and 0.086. In metres, the proportional model \(\xi=0.1301 L\) predicts held-out groups nearly as well as an affine model, and restricting the log fit to flocks at least 10 metres long raises the pooled exponent to 0.973. The regime and the choice of absolute versus relative error therefore matter when using these data to evaluate exact proportionality. [Cavagna et al. (2022)](https://doi.org/10.1038/s41467-022-29883-4) · [Supplementary Table S1](https://media.springernature.com/original/springer-static/esm/art%3A10.1038%2Fs41467-022-29883-4/MediaObjects/41467_2022_29883_MOESM1_ESM.pdf)

## Data and comparisons

The table gives acquisition-level medians of flock size \(L\), number of birds \(N\), mean speed and the integral speed-correlation length \(\xi\) from equation 17. Each acquisition is one observation. The three sections of the table correspond to different campaigns and camera systems. The older records were collected at 10 frames per second, and the later campaigns at 170 and 155 frames per second. The supplement describes resampling for the polarization calculation. Our analysis uses the reported summaries.

| Campaign | Acquisitions | Birds per flock | Flock length (m) | Median \(\xi/L\) | Log–log exponent |
| --- | ---: | ---: | ---: | ---: | ---: |
| First | 24 | 101–2,559 | 6.5–76.1 | 0.134 | 0.821 |
| Second | 13 | 50–595 | 8.1–26.6 | 0.133 | 0.615 |
| Third | 8 | 10–97 | 1.2–13.2 | 0.187 | 0.086 |

The first and third campaigns have disjoint bird-count ranges. For length, the intersection of the three campaign ranges is 8.1–13.2 metres. Within that interval only the second and third campaigns have actual observations, six and four respectively. The entire oldest campaign is therefore outside the common three-campaign length sample. A change in behaviour with size, a measurement floor, and a campaign-specific effect cannot all be isolated from these data.

In raw metres, the proportional and affine fits have held-out RMS errors of 0.637 m and 0.631 m. In logs, shared proportionality has held-out RMS error 0.477. Allowing different proportionality constants per campaign gives 0.450, one pooled free exponent gives 0.353, and different power laws per campaign give 0.263. Holding out each of 31 groups of acquisition IDs keeps observations with the same numeric lead or date prefix together. The early numeric prefixes are used only as grouping labels. The comparison stays within the observed campaigns.

## How printed precision and pooling affect the results

The log–log correlation-length exponents remain below one when every printed length can move by 0.05 m in either direction. If \(P\) is overall or within-campaign centering, put \(u=P\log L\) and \(v=P\log\xi\). Let \(\epsilon_x\) and \(\epsilon_y\) be the Euclidean norms of the largest coordinatewise log perturbations from rounding. Centering is an orthogonal projection, so the numerator \(u\cdot v\) changes by at most \(\lVert u\rVert\epsilon_y+\lVert v\rVert\epsilon_x+\epsilon_x\epsilon_y\) and the denominator \(\lVert u\rVert^2\) stays within \((\lVert u\rVert\pm\epsilon_x)^2\). Taking the extrema of the resulting quotient interval gives 0.571–0.675 pooled and 0.484–0.628 with campaign intercepts, rounded outward here. This is a bound on rounding sensitivity, distinct from sampling uncertainty or raw-video measurement error.

For mean speed versus bird count, the pooled exponent is −0.0300 and the within-campaign exponent is +0.0170. Between-campaign covariance is −0.06803 on the log scale, and within-campaign covariance is +0.01031. The sign flip survives rounding of the table entries. A 5,000-replicate, campaign-stratified resampling by ID group gives intervals covering zero for both estimates, consistent with a small association across this sample.

The relative-error analysis identifies departures from strict proportionality across all reported size regimes. The raw-metre results preserve proportionality as an approximation at the accuracy tested, and the size sensitivity shows how small flocks drive the relative departures. The analysis uses published acquisition summaries. It leaves the time-resolved coordination mechanism and the reasons for the smallest-flock measurements open.

## Reproduction

The transcribed table is an adaptation of Table S1 in Cavagna, Culla, Feng et al., *Nature Communications* 13, 2315 (2022), published under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The acquisition campaign column was added from the printed section breaks. All 45 data rows agree with an independent PDF extraction using pdfplumber. Regressions with explicit campaign indicators also reproduce both within-campaign exponents.

```sh
curl -fL 'https://media.springernature.com/original/springer-static/esm/art%3A10.1038%2Fs41467-022-29883-4/MediaObjects/41467_2022_29883_MOESM1_ESM.pdf' -o supplement.pdf
python3 verify.py supplement.pdf --table /tmp/bio-10084-table.csv > /tmp/bio-10084-replay.json
cmp table-s1.csv /tmp/bio-10084-table.csv
cmp results.json /tmp/bio-10084-replay.json
```
