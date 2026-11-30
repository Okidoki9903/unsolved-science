# TrueCT composite score: min-max normalization over received submissions lets an unrelated entrant reverse the order of two reconstructions

Constructed counterexample (illustrative values chosen inside the reported ranges of RMSE 77.6-490.5 HU and detectability 0.1-64.6; one disease type containing a single case, two equally weighted metrics, lower RMSE and higher detectability counted as better). Reconstruction P has RMSE 80 and detectability 10. Q has RMSE 100 and detectability 20. With only P and Q, each is best on one metric and worst on the other, so both score 1/2. Now add R with RMSE 490 and detectability 15. Q's normalized RMSE becomes (490-100)/(490-80) = 39/41, so Q's combined score is 40/41 against 1/2 for P, and Q wins clearly.

Instead add R' with RMSE 90 and detectability 64. The RMSE range is unchanged, but Q's normalized detectability falls to (20-10)/(64-10) = 5/27, so Q's combined score is 5/54 against 1/2 for P, and P wins clearly. Neither P nor Q changed; the third entrant alone decided the order. For the same reason a single very poor reconstruction compresses all the others on that metric.

Volume metric. Volume scales with the cube of diameter, so the stated diameter ranges imply volume ratios of (14.9/3.9) cubed, about 55.8, for liver lesions and (21.9/5.6) cubed, about 59.8, for lung lesions, for similarly shaped lesions at the two ends of each disease type's range. The same absolute error is therefore a far larger fraction of a small lesion, and if errors grow with lesion size, an average of absolute errors is driven by the largest lesions. The abstract names the metric 'lesion volume accuracy' and gives its range in cubic millimetres without saying whether it is absolute or relative, so this part is conditional on the absolute reading.

Source locator: the Methods sentences on normalizing each metric per disease type and on averaging over multiple lesions, plus the Results ranges. Scope: the example shows a property of the scoring rule and does not imply the published ranking of the five participants was wrong. How metrics were weighted when combined is not stated in the abstract, so equal weighting is an assumption of the example.

## Proposed acceptance rule

Accept a 'beats baseline' claim only under frozen normalization constants: published per-disease-type worst and best values for each metric, fixed before the new submission is scored. Otherwise require raw-metric dominance (RMSE, SSIM, detectability and volume error each reported unnormalized). The ranking of any two submissions must not change when a third is added or removed. Report volume error relative to true lesion volume, or stratified by lesion size, before averaging over lesions.

## Exact checks

- `67+67+66 = 200`
- `(490-100)/(490-80) = 39/41`
- `(39/41+1)/2 = 40/41`
- `(20-10)/(64-10) = 5/27`
- `(0+5/27)/2 = 5/54`
- `(149/39)*(149/39)*(149/39) = 3307949/59319`
- `(219/56)*(219/56)*(219/56) = 10503459/175616`

[Publication](https://doi.org/10.1002/mp.17619) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC11973969/)
