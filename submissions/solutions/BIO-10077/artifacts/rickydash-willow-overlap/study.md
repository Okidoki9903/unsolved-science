# Predicting overlap of coastal willow flowering windows

A female and a male willow can have overlapping records even when observations between the first and last open flowers are sparse. At Humboldt Bay, the other plants of the same two genotypes predicted this overlap with a Brier score of **0.1099**, compared with **0.1483** when training plants were pooled by sex. In calendar units, the mean absolute error in overlap duration was **9.10 versus 11.64 days**. The test asks how much a cutting from the same donor tells us about another individual in this garden. [Field study](https://doi.org/10.1002/ajb2.16112) · [Iler et al. field archive](https://doi.org/10.17605/OSF.IO/N6GS2)

## Plants and measurements

In 2009 the field team randomized cuttings within a common garden at Humboldt Bay National Wildlife Refuge in northern California. In 2014 they followed seven plants of each of five female and five male genotypes. The paper reports fortnightly spring phenology surveys from 15 February to 9 May. Its mixed models compared sex, genotype and plant size as predictors of peak date and duration. The archived R script used the flower-count fields for those comparisons. This analysis uses the separate start and end fields for **open** flowers. It measures whether dates bracketed by those observations coincide in two withheld plants. [Methods and original model comparisons](https://bsapubs.onlinelibrary.wiley.com/doi/full/10.1002/ajb2.16112)

Of 70 plants, 59 had both endpoint dates. Six missing records belonged to male genotype B, four to female F and one to female G. Male B had only one dated plant. Holding it out would leave no measured replicate of B. The main analysis therefore uses 30 females and 28 males from nine genotypes, giving 840 plant pairs in 20 genotype combinations. One archived last date is day 132. The primary scoring window ends at day 129, the published end of spring surveys.

## Two predictions for each held-out pair

For each of the 84 calendar days from day 46 through 129, the recorded bracket includes both endpoints. A pair's outcome is one if that day belongs to both brackets. We removed both plants, calculated the fraction of the remaining female plants and the fraction of the remaining male plants covering that date, and multiplied the fractions. This is the fraction of possible training pairs that cover the date together. We calculated it twice, once within the two focal genotypes and once using all eligible plants of each sex. Neither target plant contributes to either prediction.

The Brier score is the mean squared difference between that fraction and the observed bracket indicator. Lower scores indicate better prediction. Summing daily probabilities gives the expected number of days of overlap. The table averages the errors over plant pairs within each genotype combination and gives each combination equal weight. The field-year observations predate this retrospective design. The design was fixed after checking data availability and before computing the errors.

| Evaluation | Plant pairs | Genotype combinations | Brier, genotype | Brier, sex | Absolute error in days, genotype | Absolute error in days, sex |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Dated plants, both held out | 840 | 20 | 0.1099 | 0.1483 | 9.10 | 11.64 |
| All training plants in either target row also withheld | 836 | 20 | 0.1209 | 0.1511 | 9.62 | 11.58 |
| All 70 plants, missing dates counted as zero documented days | 1,225 | 25 | 0.0900 | 0.1539 | 8.25 | 16.55 |

The primary Brier reduction was 0.03843 (25.9%). Error fell in 17 of 20 genotype combinations. Giving every plant pair equal weight gave a smaller reduction of 0.02958. Removing both planting rows retained 836 evaluable pairs and reduced the genotype advantage to 0.03021. Coding missing records as having zero documented dates changes the outcome and the sample. In particular, it allows genotype to predict which plants have a recorded window.

The genotype-balanced mean bracket overlap was 30.96 days. In 238 of 840 pairs the two plants actually shared at least one recorded endpoint date. Other days inside the overlap may include gaps between observations. The analysis cannot establish daily co-flowering, pollen movement, seed production or fitness. Plants share rows, genotypes and one season. Neither the 840 pairs nor the 84 calendar days are independent ecological replicates. The remaining prediction error pools real individual differences, microsite effects and measurement error. This archive cannot apportion their contributions or explain the evolutionary persistence of within-genotype variation.

## Reproduction

Use Python 3.12.14 with NumPy 2.3.5. The independent verifier uses the standard library. In this artifact directory run the following commands.

```sh
python -m pip install -r requirements.txt
python analyze.py --download --input-dir /tmp/willow-input --out-dir /tmp/willow-results
python check.py --input-dir /tmp/willow-input --result-dir /tmp/willow-results
cmp metrics.json /tmp/willow-results/metrics.json
cmp genotype_scores.csv /tmp/willow-results/genotype_scores.csv
cmp pair_scores.csv /tmp/willow-results/pair_scores.csv
```

All five original OSF files have version and SHA-256 entries in `sources.json`. The project ZIP supplies the originals. OSF and DataCite list no dataset license, so this branch stores derived results and reproduction code. A fresh archive download regenerated all three outputs byte for byte. The independent implementation joins the original phenotype table to the separate planting map. It enumerates training-pair interval intersections and integrates squared error between successive endpoints. It checks all 2,901 pair scores across the three evaluations, all 65 genotype-combination scores, and the reported summary metrics.

## Prospective field test

In an independent coastal willow field panel and season, predict that the average Brier score for paired first-to-last open-flower windows will be lower using other ramets of the same genotypes than using the sex-only pooling rule. Randomize at least seven cuttings of each of five locally sourced genotypes per sex across planting rows. Apply a fixed survey schedule from 15 February to 9 May, preserve the complete dated positive, zero and unscorable observations, and use independent observers on a prespecified subset to quantify disagreement. Freeze the same eligibility rule, withheld pairs, date weighting and scoring code before opening responses. The signed sex-minus-genotype Brier difference must exceed zero on the primary panel. A value at or below zero refutes this directional prediction. A panel lacking sufficient replicate observations of both sexes cannot evaluate it. Direct day-level observations would also permit a separate test of how well recorded windows represent actual simultaneous flowering.
