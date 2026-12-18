# Perching predicts one feature of avian spinal canal shape

In 44 bird species, adding a perching label to a body-mass and phylogeny model reduced held-out error for lumbosacral transverse-canal prominence from **0.3204 to 0.2852** on the log scale. The error for maximum canal expansion changed from **0.2874 to 0.2872**. Predictions held out an entire bird order at a time. The conditional interval for the improvement in the joint standardized score was **−0.0525 to +0.1451**. Only one of the 25 order groups contained both perching labels. [Stanchak et al., original CT study](https://doi.org/10.1093/iob/obaa024) · [Tobias et al., species body-mass data](https://doi.org/10.1111/ele.13898)

## What was measured

The original study supplied cross-sectional areas, its anatomical indices and its own pruned tree. The replay reconstructs all 67 specimen indices from those areas. Prominence describes local peaks relative to a moving mean. Expansion divides the largest three-point moving mean in the central region by the mean of the first and last cross sections of the full profile. Both measure the surrounding bone. Neither outcome measures glycogen, neural activation or balance behavior. Replicate specimens are averaged within species before analysis. We match one independently sourced body mass to each of the 44 species. The perching categories come from the anatomical study and the order blocks follow the archived AVONET taxonomy. [Original supplement](https://pmc-oa-opendata.s3.amazonaws.com/PMC7751001.1/obaa024_supplementary_data.zip) · [AVONET v7](https://doi.org/10.6084/m9.figshare.16586228.v7)

The primary comparison uses a quadratic in log body mass and a fixed Brownian phylogenetic covariance. The two fits differ by one perching term. Removing an order from training tests transfer to an excluded taxonomic group. A conditional order bootstrap resamples the frozen predictions. Relatedness, limited within-order lifestyle contrast and measurement of bone leave the proposed glycogen-body mechanism unresolved. The result narrows the anatomical observation that an explanation of the organ would need to accommodate. [Related morphological study](https://doi.org/10.1002/jmor.70073)

![Observed morphology and whole-order prediction errors](figure.png)

## Reproduce

Install the packages in `requirements.txt` and run `python reproduce.py cache rerun`. The script fetches and verifies both original CC BY 4.0 archives, rebuilds the input tables, reruns the fits and figure, and checks the reference results. A separate implementation reads the original workbook cells, builds the phylogenetic covariance with its own tree parser, and checks 1,044 held-out predictions and 135,000 resampled statistics. The source attribution and transformations are recorded in `source_provenance.json`. [Original anatomy](https://doi.org/10.1093/iob/obaa024) · [Original ecological traits](https://doi.org/10.6084/m9.figshare.16586228.v7)
