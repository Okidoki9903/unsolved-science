# How well does climate predict the largest leaves at a new site?

At 63 sites with at least 40 sampled plant species, increasing the sample from 10 to 40 species raised the expected maximum leaf area **2.21-fold on the geometric scale**. The species at each site and their measured leaf areas stayed fixed. Across 351 sites, a simple model using winter temperature and moisture predicted upper leaf sizes less accurately on average than latitude alone. The uncertainty interval included an advantage for either model.

![Observed versus predicted upper leaf areas and the distribution of sampling effects](leaf-size-results.png)

## Sampling an upper limit

The dataset records the one-sided area of a mature photosynthetic organ. For compound leaves this usually means a leaflet. At each site we gave each recorded species one area, taking the median when the same species appeared more than once. The local upper-tail quantity was the 90th percentile of log area. It describes the sampled species and can be forecast independently of the absolute largest measurement. [Wright et al., original article and supplement](https://cpb-us-w2.wpmucdn.com/blog.smu.edu/dist/2/155/files/2017/09/2017-Wright-et-al-Science-leaf-size.pdf)

At the 63 richer sites we also asked what would happen to the largest observed leaf if a survey sampled more species. For a site with *n* species ranked by area, the probability of rank *k* being the largest in a uniform draw of *m* species is C(*k*−1,*m*−1) / C(*n*,*m*). This yields the expected **log** maximum exactly. We compared draws of 10 and 40 species and back-transformed the difference at each site. The median factor was **2.12**, and the 10th and 90th percentiles were **1.43** and **3.14**. The 2.21 headline averages the differences on the log scale before converting to a factor. These values describe a change in what a survey would encounter. They do not imply that any leaf grew larger. [Site-by-site sampling calculation](rarefaction.csv)

## Predicting a geographically held-out site

We held out one 20° latitude by 30° longitude region at a time. Every site within 500 km of any test site was also excluded from that fold's training data. The primary comparison covered **351 sites in 37 regions**, each with at least ten sampled species. Training sets contained 261–350 sites. The closest retained training site was 502.0 km from a test site. Each site contributed equally to the main error estimate. [Analysis protocol](protocol.md) · [Held-out predictions](forecasts.csv)

| Information available to the model | RMSE in log10 area | MAE in log10 area | Multiplicative RMSE |
| --- | ---: | ---: | ---: |
| Training-site mean | 0.570 | 0.429 | 3.72× |
| Absolute latitude and its square | 0.485 | 0.361 | 3.06× |
| Mean annual temperature, rainfall and their interaction | 0.460 | 0.339 | 2.89× |
| Coldest-month temperature, annual moisture index and their interaction | 0.522 | 0.383 | 3.33× |

The prespecified comparison subtracted the winter-temperature and moisture model's RMSE from the latitude model's RMSE. The difference was **−0.036 log10 units** (paired spatial-block bootstrap interval **−0.172 to +0.090**). The annual-temperature and rainfall model had the lowest error when each site counted equally. When each geographic region counted equally, latitude had lower RMSE than annual climate, 0.399 versus 0.418. With at least 20 species per site, latitude also had lower error than annual climate, 0.396 versus 0.433. Sampling and weighting therefore affect which of these models predicts most accurately. [All seven comparisons](results.json)

These fits represent broad climate associations. The coldest-month term is a monthly mean and the annual moisture index is precipitation divided by equilibrium evapotranspiration. The models omit wind, local humidity, radiation balance, leaf width and field frost damage. They do not test the full energy-balance model in the source paper. Species composition, shared ancestry, microclimate and historical sampling design all limit causal interpretations. A separate grass study tested how well area cutoffs recover width-based classifications. [Wright et al., 2017](https://doi.org/10.1126/science.aal4760) · [Related grass analysis, PR 3568](https://github.com/Okidoki9903/unsolved-science/pull/3568)

## Source checks

The publisher's workbook was unavailable from this environment. Two separately distributed CSV copies of the Wright compilation matched in all **164,460 overlapping cells**, including all 13,705 species names, area fields, coordinates, and common climate fields in their original order. The larger file also provides site IDs, coldest-month temperature and moisture index. The two copies originate from the same compilation and do not count as separate biological datasets. [Expanded CSV, pinned version](https://github.com/KarinaGuo/Machine_Learning_in_Computer_Vision_for_Leaf_Traits/blob/8992f28a2795d878ccc848bce63aeea845b4fd18/Data/Wrights_data_v2.csv) · [University of Hawaiʻi course CSV, pinned version](https://github.com/uhm-biostats/biol220-labs/blob/f6e4a46286f4c33669c88a42e375d6bb6f91c358/data/wright_etal_2017.csv)

The copies have the paper's 682 numbered sites. They contain 7,669 distinct species labels, one fewer than the 7,670 species reported in the article. Of 13,705 rows, 244 lack the specified area field. The remaining **13,461** agree with Supplementary Table S2. The article's Figure 1 caption gives **13,641**. We used the observable nonmissing count. Two numbered sites have inconsistent coordinates across rows and were excluded from the primary analysis. Splitting them by coordinates instead gave 352 eligible sites and changed the primary RMSE difference from −0.0364 to −0.0362. [Primary article, Figure 1 and Table S2](https://cpb-us-w2.wpmucdn.com/blog.smu.edu/dist/2/155/files/2017/09/2017-Wright-et-al-Science-leaf-size.pdf) · [Analysis results](results.json)

## Reproduction

The scripts download the two source CSVs by immutable commit and check their SHA-256 digests. A second implementation constructs the site groups with pandas, measures distances using 3D unit vectors, refits the models by uncentered QR, and checks the sample maxima using cumulative probabilities and exact enumeration. It reproduced **7,968 predictions**, 126 maximum expectations and the primary bootstrap interval. The largest discrepancy in predicted log10 area was 1.45 × 10⁻¹⁴. [Verification receipt](verification.json)

```sh
python -m pip install -r requirements.txt
python leaves.py cache rerun
python check.py cache/wright-guo.csv rerun
python figure.py rerun
```
