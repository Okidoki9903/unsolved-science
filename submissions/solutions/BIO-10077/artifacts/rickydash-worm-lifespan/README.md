# Most measured lifespan variation persists within worm plates

Among 2,515 ordinary recorded deaths of wild-type *C. elegans*, **91.17% of the variation in death age occurred among animals on the same plate**. Differences between plates sharing a scanner accounted for 6.01% and differences between scanners for 2.82%. The within-plate standard deviation was 2.19 days, against 2.29 days overall. These are empirical components for 99 occupied plates and ten scanners in a common nominal environment. [Stroustrup et al., Nature Methods](https://doi.org/10.1038/nmeth.2475)

![Lifespan variance components and reconstruction error](lifespan-variation.png)

## Which records contribute

The raw Figure 2 file contains 3,578 machine-tracked N2 animals by event frequency. A separate published workbook confirms 3,003 deaths and 575 censored observations, including each scanner's counts. The primary comparison uses uncensored frequency-one records without a multiple-worm label. A sensitivity including every recorded death, with the authors' cluster assignments, yields a within-plate share of **91.73%**. The manual cohort was scored separately. The published study also visually checked selected scanner records, but the archived ordinary-death table supplies no independent repeat score for every target here. [Original data and supporting material](https://doi.org/10.1038/nmeth.2475)

## Sensitivity to plates, devices and censoring

Resampling whole scanners 20,000 times gave an interval of **88.37–94.11%** for the primary within-plate share. Dropping one scanner at a time gave 90.55–92.50%. Weighting every plate equally gave 88.58%. An exploratory degrees-of-freedom correction raises the pooled within-to-total variance ratio to 94.87% under a common within-plate variance assumption.

Using all initially observed animals, separate Kaplan–Meier curves per plate give within-plate shares of **94.32%, 92.49% and 91.84%** for lifespan restricted to 12, 14 and 16 days. All 99 plates supported all three horizons. This calculation allows for incomplete follow-up under the usual assumption of noninformative censoring within a plate. Escaped detection or cluster assignment could still depend on animal behavior.

## How much help does the plate label give?

For the 2,514 held-out deaths with at least one same-plate peer, the mean of other worms on the scanner had **2.2664 days** RMSE. The mean of the other worms on the plate gave **2.2776 days**. True plate labels performed better than every one of 4,999 within-scanner shuffles of those labels, but using the small plate means without any adjustment increased absolute prediction error. Both observations are consistent with a modest local signal estimated from variable numbers of peers.

An exploratory extension mixed the two means. It learned the plate weight on nine scanners and applied it to the tenth, rotating over all ten. Weights ranged from 0.348 to 0.474. RMSE fell to **2.2558 days**, about fifteen minutes below the scanner reference. Six of the ten individual scanners improved. Every comparison uses final recorded ages of available peers. It measures reconstruction of an omitted age after the experiment. It does not establish a prospective lifespan predictor.

The residual includes individual exposures, true biological differences and measurement error. The archive establishes a common strain, set temperature, scanner and plate grouping. It cannot establish identical microenvironments or identify the fraction of residual variance caused by intrinsic randomness. The original study independently documented device effects, and the variance decomposition here quantifies what persists after grouping the records. [Original experiment](https://doi.org/10.1038/nmeth.2475)

## Reproduce

Install the three packages in `requirements.txt` and run `python reproduce.py cache rerun`. The entrypoint downloads and verifies both versioned supplements. It produces complete aggregate estimates, the ten scanner-held-out folds, the figure and an independent verification receipt. The checker uses a separate published workbook for event counts, calculates restricted moments from probability masses, reconstructs all randomization draws and fits the exploratory peer weights independently. The primary protocol and the separately timed peer-mean extension are included. [Archived event data](https://pmc-oa-opendata.s3.amazonaws.com/PMC3865717.1/NIHMS468358-supplement-3.zip) · [Independent published count tables](https://pmc-oa-opendata.s3.amazonaws.com/PMC3865717.1/NIHMS468358-supplement-2.xls)
