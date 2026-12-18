# How closely do independently measured left and right wings agree?

In **1,015 fruit flies** with both wings recorded in four imaging configurations, matching the two wings from the same fly removed **99.04% of repeatable variation in their size difference** compared with pairing wings from different flies of the same stock and sex. For wing **shape**, measured at 48 aligned points, matching removed **50.48%**. Two independent sepsid fly samples also showed close bilateral size agreement. These measurements give an empirical target for explanations of organ growth. [Sonnenschein et al. study](https://doi.org/10.1186/s13742-015-0065-6) · [Fruit fly wing data](https://doi.org/10.5524/100141) · [Rohner and Berger study and supplements](https://doi.org/10.1073/pnas.2211210120)

![Bilateral size agreement across three fly species, and measurement-dependent size and shape agreement in Drosophila](results/bilateral-agreement.png)

## What is repeatable across measurements?

The fruit fly archive contains 8,947 measurements representing 1,154 specimen identifiers after stock and sex are included in the identifier. Of these, 1,015 had exactly one measurement of each wing in each combination of two microscopes and two magnifications. Five specimens had at least one duplicated configuration. The primary comparison uses the 1,015 complete specimens and gives equal weight to the ten stock/sex groups. The second archive supplies 96 male *Sepsis fulgens* and 87 male *Sepsis punctum* from Zürich. Each side was digitized twice. [Jointly aligned fruit fly measurements](https://github.com/gigascience/Wing_Biometrics_2015/blob/103d768e1df951906658c170d35a350817e67412/data/all_wings.tsv) · [Sepsid source table S11](https://pmc-oa-opendata.s3.amazonaws.com/PMC10175750.1/pnas.2211210120.sd11.csv)

Centroid size summarizes the distance of wing landmarks from their common center. We use its logarithm so a common scale multiplier cancels in a side difference. For *D. melanogaster*, we first average the two log measurements from each microscope for each side. In each stock and sex, subtract the mean log size separately for each side and microscope. This removes a consistent group mean side difference. For sepsids, the two digitizations supply the measurement channels.

For a left wing from individual $i$ and a right wing from $j$, write their centered size difference on each channel as $d^A_{ij}=L^A_i-R^A_j$ and $d^B_{ij}=L^B_i-R^B_j$. Define $V_{same}$ as the mean of $d^A_{ii}d^B_{ii}$ and $V_{other}$ as the mean of $d^A_{ij}d^B_{ij}$ over all ordered, distinct individuals within the same group. The reduction is $100(1-V_{same}/V_{other})$. The primary fruit fly comparison contains **102,492** eligible different-individual pairings, each made from the same measurements as the matched comparison.

This cross-product measures agreement between repeated readings. Under independent, centered measurement errors across channels, those errors cancel in expectation. Mounting distortion or any other change shared across measurements can still contribute. The same formula with a coordinate dot product compares shape using the original joint Procrustes alignment of 12 landmarks and 36 semilandmarks. Size and shape are therefore distinct measured quantities.

## Measurements across the three species

| Species and endpoint | Flies | Same-fly RMS | Different-fly RMS | Reduction in repeatable variance (95% interval) |
| --- | ---: | ---: | ---: | ---: |
| *D. melanogaster*, size | 1,015 | 0.57 | 5.84 | 99.04% (98.22–99.85) |
| *S. fulgens*, size | 96 | 0.64 | 12.67 | 99.75% (99.62–99.83) |
| *S. punctum*, size | 87 | 0.77 | 15.06 | 99.74% (99.45–99.89) |
| *D. melanogaster*, shape | 1,015 | 0.01039 | 0.01477 | 50.48% (47.81–53.03) |

The size columns give root-mean-square repeatable side differences in 100 log-size units, approximately percentage differences for small values. The shape row uses aligned coordinate-distance units. For fruit flies we averaged the variances across stock/sex groups before taking their square roots and ratio. The intervals resample whole flies within group and retain all of a fly's recordings. They condition on the sampled stocks, instruments and populations. Within the wild-type Samarkand stock alone, the size-variance reductions were 99.17% in females and 98.97% in males.

## When a single image overstates the difference

The equal-group raw RMS side differences measured on each fruit fly microscope were 2.64 and 3.19 log-percent units. Both exceed the cross-microscope estimate of 0.57. In two of ten groups the cross-microscope side-difference covariance was slightly negative. Those signed estimates were retained. Their individual variance-reduction estimates above 100% indicate unstable measurement of a small quantity. They have no interpretation as negative biological variance.

After seeing this instability, we checked image settings. Of the 1,015 complete flies, 569 had the most common image dimensions and scale for each configuration on all eight images. In these flies, all ten group covariance estimates were positive. The equal-group size reduction was **98.87%** (98.55–99.14), the same-fly repeatable RMS was **0.61** log-percent units, and the shape reduction was **49.18%** (45.69–52.41). A separate restriction to 573 flies whose left and right image settings matched at every configuration gave size and shape reductions of 98.74% and 49.14%.

Using only the lower magnification in the original complete cohort gave a 98.36% size reduction and using only the higher magnification gave 98.59%. Keeping all 1,103 flies with both sides recorded on both microscopes at the lower magnification gave 97.38% (94.69–99.11). Using magnification instead of microscope to define the two channels gave 97.18%. The estimate depends on which sources of measurement error the two channels share.

The independent sepsid check reconstructed centroid distances from all 732 raw 11-landmark configurations and compared them with the reported millimetre values. The inferred conversion factors describe internal consistency of the deposited measurements. They provide no independent physical scale calibration. Every one of the 366 wings had a different numerical size on its second digitization. All *S. fulgens* measurements used one pixel-to-length conversion. Eighteen *S. punctum* individuals had more than one conversion across their records. Restricting that group to the 69 single-conversion individuals gave a 99.87% reduction. The sepsid study offers two repeat landmark placements. It does not duplicate the fruit fly experiment's two independent microscope systems.

## What this constrains about growth

A model that independently draws each wing's final size from the observed stock/sex size distribution would predict similarly dispersed within-fly and between-fly differences. The repeated measurements in these archives show a much smaller within-fly difference. Shared body size, common developmental environment and regulation within or between organs could all yield such agreement. End-stage wing measurements alone cannot distinguish these mechanisms. Shape retained substantially more within-fly variation under its stated alignment and distance metric. The experiment did not measure a growth trajectory or signaling activity.

## Reproduction

```sh
python -m pip install -r requirements.txt
python reproduce.py cache rerun
```

The script downloads the two versioned sources, verifies their hashes and recomputes every primary and sensitivity result. A second implementation uses a separate tabular parser and directly enumerates every eligible ordered pair in every comparison. It also exchanges the side labels, reconstructs the coordinate-scale checks and compares the direct and closed-form results. The main protocol and the image-settings follow-up record when the decisions were made. [Catalog's earlier specification audit](https://github.com/Okidoki9903/unsolved-science/pull/310)
