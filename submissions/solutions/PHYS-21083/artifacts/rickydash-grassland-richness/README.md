# Does sown richness improve forecasts for established grassland plots?

In 69 continuing plots of the Jena Experiment, knowing the number of species originally sown reduced root-mean-square error by 1.97% when forecasting the next year’s biomass. A 95% paired whole-plot interval ranged from a 2.22% deterioration to a 5.09% improvement. Simply carrying the previous year’s biomass forward gave the lowest mean absolute error. The comparison addresses forecasting in established plots, where the previous biomass already carries information about the planting treatment. [Wagg et al., original data](https://doi.org/10.6084/m9.figshare.21512352.v1) · [Jena Experiment synthesis](https://doi.org/10.1016/j.baae.2017.06.002)

![One-year biomass forecast errors and paired comparison in the Jena plots](forecast_comparison.png)

| One-year forecast, 2015–2019 | RMSE | Mean absolute error |
|---|---:|---:|
| Last observed biomass | 146.36 | 98.13 |
| Frozen 2011–2014 plot mean | 153.84 | 111.56 |
| Previous biomass and field block | 146.83 | 107.90 |
| Previous biomass, field block and log₂ sown richness | 143.94 | 107.10 |

Errors are grams of annual target-community dry mass per square metre. All four forecasts use the same 345 plot-years. Both regressions were fitted to 276 earlier plot-years (2011–2014). Each target uses the measured biomass from the preceding year, as would be available in a rolling one-year forecast. The training coefficients and the historical plot means stay fixed during testing. The assay targets the community biomass recorded in the original data table. [Wagg et al., study and methods](https://doi.org/10.1038/s41467-022-35189-2)

## Sampling and sensitivity

The official annual table contains 1,292 rows for 76 plots over 17 years. All 76 plot identities, blocks and richness labels matched the independent PANGAEA design table. The primary analysis retained plots with complete biomass from 2010 through 2019. The fit starts after the main 2009–2010 changes in the experiment. Omitting the 2013 training response year, which included a flood, reduced the apparent richness gain to 1.08%. Starting training in 2004 gave 1.62%, as did using all available target/lag pairs from 76 plots. [Plot design](https://doi.org/10.1594/PANGAEA.866358) · [Long-term experiment](https://doi.org/10.1016/j.baae.2017.06.002)

For the primary paired interval, the bootstrap resamples whole plots within each of four field blocks while keeping all five test years together. Resampling years or resampling both plots and years also produced intervals spanning zero. There is only one research site and five held-out weather years. This comparison cannot estimate how biomass would change after adding a species, or how well the same model would transfer to a new site.

## Reproduction

Use Python 3.13 with requirements.txt. The entry point downloads both original tables by hash, checks all plot labels, refits the planned analyses, and verifies individual predictions and aggregate errors with a separate implementation. A second bootstrap calculation checks the six reported interval endpoints from all 10,000 paired draws. All forecasts and sensitivity cases are written to the rerun directory.

```sh
python -m pip install -r requirements.txt
python reproduce.py cache rerun
```
