# A later census tests density feedback in Soay sheep

Does a negative relationship between abundance and population growth improve next year's forecast? On Hirta, a Ricker relationship fitted through 2005 underpredicted all twelve subsequently scorable summer censuses. Its root mean squared error in log abundance was 0.386, compared with 0.221 for average historical log growth. The increase was 74.24%. A three-year moving-block interval gave 48.06% to 295.70% greater error for the frozen Ricker fit.

![Recorded and predicted abundance, and model errors](density_feedback.png)

The source provides 34 whole-island counts from 1985 through 2019. Its frozen extract omits 2013. We fit the 20 adjacent-year transitions ending by 2005 and scored twelve transitions ending in 2006–2019 for which both endpoints exist. Each forecast uses the previous observed count. Count and density are proportional on this fixed island. The original study concerns changing plant resources and sheep abundance. The authors describe these data as specific to that analysis and subject to continued curation. [Pakeman et al., Oikos](https://doi.org/10.1111/oik.10551) · [Archived data](https://doi.org/10.5061/dryad.ttdz08m72) · [Authors’ data notes](https://github.com/RobinPakeman/NDVIpaper/blob/2944da1cc1dbe32eef0a4171f8fbaaed25109c5b/README.md)

## Methods and interpretation

The retrospective protocol fixed the year split and models before fitting. For each training transition, the response is log(next count / current count). The Ricker model fits an intercept and a slope for current count in thousands. The drift model uses the mean training log growth. Sensitivities use log current count (Gompertz), persistence and the training mean of log count. The primary uncertainty interval resamples the twelve paired losses in four three-year blocks, drawn from the eight contiguous windows. Block lengths of one and two years are also reported. Few independent ecological episodes are represented. The interval conditions on the fitted coefficients.

In 10,000 simulated paths per noise level, latent abundance follows a log random walk with constant drift and no density term. Growth variance is calibrated to the early real counts at each assumed observation log-standard-deviation of 0, 0.1 and 0.2. Negative Ricker slopes occurred in 95.16% of paths with zero observation noise and 97.94% at 0.2. These frequencies describe a specific finite-record control. The population's actual observation noise is unknown. The forecast comparison measures how well an early fitted relationship traveled through time in one population. Climate, vegetation, demographic composition and changes in carrying capacity remain possible explanations.

## Reproduce

Install the two packages in `requirements.txt`, then run `python reproduce.py cache rerun`. The downloader checks the pinned author copy against the Dryad file hash. The output includes every year pair, all sixty forecasts, uncertainty intervals, simulation diagnostics and the figure. An independent numerical implementation refits all models, enumerates eligible blocks and repeats 30,000 synthetic paths. The repository carries code, a figure and reference estimates. The original count file is available under CC0. [Data release](https://doi.org/10.5061/dryad.ttdz08m72)
