# Body-MRI biomarker benchmarks: one RMSE cannot separate bias, repeatability and reproducibility — three constructed methods tie at RMSE 100

Constructed example (all numbers illustrative, not from the source): a phantom with reference value 1000 in arbitrary units, four readings per method. Method A reads 1100 every time (bias +100, no scatter). Method B reads 900, 1100, 900, 1100 at one site (no bias, scatter of 100). Method C reads 900 twice at site 1 and 1100 twice at site 2 (no overall bias, no within-site scatter, a 200 gap between sites). Each has mean squared error 10000, so RMSE is 100 for all three and a single-score leaderboard ties them.

The decisions differ. For detecting a true 5% change in the same subject on the same scanner, A and C succeed exactly and B cannot resolve a 50-unit change under 100-unit scatter. For a fixed single-visit cutoff of 1050 applied to a true 1000, A is wrong every time, B half the time, and C always at site 2 and never at site 1. For pooling across sites in a trial, only C introduces a site effect. This is the triad the source's metrology paragraph names, which is why the acceptance rule has to be component-wise.

Cohort arithmetic from the abstract: with 145 attendees, 24% rounds only from 35, 45% only from 65, and 30% from 43 or 44, so the three groups total 143 or 144. Scope: the constructed example assumes additive errors and a single reference level; the attendee note assumes rounding to whole percent, which the source's "approximately" may relax.

## Proposed acceptance rule

Accept a quantitative-biomarker submission only if it reports, against a reference value, three separate figures: bias, within-site repeatability, and between-site or between-vendor reproducibility. Each needs a pass threshold declared in advance for the stated use case. A submission that improves pooled error while worsening the component relevant to the declared use is rejected. Attendee composition should be cited as counts or flagged as not summing to the total.

## Exact checks

- `((1100-1000)*(1100-1000)*4)/4 = 10000`
- `((900-1000)*(900-1000)+(1100-1000)*(1100-1000)+(900-1000)*(900-1000)+(1100-1000)*(1100-1000))/4 = 10000`
- `(900+1100+900+1100)/4 = 1000`
- `35+65+44 = 144`
- `35+65+43 = 143`
- `12+25+25 = 62`

[Publication](https://doi.org/10.1002/mrm.70055) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC12620149/)
