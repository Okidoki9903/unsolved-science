# Archive-schema amendment before model fitting

2 December 2026. No model has been fitted and no predictive score calculated.

The Figshare file contains `BM_Target`, the official annual target-community biomass, alongside the species-specific annual values. All species biomass entries in 2004 are missing (the source article documents pooled collection in summer 2004). There are also 21 missing biomass cells for sown species in other years where `BM_Target` remains observed, and four small positive entries under species marked absent in the initial composition. Consequently, summing species columns with missing values silently set to zero would be invalid.

Use the archive's `BM_Target` directly as the outcome. Except for 2004, the sum of available species columns agrees with the observed `BM_Target` to within 0.000001 g/m². Do not impute or relabel species entries. The question concerns archived target-community biomass and sown richness, not realized richness or species-level mechanisms.

The archive contains 76 distinct original main-plot codes, richness 1–16, each with 17 year rows. Seven distinct plots have missing `BM_Target` in 2018. To implement the protocol's complete-plot design, the primary population consists of the 69 plots with observed targets throughout the predictor/test window 2010–2019. Use these same 69 plots in all prespecified fit-window sensitivities. This is a retrospective complete-plot sample, and inference must be described as conditional on these plots, not as intention-to-treat inference for all original plots.

Add one missingness sensitivity: fit on all 76 plots and score the available target/lag pairs without imputing missing values. This yields an unbalanced holdout and must be kept separate from the primary result.

Historical plot-mean comparator: each plot's frozen mean of response-year biomass from the primary training window 2011–2014. This is feasible because the prediction target is continued plots, not unseen plots. It will be included, alongside raw persistence and the learned lag/block baseline.

The original protocol remains unchanged in `protocol.md`; this amendment only resolves archive encoding and missingness. No model tuning or outcome-based residual exclusion is added.
