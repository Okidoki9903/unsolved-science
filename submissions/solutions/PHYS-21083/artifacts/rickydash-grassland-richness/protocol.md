# Jena annual biomass forecast protocol

Written before loading the archived biomass table (2 December 2026).

Question: Does sown richness improve one-year-ahead prediction of annual sown-community biomass beyond previous-year biomass and block information, for continuing Jena Main Experiment plots in 2015–2019?

Primary design: use only main plots, richness 1–16, with complete usable annual biomass records. Restrict training response years to 2011–2014 (and lag predictors from 2010–2013), after the documented 2009–2010 sampling/plot-size/weeding changes. Freeze model coefficients using these four response years. Test on each year 2015–2019 using only the previous year's actually observed biomass for the plot. Thus this is a sequence of one-year forecasts, not a five-year trajectory forecast. The target-year outcomes never enter fitting or predictor construction.

Outcome: sum of archived annual biomass for the 60 sown species, g dry mass per square metre per year. No deletion based on model residuals or outcomes. If archive missingness or encoding makes this definition invalid, document an explicit amendment before fitting.

Models (ordinary least squares, raw outcome units; negative predictions truncated to zero for both learned models): (a) persistence, predicting last year's biomass; (b) baseline, intercept + lag biomass + block indicators; (c) baseline + log2(sown richness). No fitted plot intercepts, future-year indicators, climate observations from target year, or interactions. The primary comparison is c versus b. An additional historical plot-mean baseline will be reported if feasible. No parameter tuning.

Primary score: pooled RMSE on the same plot-years, equal plot-year weighting. Also report MAE and scores by held-out year and richness. Resample entire plots, stratified by block, for paired conditional bootstrap 95% intervals on relative RMSE change; this preserves within-plot time dependence. Also report a year-level bootstrap as a sensitivity because weather is shared and the five held-out years are few. These are uncertainty descriptions conditional on the observed training fit, not a test that richness causes productivity or a guarantee on future climates.

Robustness: repeat the primary comparison after dropping the 2013 flood response year from training; repeat with training response years 2004–2014 as a separate cross-regime sensitivity, never pool its inference with the primary. Report all specified comparisons even if richness loses.

Limits anticipated: retrospective holdout (the dataset and ecological conclusions already exist), one field experiment, continuing plots, two-harvest manually weeded unfertilized management, non-random plot attrition, richness confounded with species composition/functional richness at a fixed plot, five common weather years, no claim to solve the catalog's unspecified frontier.
