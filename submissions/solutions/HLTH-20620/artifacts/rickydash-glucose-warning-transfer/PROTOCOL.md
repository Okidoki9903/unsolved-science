# Early warning of sustained low sensor glucose

This retrospective benchmark addresses the alert-burden question in catalog entry HLTH-20620. We specified the following comparison before computing outcome counts or model performance. The plan is a local record, without independent preregistration.

## Development and external evaluation

Use the HUPA-UCM historical FreeStyle sensor channel for development. Use up to the first 14 days of timestamped historical readings per participant so participants with long exports cannot dominate tuning. Use the independently collected ShanghaiT1DM recordings as the primary external test and ShanghaiT2DM as a secondary transfer test. Treat all visits of the same participant as one bootstrap cluster. Preserve each recording boundary.

Use measured interstitial glucose in mg/dL. In the Spanish data, exclude on-demand scans, capillary readings and the preprocessed five-minute table. Split time series at gaps outside 13–17 minutes and at conflicting duplicate observations. Do not interpolate. A low episode begins after a reading at or above 70 mg/dL, when the next two consecutive sensor readings are both below 70. This defines a sensor outcome at roughly 15-minute resolution. The records cannot establish the exact physiological onset time.

## Rules frozen before scoring

Compare a rule using only the current value with a rule that adds half the 30-minute change extrapolated from the last three readings. For example, if glucose fell from 110 to 90 over 30 minutes, the two scores are 90 and 80. A score at or below its calibrated cutoff generates an alert. Both rules use the same forecast origins. Require three historical readings including the present, and require the most recent two to be at or above 70. Suppress further alerts for 60 minutes after any alert within a continuous segment. Forecasting uses only past and present measurements.

Credit a warning if the first low reading of a confirmed episode occurs one or two measurements later. Count each warned episode once. Report chronological lead in minutes. Score only origins with three future observations in the same segment, which allow confirmation even at the two-step horizon. Count monitored exposure as elapsed time from each otherwise scoreable origin to the next reading, including periods when current glucose or the refractory rule suppresses alerts. Report the fraction of observed incident events that have a forecast opportunity as well as sensitivity among those with an opportunity.

Calibrate each rule separately on Spain. Search integer cutoffs from 40 through 130 mg/dL plus a silent rule. Among those with at most 0.5 false alerts per monitored day, choose the highest event sensitivity, then the fewest false alerts, then the lowest cutoff. Freeze both cutoffs for both Shanghai cohorts. This budget is an analytical comparison, not a clinical target.

Report event counts, sensitivity, false alerts per evaluable day, positive predictive value and median lead. Calculate paired percentile intervals for the difference in sensitivity and false alerts/day with 5,000 participant-cluster bootstrap replicates (seed 20261202). Differences are trend minus current-value rule. Report the external burden observed even if it exceeds the development budget. Interpret both external cohorts separately.

## Sources

Hidalgo and colleagues released the Spanish data. [HUPA-UCM data](https://doi.org/10.17632/3hbcscwz44.1) · [Methods](https://pmc.ncbi.nlm.nih.gov/articles/PMC11214197/)

Zhao and colleagues describe the Shanghai cohorts. [Version 5 data](https://doi.org/10.6084/m9.figshare.21600933.v5) · [Methods](https://pmc.ncbi.nlm.nih.gov/articles/PMC9849330/)

The catalog paper discusses how people use CGM alarms. The consensus paper describes sensor-defined low episodes. [Catalog source](https://pmc.ncbi.nlm.nih.gov/articles/PMC11571508/) · [CGM consensus](https://doi.org/10.1016/S2213-8587(22)00319-9)
