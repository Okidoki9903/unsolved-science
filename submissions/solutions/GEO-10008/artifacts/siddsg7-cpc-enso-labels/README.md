# Reconstructing four NOAA CPC ENSO episode targets

GEO-10008 includes a question about ENSO predictability. A benchmark for forecasting historical ENSO episodes needs an explicit target series. NOAA's Climate Prediction Center (CPC) made the Relative Oceanic Niño Index (RONI) operational for ENSO monitoring in February 2026. NOAA publishes historical tables for both RONI and the Oceanic Niño Index (ONI), each with two versions of the underlying Extended Reconstructed Sea Surface Temperature dataset. [NOAA service notice](https://www.weather.gov/media/notification/pdf_2026/pns26-05_Relative_ONI.pdf) · [NOAA CPC announcement](https://www.cpc.ncep.noaa.gov/products/analysis_monitoring/enso/roni/announcement.php)

I extracted the displayed temperatures and the independent warm, cold and neutral color coding from 912 seasons per table, DJF 1950 through NDJ 2025. The full period gives all four tables a common evaluation window. ONI uses updating 30-year centered baseline periods. The published RONI also differs in its baseline, tropical adjustment and variance adjustment, so the table comparison measures the change in the full index definition. [NOAA CPC ONI](https://www.cpc.ncep.noaa.gov/products/analysis_monitoring/enso/oni/v6/index.php) · [NOAA CPC RONI](https://www.cpc.ncep.noaa.gov/products/analysis_monitoring/enso/roni/)

| Historical table | Warm | Cold | Neutral | Inclusive threshold mismatches | Strict threshold mismatches |
|---|---:|---:|---:|---:|---:|
| ONI, ERSSTv5 | 250 | 247 | 415 | 0 | 86 |
| RONI, ERSSTv5 | 252 | 244 | 416 | 0 | 83 |
| ONI, ERSSTv6 | 239 | 238 | 435 | 0 | 91 |
| RONI, ERSSTv6 | 252 | 237 | 423 | 0 | 90 |

The inclusive rule labels all seasons in runs of at least five consecutive overlapping seasons at or above +0.5 °C as warm and at or below −0.5 °C as cold. All remaining seasons are neutral. This reproduces all 3,648 archived color labels from the displayed numbers. Applying a strict threshold, following a literal reading of the service notice on these rounded values, disagrees on 350 labels. This comparison concerns the published historical tables. It gives no evidence about the precision of unpublished calculations or live episode declarations. [NOAA service notice](https://www.weather.gov/media/notification/pdf_2026/pns26-05_Relative_ONI.pdf)

Switching index definitions changes 145 labels on ERSSTv5 and 154 on ERSSTv6. Of these, 110 seasons change under both reconstructions, 35 change only under v5, and 44 change only under v6. Every change runs through neutral. Changing just the data version changes 46 labels for ONI and 47 for RONI. From JJA 2024 through AMJ 2025, all 11 seasons are neutral in both ONI tables and cold in both RONI tables. Perfect retrospective ONI v6 labels would agree with the RONI v6 target on 758/912 seasons (83.11%). This is target agreement on overlapping observations. Estimating forecast skill would require issue-time forecasts and a specified verification design.

Use the archived ERSSTv6 RONI projection in this artifact as a reproducible retrospective ENSO episode target. Record the index, data version, data vintage, threshold and event-duration rule, and specify forecast issue time and lead relative to a named season. Retrospective rules can use later months to label an episode's first seasons. An evaluation of real-time detection would instead need issue-vintage labels and an explicit policy for plausible but unconfirmed runs. The prior audit identified the need for a named forecast benchmark. This artifact supplies a candidate target and measures its sensitivity to analytical choices. [Prior GEO-10008 audit](https://github.com/Okidoki9903/unsolved-science/blob/main/submissions/solutions/GEO-10008/0jz-spec-audit-enso-qbo-exact-numeric-mismatch.json)

## Replay

Run `python3.10 replay.py` from this directory to reproduce `results.json` (Python 3.10 or later). The frozen CSV has one row per season and stores exact integer tenths of °C and each published color class (W, C, or N). To reproduce the projection, save the four HTML source pages below under their named filenames and run `python3.10 replay.py --project-from-html DIRECTORY --projection COPY.csv`. The hashes identify the full HTML snapshots retrieved on 2026-11-30. Future website changes may affect the HTML hashes.

| Local source filename | NOAA CPC source | HTML SHA-256 |
|---|---|---|
| oni5.html | [ONI ERSSTv5](https://www.cpc.ncep.noaa.gov/products/analysis_monitoring/enso/oni/v5/) | `f758bd32a26ac7c390b0d91c78fceba2256f758a5dbb29d9916cfea489d41a2c` |
| roni5.html | [RONI ERSSTv5](https://www.cpc.ncep.noaa.gov/products/analysis_monitoring/enso/roni/v5/) | `8dc0c8891768b1600fe401763c7d529dc18c92b5335402e0335d3ed68a856521` |
| oni6.html | [ONI ERSSTv6](https://www.cpc.ncep.noaa.gov/products/analysis_monitoring/enso/oni/v6/index.php) | `4b8e5ae8d2accf3673eabd49a9d5e7081d16cf9059b982f96e24130ad1c4c232` |
| roni6.html | [RONI ERSSTv6](https://www.cpc.ncep.noaa.gov/products/analysis_monitoring/enso/roni/) | `45a29af6d57b0a231dcc2fd50b636e823c43d591208e9dd6196358bfaed85834` |
