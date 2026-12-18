# One-day river-flow forecasts at shared station identifiers

## Forecast design and result

The target is the rank of daily flow at 69 U.S. stations appearing in both CAMELS and GRDC-Caravan. On every prediction day, both methods use the prior calendar day's discharge at a single CAMELS gauge. One uses the nearest donor in the full pool of 671 gauges. The other first excludes the target's national station ID, then takes the nearest remaining donor. Geographic selection, the data window, the eligibility rule and scoring were fixed before daily values were read. The frozen specification is in `river/protocol.json`; the station choices are in `river/donors.csv`.

Over 2001 through 2010, 251,003 station-days supported both forecasts. All 69 stations met the minimum of 365 valid days. The unrestricted selection returned the target itself under a second name in every case. Across stations the median Spearman rank correlation was 0.969652 with the same gauge and 0.849170 with a distinct gauge. The median of the 69 paired differences was 0.108482. The same gauge scored higher 68 times. At USGS 10259200 the distinct gauge scored 0.871266, compared with 0.843829 at the same gauge.

The two rules use the same target dates and lag. Both discard negative, nonfinite or missing flows and prohibit interpolation. Ties receive average ranks. The median donor distance grew from 0.242 to 37.685 km when aliases were excluded. Thus the test quantifies the combined change in station identity and donor distance. This is a historical persistence benchmark for discharge ranking. It does not estimate discharge volumes or the average bias of learned models. Archived observations may have been revised since their original measurement dates.

## Station register evidence

For the 19 matched records flagged by a greater-than-5-km disagreement between core Caravan 1.5 and the GRDC-Caravan 0.6 station field, national records identified by exact country and station number were within 297.1 m of the core. The GRDC extension station field lay 5.45 to 561.90 km from the same registers. Countries represented were Australia (3), Brazil (5), Canada (8) and the United States (3). The most distant pair was Boca do Inferno in Brazil, national station 17090000. Core and ANA report latitude -1.5031 and longitude -54.8728. The extension gives -6.5563 and -54.8521. This inference about the station fields is limited to the 19 selected cases.

All 5,356 rows of the additional GRDC table contained outlet coordinates. Four `lat_pp` values lay outside the permitted latitude range. All four were Australian and marked as automatic MERIT outlets. Reversing the two outlet fields placed them 25 to 348 m from their national stations. The separate `gauge_lat/gauge_lon` fields in the station table matched the opposite member of two pairs within 0.54 km. The authors previously flagged exactly these four IDs for location and polygon problems in November 2023. The measurements document the affected fields in version 0.6. They do not validate a replacement polygon. The 21 dated agency-query snapshots include two Australian counterparts outside the 19 flagged core pairs.

## Czech national station crosswalk

A separate check screened all 61 Czech LamaH gauges against all 29 Czech GRDC gauges. Eleven pairs lay within 0.5 km. For each pair a Czech Hydrometeorological Institute flood-profile sheet supplies the river, station and coordinates. The 2024 national hydrological yearbook supplies the database code used by GRDC. The hydrological unit code on every sheet matches the base of the longer code in the corresponding yearbook row. Every core coordinate lies within 191 m of the official profile and every extension coordinate within 466 m. Ten LamaH numeric suffixes match the flood-profile number literally. At Nesměř the LamaH suffix is 3931 and the official profile is 393a. Its river, place, government hydrological code and coordinates support the link without assuming a general conversion rule.

These eleven pairs are absent from the original exact-identifier match. The earlier identifier-group split still placed three of the eleven across its train/test boundary. The augmented list includes 1,599 record pairs in all, including 193 involving LamaH, under the combined matching rules. Adding the eleven links leaves the 69-station U.S. forecast experiment unchanged because its targets are U.S. stations. The authors report 183 LamaH pairs and explained in their public response that they did not publish duplicate labels as a separate column. Their exact set of 183 cannot be recovered from the published aggregate. The LamaH station table in the paper-linked core v1.6 archive is byte-identical to the pinned v1.5 table.

Run `python3 czech_crosswalk/check.py --out OUTPUT` from this artifact directory to regenerate the comparisons. `czech_crosswalk/agency_evidence.csv` lists each official profile URL, yearbook page and table row, both government identifiers, river, site and national coordinates. `czech_crosswalk/sources.json` provides the yearbook digest, release and author-response URLs. The 0.5 km screen is a search rule for this Czech dataset. Close stations elsewhere can represent different rivers.

## Files and replay

- `metadata/data/` contains pinned core station metadata, GRDC metadata and its time-series identifier inventory. `metadata/inputs.sha256.json` gives their source checksums. `metadata/fetch_metadata.py --data DIRECTORY` can refresh the referenced files from the pinned archives.
- `metadata/audit.py --data metadata/data --out OUTPUT` recreates the earlier record-level audit. It matches 1,588 pairs under the exact-country-and-national-ID rule. The source paper reports 1,589, with the difference in the LamaH count. The individual missing match remains unidentified.
- `coordinates/check_locations.py --out OUTPUT` rereads the agency responses and regenerates all coordinate comparisons offline. Add `--compare-live` to compare those archived positions to the live agency services. The file `coordinates/sources.json` lists every query URL and response digest. Australian gauge and outlet fields are evaluated separately. Distances are great-circle kilometres on a sphere of mean radius 6,371.0088 km.
- `river/select_donors.py --out OUTPUT.csv` reproduces the station selection. `river/verify_ranks.py` verifies the station scores offline from twice the within-station average ranks. `river/results/gauge_scores.csv` includes every station, joint-day coverage, both donor IDs, both distances and both scores.
- `river/fetch_flows.py --data DIRECTORY` retrieves the 187 original daily series by ZIP-member range and checks each original uncompressed member against its SHA-256. `river/evaluate.py --data DIRECTORY --out OUTPUT` recomputes the entire paired evaluation from daily discharges. These commands take Python 3.10 or later. The original daily series are available from the archives below.

## Data and prior work

Caravan core v1.5, Frederik Kratzert and colleagues, CC BY 4.0. The original core draws on CAMELS-US, CAMELS-AUS, CAMELS-BR, CAMELS-CL, CAMELS-GB, HYSETS and LamaH-CE. Dataset record and original dataset references: https://zenodo.org/records/14673536

GRDC-Caravan v0.6, Claudia Färber and colleagues, Global Runoff Data Centre (BfG) and the contributing national services, CC BY 4.0. Dataset and catchment methodology: https://doi.org/10.5281/zenodo.15349031 and https://doi.org/10.5194/essd-17-4613-2025

USGS daily streamflow from CAMELS-US v1.2, distributed by NCAR. CAMELS data citation and archive mirror: https://doi.org/10.5065/D6MW2F4D and https://zenodo.org/records/15529996

National monitoring records are credited to Australia's Bureau of Meteorology, Brazil's Agência Nacional de Águas e Saneamento Básico, Environment and Climate Change Canada and the U.S. Geological Survey. The per-record source URLs are in the snapshots manifest. The prior Australian warning is in the GRDC contribution discussion: https://github.com/kratzert/Caravan/issues/26

The analysis derives new joins, great-circle distances, daily ranks and finite-sample scores from the attributed sources. The station and streamflow data retain their source terms.
