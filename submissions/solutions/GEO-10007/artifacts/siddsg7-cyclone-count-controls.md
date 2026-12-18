# A matched-fix count of tropical cyclones can reverse with the wind threshold

NOAA’s IBTrACS combines storm tracks contributed by different agencies. We counted 2000–2023 storm IDs under the same time, location, storm-type and duration rules using its US and responsible-agency wind fields. The goal is to specify an observational target for the catalog’s question about cyclone counts. Interagency differences and sensitivity to duration have both been documented. This control measures their joint effect when the agencies are evaluated at identical available fixes. [IBTrACS v4.01](https://doi.org/10.25921/82ty-9e16), [IBTrACS method](https://doi.org/10.1175/2009BAMS2755.1), [global agency comparison](https://doi.org/10.1175/MWR-D-14-00021.1), [Atlantic duration sensitivity](https://doi.org/10.1175/2009JCLI3034.1).

## Definition of the counted observable

The source is the global `since1980` CSV, retrieved on 30 November 2026. Use archive `SEASON` values 2000–2023 inclusive, `TRACK_TYPE=main` and `NATURE=TS` at 00, 06, 12 and 18 UTC. In `NATURE`, `TS` means tropical phase. Apply the wind cut separately. Attribute each `SID` to the basin of its first retained fix before splitting by available wind measurements. Count that ID at most once under each rule. This yields 2,437 candidate storm IDs with 55,058 retained fixes.

Each wind field is thresholded at ≥34 or ≥64 knots. A storm qualifies with one, five, or nine consecutive qualifying six-hourly fixes. The longer rules require a sampled run spanning 24 or 48 hours, respectively. Any missing fix or value below threshold breaks the run. These rules use sampled endpoints and make no claim about continuity between measurements.

The `all_available` comparison uses each field wherever that field is present. The `paired` comparison retains the 43,752 fixes with both fields present and uses the same fixes for both counts. The `paired_original` check keeps 43,743 fixes with `IFLAG` values `O` or `V` for both sources, using the documented agency mapping and excluding unknown mappings. The North Atlantic provides a source-agreement control. The additional western North Pacific comparison is limited to original winds from `jtwc_wp` and `tokyo` at the same fixes. The numerical cut compares published wind values in their agency-specific averaging conventions. [IBTrACS column and interpolation documentation](https://www.ncei.noaa.gov/sites/default/files/2025-09/IBTrACS_v04r01_column_documentation.pdf), [interagency wind estimates](https://doi.org/10.1175/2009MWR3123.1).

## Results

| Scope and eligibility | Minimum wind | Qualifying fixes | US count | WMO count | US only | WMO only |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Global, all available | 34 kt | 1 | 2,074 | 2,023 | 112 | 61 |
| Global, paired | 34 kt | 1 | 1,997 | 1,980 | 37 | 20 |
| Global, paired | 34 kt | 5 | 1,763 | 1,755 | 51 | 43 |
| Global, paired | 64 kt | 1 | 1,093 | 1,002 | 101 | 10 |
| Western North Pacific, original JTWC/Tokyo pairs | 34 kt | 1 | 537 | 554 | 0 | 17 |
| Western North Pacific, original JTWC/Tokyo pairs | 64 kt | 1 | 349 | 300 | 51 | 2 |
| Western North Pacific, original JTWC/Tokyo pairs | 34 kt | 5 | 483 | 511 | 0 | 28 |
| Western North Pacific, original JTWC/Tokyo pairs | 64 kt | 5 | 297 | 266 | 36 | 5 |

At 34 knots, the global paired counts differ by 17 even though they disagree on 57 storm IDs. The all-available difference is 51. Restricting to observed paired support reduces each field’s eligible evidence and changes the target, because storms with missing data are excluded or their sampled runs become shorter. On the two named western North Pacific sources, the direction of the count difference reverses when the wind cut rises from 34 to 64 knots. That reversal persists when five consecutive fixes are required. Across all basins, the 17,915 paired fixes for which both fields name the same source have zero wind differences. The North Atlantic paired storm counts agree under all six threshold-and-length rules.

For a benchmark comparing modeled and observed counts, specify the storm identifier, basin attribution, best-track source, wind convention, coverage rule and required duration. Publish the paired agreement table alongside aggregate totals. These results quantify dependence on counting rules for recorded storm IDs. Estimates of missed systems, homogenized frequencies and the physical causes of genesis require additional evidence. [Earlier catalogue specification audit](https://github.com/Okidoki9903/unsolved-science/blob/82dd7acb7e1ef3edb005567ecf5ba890182bf8f3/submissions/solutions/GEO-10007/0jz-spec-audit-tropical-cyclone-count-illposed.json).

## Replay

The gzip input is a frozen projection of the nine fields needed for this calculation. Run `python3 siddsg7-cyclone-count-controls.py --write-annual-counts replay-annual.csv > replay-results.json` with the artifacts together. The program cross-checks every run by directly looking for all required timestamps in a qualifying block. The JSON contains pooled results. The annual CSV contains each season’s basin counts and matched membership counts.

To repeat the projection from NOAA, use `--raw` with the [v04r01 global since-1980 source CSV](https://www.ncei.noaa.gov/data/international-best-track-archive-for-climate-stewardship-ibtracs/v04r01/access/csv/ibtracs.since1980.list.v04r01.csv). The raw SHA-256 from retrieval was `5a99522789ec4c8581477cbe2bfdb4f231b27a0c9209c96c828cedee321b84fd`. This live dataset can be revised. The frozen projected input supports exact replay.
