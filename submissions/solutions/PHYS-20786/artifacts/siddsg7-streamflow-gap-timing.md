# Seven missing days can change the annual maximum of daily mean streamflow

Blöschl et al. ask how flood-rich periods arise and whether they are changing (question 9), and how hydrological measurements can resolve fluxes at different time scales (question 16). This control measures how a short gap can change the annual maximum used in an analysis of extremes. It uses approved USGS daily means and artificial outages. [Blöschl et al., table 1](https://doi.org/10.1080/02626667.2019.1620507), [USGS daily statistics documentation](https://waterdata.usgs.gov/statistics-documentation/).

## Data and comparisons

Six geographically dispersed USGS gauges were selected for this benchmark. They are a convenience sample. The snapshot contains all 52,596 daily observations from water years 2001–2024, covering October 1, 2000 through September 30, 2024. Each station-year has every expected date. The published approved data include 3,202 observations marked estimated, sometimes alongside another qualifier. The snapshot preserves those qualifiers and the per-station JSON lists the API queries. The statistic is the largest daily mean discharge in each water year. The USGS annual instantaneous peak-flow series is a separate measurement. [Daily data API](https://api.waterdata.usgs.gov/docs/ogcapi/), [USGS measurement definitions](https://api.waterdata.usgs.gov/download/).

Each comparison masks seven consecutive days and then recomputes the maximum from the retained observations. The script enumerates each of the 51,732 possible within-year placements. Each probability is computed within a station-year and then averaged with equal weight across station-years.

- **Uniform across the year** samples each possible seven-day window with equal probability.
- **Fixed seasonal month** uses the most common month of each station's annual maximum in 2001–2012, breaking ties by the order of months in a water year. Starting positions are uniform over gaps fully within that month. This control is evaluated on 2013–2024.
- **Same monthly coverage** uses all windows that remove exactly the same number of days in each calendar month as the gap centered on the annual maximum. This retrospective comparison uses the known maximum date. In 35 station-years the centered gap crosses a month boundary and fixes a unique window under the matching rule.
- **Centered on the maximum** uses the first day attaining the annual maximum, with three days removed on each side. At the water-year boundary the gap moves inward to keep seven days.

## Results

| Gap placement | Full period, maximum reduced by at least 10% | Held-out period, maximum reduced by at least 10% |
| --- | ---: | ---: |
| Uniform across the year | 1.28% | 1.32% |
| Fixed seasonal month | — | 3.09% |
| Same monthly coverage as centered gap | 30.70% | 34.99% |
| Centered on the maximum | 105 of 144 station-years | 54 of 72 station-years |

The median loss for the centered gap over all station-years was 19.22%. A loss of at least 10% occurred in 100 of the 138 station-years where both the full and retained maxima carried no qualifier. At the Choptank River gauge (USGS-01491000) in water year 2012, masking December 5–11 reduced the maximum daily mean from 3,360 to 730 ft³/s. Masking December 1–7 left the 3,360 ft³/s value intact. Both datasets retained 359 of 366 daily records and 24 of 31 December records. Among the 25 December windows, seven lowered the maximum by at least 10%.

Annual and monthly coverage can therefore agree while the measured extreme differs substantially. A benchmark using annual maxima of daily means can use this control to test a declared gap-handling method, including a seasonal outage case and a flow-dependent outage case. These are artificial gap placements applied to observed records. The reported probabilities describe the specified sampling rules and stations. Actual outage mechanisms, subdaily peaks, event causes, and flood-trend attribution require further evidence. The earlier internal-gauge submission for this catalog entry covers a different observation problem. [Internal-gauge submission](https://github.com/Okidoki9903/unsolved-science/pull/892).

## Reproduction

Run `python3.10 siddsg7-streamflow-gap-timing.py` or use a newer Python interpreter. The default uses the attached gzip CSV snapshot. The script independently verifies each window's calculated maximum by directly deleting the missing days and taking a new maximum. It emits retained maxima and exact window counts for each station-year, plus aggregate percentages. Use `--refresh` to fetch the currently available source records from the USGS. Published records can be revised, so the frozen snapshot supplies the inputs for exact replay.
