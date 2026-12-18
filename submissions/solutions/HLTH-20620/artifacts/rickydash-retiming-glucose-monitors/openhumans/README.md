# A short independent human glucose-record overlap

Open Humans' public Nightscout releases contain one donor with timestamped glucose records explicitly labelled both Dexcom and Medtronic. **Nineteen unique cross-stream pairs fell within two minutes. Their mean absolute difference was 12.63 mg/dL. The smallest possible mean difference after any one-to-one reassignment of those same 19 readings was also 12.63 mg/dL.** These are uploader-labelled streams from one donor. The release supplies neither hardware identifiers establishing two independent sensors nor a cohort of paired wearers.

## How the recordings were selected

On 2 December 2026 the specific public LibreView data type listed zero files. The generic continuous-glucose data type listed 72 files from Nightscout Data Transfer. Eighteen were glucose-entry archives from eight public members. Seven members contributed numeric timestamped sensor glucose values. The 968,863 input rows include repeated exports. Within a member, a device string had to identify exactly one manufacturer. Only one member had two distinct explicit manufacturer strings. Other members had one identifiable manufacturer or collector names such as xDrip, which can transmit data from different sensors. No member identifiers, dates of individual observations or glucose records are redistributed here. [Public-file API](https://www.openhumans.org/public-data-api/) · [Generic CGM files](https://www.openhumans.org/api/public/datatype/2/datafiles/) · [LibreView-specific files](https://www.openhumans.org/api/public/datatype/22/datafiles/) · [Uploader documentation](https://nightscout.github.io/uploader/uploaders/)

For the two-vendor member, after merging consistent duplicate timestamps and restricting to 40–400 mg/dL, the streams had 248,780 and 16,967 distinct eligible timestamps, respectively. One conflicting Medtronic timestamp was dropped. The two streams had timestamps on just one common UTC day. We paired original records chronologically, maximizing the number of eligible pairs, then minimizing total clock difference. The glucose values played no role in the time matching. Each tolerance below had a unique optimal chronological matching. At the primary tolerance the entire bipartite graph comprised 19 disjoint edges, so there was no choice of partner. [Protocol](./protocol.md) · [Primary Nightscout field definitions](https://github.com/nightscout/cgm-remote-monitor/blob/master/lib/server/swagger.yaml)

| Maximum time difference | Pairs | Mean time-matched absolute difference (mg/dL) | Lowest mean after reassignment (mg/dL) | Fraction remaining |
| --- | ---: | ---: | ---: | ---: |
| Exact time or 60 seconds | 0 | — | — | — |
| 120 seconds | 19 | 12.63 | 12.63 | 100% |
| 150 seconds | 19 | 12.63 | 12.63 | 100% |
| 300 seconds | 22 | 13.18 | 13.18 | 100% |
| 900 seconds | 30 | 14.00 | 13.07 | 93.33% |

At 120 seconds, the total absolute discrepancy was 240 mg/dL across 19 pairs and no pair had equal values. The median clock difference was 97.075 seconds. The median is a separation between recorded timestamps and does not estimate physiological lag. Paired midpoints spanned 250 minutes with a largest gap of 80 minutes. Splitting at gaps above 15 minutes gave blocks of 3, 11 and 5 pairs. Reassignment within those blocks also left the whole discrepancy. The 100% result persisted after deleting any single pair and when widening the glucose range to 20–600 mg/dL. The wider 900-second matching changes which observations enter the comparison.

The lower bound permits every permutation of the retained observations. A time shift that discards or replaces them is a different question. The source does not establish placement, calibration, wear protocol, or reference glucose. The case is too short for the original CGMacros rule of a calibration day followed by three eligible days. It supplies no population estimate, clinical accuracy comparison or evaluation of a correction trained on an earlier day. [Original submission](https://github.com/Okidoki9903/unsolved-science/pull/3853)

## Reproduce

Use Python 3.11 or later, curl, NumPy and SciPy. The reference run used NumPy 2.3.5 and SciPy 1.17.0. Install this directory’s pinned requirements and run the checks here.

~~~sh
python audit.py > replay.json
cmp replay.json results.json
python verify_sql.py
~~~

The main script queries the documented public data-type endpoints, reads publicly shared archives in memory, deduplicates within manufacturer, and solves the chronological time-matching problem. It verifies the optimum with an unrestricted bipartite assignment and checks the glucose reassignment cost by integrating the empirical CDF difference. The independent SQLite script fetches the archives again, rebuilds the two-minute candidate graph from the original fields, and compares its chronological total to an independent rank-based calculation. The aggregate SHA-256 of the lexicographically sorted compressed-archive SHA-256 digests, joined by newlines with a final newline, is `8a548df6b71b07059bf0863dc47c59cc5335698407a11cdc13a5b5508abb5ea5`. Open Humans members control public availability, so a later public snapshot may differ. [Exact results](./results.json) · [Independent SQL check](./verify_sql.py)
