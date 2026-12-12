# Matching annual counts can conceal different cyclone tracks

On the 104,389 distinct ERA5 tracks starting in 1980–2023 in the released Hodges–Saffin summary, two fixed rules selected **6,930 and 6,929 tracks**, yet only **4,262** were common. The rules disagreed on 5,335 individual tracks, giving a Jaccard overlap of **44.41%**. The two catalogs contained 3,613 and 3,629 ERA5 tracks with strong links to a qualifying IBTrACS tropical system, of which 3,384 were common. In individual years, the two total counts differed by as many as 24 tracks.

This is the lowest overlap among the 18 distinguishable monotone rules on the four released classifier flags when the mean annual total difference is at most one track and the mean annual strong-link count difference is also at most one. The pair is WCS versus H2017 **or** (WCSI **and** H2017-nolat).

An alternative benchmark fixes the published WCSI flag as one of the rules. The lowest overlap at a difference of at most one total track per year is **76.11%**, comparing WCSI (4,160 tracks) with WCS **and** H2017 (4,198 tracks). They disagree on 1,134 tracks. On the 22 later years, 2002–2023, the full-sample extremal pair gives opposite descriptive count slopes, +0.762 and −0.717 tracks per decade, while mean totals differ by only 0.727 track per year. Removing one year can reverse either fitted sign. The slopes describe sensitivity in the reanalysis tracking product.

| 1980–2023 comparison | Only first | Both | Only second |
|---|---:|---:|---:|
| Minimum overlap, all track IDs | 2,668 | 4,262 | 2,667 |
| Same pair, tracks with a qualifying IBTrACS link | 229 | 3,384 | 245 |
| WCSI-anchored minimum overlap, all track IDs | 548 | 3,612 | 586 |

## Census and exact enumeration

The summary repeats a track when candidate links across archives differ, so an ERA5 track is the counting unit. We retain each nonnegative ERA5 ID once and verify that its start time and four classifier flags agree across rows. A strong link applies when any row for the ERA5 ID has a nonempty IBTrACS ID, coded nature TS, and both the short and weak-match flags unset. Linked counts are counts of ERA5 IDs carrying such a link. A single IBTrACS system can link to multiple ERA5 IDs.

A fixed monotone rule cannot switch a track from accepted to rejected when any flag changes from fail to pass and all other flags are unchanged. We require the all-pass profile to be accepted and the all-fail profile to be rejected. Enumerating all 166 full truth tables satisfying these conditions gives 18 distinct choices on the nine observed flag profiles. An independent enumeration directly on the observed profiles gives the same 18 choices. For every pair, disjoint profile totals give the set intersection, union, and count differences. The script verifies the extremal overlaps again with explicit track-ID sets. It fits ordinary least-squares slopes with exact rational arithmetic, using one count per UTC start year.

The sample and matching flags come from the same public summary used by Hodges and Saffin. Bourdin and colleagues compared separate tracking algorithms and documented genuine differences in detected climatologies. Here the track trajectories stay fixed and only the event-classification rule changes. The result is a diagnostic of how much total-count agreement can conceal under these combinations. Strong links are archive metadata, and the optimized rule pair is a comparison rather than a proposed physical classification. [Hodges–Saffin data](https://doi.org/10.5281/zenodo.19825153) · [Bourdin et al.](https://doi.org/10.5194/gmd-15-6759-2022)

## Replay

Use Python 3.12 or newer with pandas and PyArrow. Run `python3 verify.py` to retrieve and hash the 9.4 MB source Parquet file, or pass a local copy with `--parquet`. The result record gives exact fractions, truth tables, and annual counts for the extremal pairs.
