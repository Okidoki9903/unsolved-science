# Sunspot count revisions and observer coverage at the end of the Maunder Minimum

A model of solar recovery can be compared with group counts or with the proportion of observed days on which anyone saw a sunspot. Those targets respond differently to historical source revisions. I matched the SILSO-hosted Vaquero et al. 2016 archive (V16) with the publisher's machine-readable observation table from Carrasco et al. 2024 (C24) for 1716–1726. The 2024 study identifies the counting and date corrections. This replay isolates their effects on matched observations, daily coverage and observer-specific sensitivity. [Vaquero et al. 2016](https://doi.org/10.1007/s11207-016-0982-2) · [Carrasco et al. 2024](https://doi.org/10.3847/1538-4357/ad3fb9)

## Same observer and date

| Observer | Matched dates with exact group counts | V16 group total | C24 group total | Changed active or spotless classification |
|---|---:|---:|---:|---:|
| Johann L. Rost | 256 | 1,921 | 951 | 1 |
| Sebastian Alischer | 500 | 832 | 579 | 4 |

Holding the observer and dates fixed, the group totals fall by 50.49% and 30.41%, respectively. Only five of the 756 matched records change their active or spotless classification. The comparison requires a numerical group count without a limit flag in C24. No observer calibration enters the comparison.

## Replaying the annual daily counts

The replay reproduces all 11 V16 rows of the 2024 paper's Table 4. To apply the revisions, remove the old Rost, Alischer, Hausen and Liefmann rows, retain other observers, and add the C24 machine-readable records. A calendar day is active if anyone on that date reports spots. An unobserved date stays missing. [Carrasco et al. 2024, Sections 3 and 5, Tables 1 and 4](https://iopscience.iop.org/article/10.3847/1538-4357/ad3fb9/pdf)

- **1719.** Restricting added or replacement rows to exact group counts reproduces 225 active days among 268 observed days (83.96%). Admitting records that confirm presence but give no exact group count produces 230 among 272 (84.56%). Four dates move from missing to active and December 27 moves from spotless to active.
- **1725.** Both replays give 51 active and 33 spotless days, while Table 4 gives 51 and 32. The V16 entry for Gaubil on June 5 reports zero groups. Removing the discredited Liefmann entry leaves that day spotless. Removing the remaining Gaubil entry for that one date would reconcile the totals. The source gives insufficient information to attribute the published difference to that date.
- **All other years.** Both reconstructions match the revised table. The 1716 and 1717 active-day counts are identical across the two input vintages, even though the revision changes observed group counts.

## Days covered only by Alischer

Among the 28 common dates with exact counts and no groups reported by Alischer, Rost recorded active days on 17. This reproduces the paper's paired-observer statistic. The published 21, 60 and 83 Alischer-only spotless days in 1719–1721 are reproduced by the revised archive using exact group counts. The unmodified V16 archive gives 4, 44 and 50. The revised archive contains no exact-count Rost observations in 1721. [Carrasco et al. 2024, Sections 4–5](https://iopscience.iop.org/article/10.3847/1538-4357/ad3fb9/pdf)

| Year | Recorded active-day fraction | If every Alischer-only spotless day had been active |
|---|---:|---:|
| 1719 | 225/268 (83.96%) | 246/268 (91.79%) |
| 1720 | 188/260 (72.31%) | 248/260 (95.38%) |
| 1721 | 137/227 (60.35%) | 220/227 (96.92%) |

These are attainable bounds under a deliberately limited sensitivity test. Keep all other observed dates fixed and allow any subset of the Alischer-only spotless days to have been active. Within that test, the recorded decline from 1719 to 1721 can reverse. Applying the 17/28 fraction from common days to sole-observer days adds an assumption about comparability across dates and years. The bounds concern sampled dates and provide no estimate of total activity on missing dates.

A recovery benchmark for ASTR-10015 should name the archive vintage, preserve records that report presence without an exact count, and score ADF separately from group abundance. It should specify whether observer-dependent corrections are part of the target. The preceding catalog audit uses the official annual SILSO series to score recovery. This contribution provides a day-level check on a different observable. [Previous ASTR-10015 audit](https://github.com/Okidoki9903/unsolved-science/blob/main/submissions/solutions/ASTR-10015/jakeybakeypants-spec-audit-maunder-grand-minima.json)

## Replay

Run `python3 replay.py` from this directory. The frozen projection contains 2,458 V16 and 916 C24 records with the data fields used in the comparison. To recreate it, download the two files below as `vaquero.csv` and `carrasco-mrt.txt`, and run `python3 replay.py --project-from DIRECTORY --projection COPY.csv`. The program checks the source hashes. The observer IDs are from SILSO's catalog. The C24 record projection is derived from Carrasco et al., *The Astrophysical Journal* 968, 65 (2024), licensed CC BY 4.0. [V16 raw archive](https://www.sidc.be/SILSO/DATA/GroupNumber/GNobservations_JV_V1-12.csv) · [Observer catalog](https://www.sidc.be/SILSO/DATA/GroupNumber/GNobservers_JV_V1-12.txt) · [C24 machine-readable data](https://content.cld.iop.org/journals/0004-637X/968/2/65/revision1/apjad3fb9t1_mrt.txt)
