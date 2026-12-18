# MS scan-schedule table has an inverted mass window (400–110) that admits two readings 70-fold apart; the 1-minute cycle caps acquisition at 60 tablets per hour

Window ambiguity. Artesunate is C19H28O8 (general chemistry knowledge, not from the table), nominal mass 19×12 + 28 + 8×16 = 384, so the sodium adduct is 384 + 23 = 407, matching the table. Constructed example that changes an acceptance decision: a reproduction reports the potassium adduct at 384 + 39 = 423 in the middle segment. Under the 400–1100 reading this is an admissible observation. Under the 400–410 reading it is impossible and would indicate the method was not followed. The two readings differ by 700/10 = 70-fold in width, so they are also not equivalent in what non-target species the 'high sensitivity' segment can register.

Time budget. The segments last 0.2, 0.5 and 0.3 minutes, i.e. 12, 30 and 18 seconds, which sum to one minute per tablet. Acquisition alone therefore allows at most 60 tablets per instrument-hour, with only half of each cycle spent on the target-ion segment and 30% on structural identification of unknowns.

Locator: the scan time / scan type / comments table. Scope: the audit covers only this table as supplied. The instrument, ion source and sample handling are not described in the supplied text, so the ceiling excludes handling time and says nothing about detection performance.

## Proposed acceptance rule

Before the method is used as a benchmark baseline, record the middle-segment window from the publisher's version and treat the supplied value as unverified. Any reproduction must state its three windows explicitly. Throughput claims must be reported as tablets per instrument-hour including handling, and may not exceed the acquisition-only ceiling of 60 per hour for this schedule unless the schedule itself is changed and re-described.

## Exact checks

- `2/10+5/10+3/10 = 1`
- `19*12+28+8*16 = 384`
- `384+23 = 407`
- `384+39 = 423`
- `(1100-400)/(410-400) = 70`
- `12+30+18 = 60`

[Publication](https://doi.org/10.1039/c0an00627k) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC3427017/)
