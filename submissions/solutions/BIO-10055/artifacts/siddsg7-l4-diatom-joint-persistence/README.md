# The largest sets of L4 diatoms detected together throughout the calendar

The L4 occurrence archive contains 1,183 ship sampling events in the
Western English Channel, from 5 October 1992 through 7 December 2020.
Every result requires all taxa in the set to be recorded at the same
sampling event. The dates of joint detection are then grouped by
calendar month. In the stricter design, the same set of taxa must
pass separately in each month in 1992–2005 and in 2006–2020.

At the 10% threshold, **four named species** were recorded together
in at least one in ten visits in every calendar month. This remains
true when omitting any single sampled year. Under the 24 month-by-era
constraints, the exact maximum is **three species or six genera**.
In that design 13 species individually meet the detection threshold.
Only three can be required to do so jointly. One three-species
witness occurs in at least 14.3% of events in every month-by-era
group. The six-genus witness occurs in at least 12.5% of every group.
These are observed joint detections from individual visits.
They do not rely on combining a series of different visits into
one species list.

| Event grouping | Rank | At least 5% per group | At least 10% per group | At least 20% per group |
|---|---|---:|---:|---:|
| Calendar months | Species | 5 | 4 | 3 |
| Calendar months | Genus | 8 | 7 | 5 |
| Month × era | Species | 4 | 3 | 2 |
| Month × era | Genus | 7 | 6 | 4 |
| Every single-year omission × month | Species | 5 | 4 | 3 |
| Every single-year omission × month | Genus | 7 | 6 | 5 |

## Sample and upper bound

The primary data are the archive's presence records with class
Bacillariophyceae. Species are keyed by the archived scientific-name ID.
For the genus analysis, a named species or a genus-level occurrence
counts for its genus, once per event. Unresolved higher ranks do not
supply genus or species detections. The cutoff at 2006 gives two long
time spans around an identification change reported in the archive
metadata. The analysis uses every dated event as a denominator.
The observation unit is a field sampling event.

For each taxon, store a bit set of recorded events. Intersect these
sets for a candidate cohort and test its event count against
the exact ceiling of the chosen proportion times the sample size
in every group. Adding taxa can only decrease these counts. An
enumeration that prunes failed intersections gives the maxima and
their explicit witnesses. A separate upper-bound check picks a single
event stratum. Any feasible cohort larger by one has to appear in at
least one actual event of that stratum. The verifier independently
enumerates all subsets of that size in those events and rules them out
against the full constraints. This tests 396 distinct four-species
candidates and 48 distinct seven-genus candidates for the primary 10%
month-by-era results.

The occurrence and measurement extensions are separate. In 1,181
events the instrument measurement links to the first occurrence.
The archive includes one instrument measurement whose linked
occurrence ID belongs to a different event. This calculation uses
the occurrence table's event and taxon records for all detections.
It draws no concentration inference from the measurement extension.

## Replay and scope

Run with Python 3.10+.

```sh
curl -fL 'https://www.dassh.ac.uk/ipt/archive.do?r=l4_phyto_time_series' -o l4.zip
python verify.py l4.zip
```

The verifier pins three uncompressed archive members by SHA-256,
recomputes the maxima, and checks the reported witness counts.
The output includes the taxa and exact per-stratum denominators.

These are finite-sample co-detections. Recording a taxon reflects
the sampling and identification protocol. The result addresses
whether the same named taxa recur together across seasonal and era
strata. Growth, competitive interactions, and the mechanisms that
maintain those taxa remain open.

Source data are by Widdicombe and Harbour, Plymouth Marine Laboratory,
from Western Channel Observatory Station L4. The Marine Biological
Association DASSH archive is released under CC BY 4.0. The matched-lake
analysis in the project's PR #3872 estimates additional richness from
pooling cohorts across seasons. The present analysis instead certifies
joint detections in the coastal archive and provides exact upper
bounds on the size of a recurring group.
[Open DASSH archive and licence](https://www.dassh.ac.uk/ipt/resource?r=l4_phyto_time_series) ·
[Widdicombe and Harbour data record](https://doi.org/10.5285/c9386b5c-b459-782f-e053-6c86abc0d129) ·
[Earlier L4 community study](https://doi.org/10.1093/plankt/fbp127) ·
[Seasonal lake comparison](https://github.com/Okidoki9903/unsolved-science/pull/3872)
