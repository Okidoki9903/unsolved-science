# A repeated random seed in the published 40-node experiments

Pastva and colleagues’ archive contains 180,405,387 network records across 56 experimental conditions. Each row reports the number of nodes, nominal in-degree, effective average in-degree and whether any motif-avoidant attractor was found. We recomputed the positive counts and denominators from every original TSV, screened every condition’s final eight complete cohorts for a previous identical sequence, then independently compared the raw, unmodified TSV bytes wherever a repetition was detected. Two conditions contained such a terminal repetition. [Original experiment archive](https://doi.org/10.5281/zenodo.13860057) · [Complete file counts and checksums](results/archive-counts.json)

| 40-node experiment | Two inputs per node | Three inputs per node |
|---|---:|---:|
| Total archived rows | 78,142,938 | 16,360,449 |
| Positive rows | 1,000 | 1,000 |
| Archived frequency | 0.00127971% | 0.00611230% |
| Rows before first periodic cohort | 25,692,275 | 5,815,300 |
| Rows in one complete period | 130,225 | 7,313,850 |
| Positive rows in one period | 1 | 454 |
| Complete period copies and trailing rows | 402 copies + 100,213 rows | 1 copy + 3,231,299 rows |
| Rows before any cohort seed repeats | 25,822,500 | 13,129,150 |
| Positive rows before any cohort seed repeats | 598 | 793 |
| Frequency counting each visited seed once | 0.00231581% | 0.00603999% |

For two inputs, 52,320,438 rows after the first visit to the entire cycle reuse previously generated cohorts. The period occupies exactly 2,116,291 bytes of original TSV. All 402 full copies are byte-identical, and the last 100,213 rows equal its prefix. For three inputs the complete period occupies 118,851,588 bytes and the remaining 3,231,299 rows match its prefix. The final eight complete cohorts were unique in the other 54 logs. Shorter repeats, and random coincidences among individual networks, are outside that screen. [Direct byte comparisons](results/raw-repetition.json) · [Cohort-by-cohort results](results/archive-periods.json)

## Why the experiments repeated

The archived driver initializes Python’s random generator once and selects the seed for each new cohort with a draw from the inclusive range $0$ through $10^{12}$. The called generator then reseeds that same global generator with the selected value. Once a cohort seed repeats, the same input lists and truth tables are drawn again. The following seed also repeats, and this continues deterministically. The network size, input count and cohort size are fixed within each experimental condition. [Archived driver](https://doi.org/10.5281/zenodo.13860057) · [Generator implementation](https://github.com/jcrozum/pystablemotifs/blob/4b5c88e68cc4c8d61a2358a24991bd12c50ccbd5/pystablemotifs/random_boolean_networks.py)

We independently followed the published initial seed 123456789, CPython’s integer seeding and sampling behavior, and the generator’s numbers of draws. Each cohort contains 25 networks at $N=40$. Using zero-based cohort indices, seed 496478410230 first appears at 1,027,691 and recurs at 1,032,900 in the two-input experiment. The difference is 5,209 cohorts, exactly 130,225 networks. In the three-input experiment seed 287909570619 recurs at cohorts 232,612 and 525,166, a difference of 292,554 cohorts, exactly 7,313,850 networks. These two independent seed replays predict the observed starting points and periods exactly. Twelve initial two-input cohort seeds also agree with calls to the Python standard library. [Two-input seed recurrence](results/seed-cycle-2.csv) · [Three-input seed recurrence](results/seed-cycle-3.csv) · [CPython implementation](https://github.com/python/cpython/blob/v3.11.3/Lib/random.py)

## Which circuits produced the positive results?

For the two-input condition we regenerated the actual input pairs and both local truth tables wherever an autonomous two-node circuit was possible, through the first full cycle. Only the regenerated inputs and local truth tables selected these networks. The resulting 534 predicted host networks all have a positive label at precisely the corresponding archive row. Effective in-degrees at 616 additional probe rows agreed with the originals. Among the 598 positive networks before a cohort seed repeats, **534 (89.30%) contain the two-node parity circuit**. The sole positive within the repeated cycle is one of these. The other 64 positive networks require a different explanation. This result directly measures how often a simple sufficient mechanism was present in the reproducible portion of this particular ensemble. [Regenerated circuit locations](results/parity-pair-rows.csv) · [Verification against original labels](results/seed-validation.json)

In the discussion of Figure 2, the paper describes the two-input probabilities for $N\ge20$ as below 0.001%. The original tables give 0.008975%, 0.003928% and 0.001280% at 20, 30 and 40 nodes, respectively. The two- and three-node circuit calculation alone places the population probability at 40 nodes at or above 0.00201132%. The repeat explains why counting the full 40-node archive yields a lower frequency than counting each visited cohort once. [Published discussion](https://doi.org/10.1007/s00285-025-02235-8) · [Counts](results/archive-counts.json) · [Exact bound](results/ensemble-bounds.json)

The reported one-pass frequencies describe the visited cohort seeds. Their sampling distribution can still depend on the deterministic seed path and on the stopping rule. The mathematically established population quantity is the lower bound for the specified random-network law. The new calculations apply to the synthetic $N$–$K$ ensembles and the two affected simulations. The paper’s study of 230 published biological models is a separate dataset. [Proof of the ensemble probability floor](proof.md) · [Original study](https://doi.org/10.1007/s00285-025-02235-8)
