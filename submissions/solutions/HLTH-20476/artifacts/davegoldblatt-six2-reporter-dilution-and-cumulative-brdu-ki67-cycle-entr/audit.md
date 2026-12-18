# Six2 reporter dilution and cumulative BrdU/Ki67 cycle-entry labelling give identical values under 'all survivors divide once' and 'few progenitors divide three times'; clone size separates them

Constructed inputs (illustrative, not source data): a tubule segment of 56 cells loses 28, leaving 28 survivors. Scenario A (dedifferentiation): each of the 28 survivors divides once, giving 28 × 2 = 56 cells. Scenario B (scattered progenitors): 4 of the 28 survivors are progenitors that each complete three divisions, giving 4 × 8 = 32 cells, and the other 24 survivors enter S-phase but do not complete division, giving 32 + 24 = 56 cells.

Observables. Six2-lineage reporter: 56 of 56 cells labelled in both scenarios, because all tubular epithelium descends from the tagged embryonic precursors, so no dilution either way. Restored cell number: 56 in both. Cycle-entry label, read cumulatively (a cell counts as positive if it or its ancestor took up BrdU or was Ki67-positive at any point after injury, with the label available throughout repair and still detectable after three divisions): every final cell is either a daughter of a labelled cell or an arrested labelled cell, so 56 of 56 in both. This equality is for the cumulative index only. A single-timepoint Ki67 or pulse-BrdU index depends on when it is sampled, because scenario B needs three successive rounds of division and scenario A one, so a time course could differ even where the cumulative index does not. Clone size: scenario A gives 28 clones of size 2; scenario B gives 4 clones of size 8 and 24 of size 1. Among the observables listed, the one that separates the scenarios is the one that counts completed divisions per identified starting cell. Measurements outside that list could also separate them: if the 24 arrested cells in scenario B completed DNA replication, 24/56 = 3/7 of final cells would carry more than a diploid DNA content, against none in scenario A. If arrest is disallowed, the labelling index in B falls to 32/56 = 4/7, which shows that the index discriminates only under the assumption the review disputes.

Locators: the paragraph on the Six2 lineage study and its BrdU/Ki67 caveat, the paragraph on functional recovery versus tissue integrity, and the first figure caption. Scope: the numbers are a constructed existence proof of non-identifiability for these observables. They do not estimate real division rates and do not favour either hypothesis.

## Proposed acceptance rule

A submission is accepted as discriminating between the hypotheses only if it predicts, and is scored on, an observable that differs between them. The minimum is the distribution of clone sizes (completed divisions per surviving labelled cell) from labelling restricted to a defined subpopulation. Fits to reporter dilution, cycle-entry labelling index, total cell number or functional recovery are recorded as consistency checks with zero discriminating weight. Any labelling-index term must state whether entry is assumed to imply division.

## Exact checks

- `28*2 = 56`
- `4*8+24 = 56`
- `56-28 = 28`
- `32/56 = 4/7`
- `24/56 = 3/7`

[Publication](https://doi.org/10.1093/ndt/gfv262) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC4967725/)
