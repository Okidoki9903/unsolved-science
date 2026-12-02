# How much support do the oldest assigned-family fossil ages have?

In the original Silvestro et al. compilation, **141 of 177 families with more than one reference lose some support for their oldest possible fossil-age endpoint when one reference is removed**. The median largest loss is **7.4 million years (Ma)** across those 177 families. Another 21 families have only one reference and lose their entire archived record on its removal. This is a deterministic influence diagnostic of the observed record. It supplies one bounded empirical constraint relevant to BIO-10058, the apparent abrupt appearance of flowering plants. [Study](https://doi.org/10.1038/s41559-020-01387-8) · [Original CC BY 4.0 archive](https://doi.org/10.5281/zenodo.4290423)

## Data and endpoint calculation

The source contains **14,571 bibliographic occurrence records, 198 assigned extant families and 702 normalized reference labels**. The unit is a compiled record, not an independent specimen, collection or formation. All records, literal missing IDs and 2,972 repeated family–taxon–age–reference tuples are retained. The compilation was curated for family-level inference: it requires species and family assignments, includes only selected pollen, and excludes age intervals wider than 20 Ma. It does not comprehensively sample the earliest angiosperm record. The source study can include family stem as well as crown evidence.

For ages known only to fall within reported intervals `[min_i, max_i]`, the age of the oldest represented entry is enclosed by **`[max(min_i), max(max_i)]`**. These are reported-age enclosures, without a probability model. They are neither confidence intervals nor clade-origin intervals. Original ages are retained; geological intervals are not independently sampled or silently updated.

| Family/reference diagnostic | Families |
|---|---:|
| One reference: deleting it removes all records | 21 |
| Multiple references: some single deletion moves the older endpoint younger | 141 |
| Multiple references: every single deletion leaves the older endpoint unchanged | 36 |

In total, 162 of 198 families have only one reference supporting their oldest possible endpoint. The 7.4 Ma figure is the median **worst** single-reference loss among the 177 families retaining other records; it is not the expected loss from a randomly removed publication. For Papaveraceae, removing the Potomacapnos reference changes the archived family enclosure from `[113, 125]` to `[2.58, 3.6]` Ma. The 121.4 Ma older-endpoint loss demonstrates sparse backup in this compilation; it does not date the family's origin to 3.6 Ma. Reference labels themselves need not represent independent collecting events.

## Bounded anatomy and geological check

The ten records with `MaxAge >= 110 Ma` were selected after source inspection and enriched from their primary descriptions. They are a literature-informed early tail, without a random-sampling interpretation. `early_annotations.csv` records the source row, organ, named locality, stratigraphic unit, anatomical basis, qualification and primary DOI. Seven named locality groups reduce to four formation/group dependency labels of mixed stratigraphic rank. All five reproductive entries belong to two broad geological packages: the Figueira da Foz Formation and Potomac Group.

| Selected records | Rows | Oldest represented age enclosure (Ma) |
|---|---:|---:|
| All archived records | 14,571 | [113, 125] |
| Omit Potomacapnos as a Papaveraceae anchor | 14,570 | [106.75, 120] |
| Also omit Kajanthus as a Lardizabalaceae anchor | 14,569 | [106.75, 119] |
| Early-tail reproductive structures | 5 | [106, 120] |
| Those reproductive records outside Figueira da Foz | 3 | [104, 113] |
| Those reproductive records outside Potomac Group | 2 | [106, 120] |

The Potomacapnos leaf description explicitly permits broader stem placements. Kajanthus is a single flower originally assigned to Lardizabalaceae; a later primary analysis reports equally parsimonious placements in Lardizabalaceae and Berberidaceae. These are family-anchor sensitivities, retaining both fossils' broader angiosperm evidence. Their reported age ranges overlap the retained records' ranges; endpoint changes are not independently established age corrections. [Potomacapnos](https://doi.org/10.3732/ajb.1300250) · [Kajanthus description](https://doi.org/10.1080/00173134.2014.932431) · [Broader phylogenetic analysis, Table 2](https://doi.org/10.1002/ajb2.1538)

Aquia, archived Friiscarpus and Sapindopsis are associated reproductive and leaf organs from one Brooke assemblage, probably belonging to one plant species; they are not three independent discovery events. Monetianthus and Kajanthus come from different Portuguese localities assigned to the same broader formation. The full source table lacks organ, site, formation and collecting-effort fields, so this package cannot perform a global formation jackknife or fit a preservation rate. [Brooke organs](https://doi.org/10.2307/2419407) · [Monetianthus](https://doi.org/10.1086/605120)

## Reproduce and verify

Use Python 3.13 and `curl`; install the two small pinned dependencies with `python -m pip install -r requirements.txt`. Then run:

```sh
python reproduce.py cache rerun
```

The command downloads about 1.5 MB in two original files, checks their SHA-256 digests and the archive member digest, extracts all rows with openpyxl, and checks cell-for-cell agreement with the publisher's Supplementary Table 3. It recomputes every family/reference deletion and the six early-tail scenarios. A separate standard-library XLSX XML decoder verifies the original extraction and a separate sorting/grouping implementation verifies all numerical results, including 4,801 repeated-age-pair invariance checks. The 37 flat `benchmark.json` values must match within `1e-8`. Regenerated data, result tables, the verification receipt and a hash manifest remain in `rerun`. Downloaded workbooks are not distributed with this candidate. No original BBB origin-model fit is rerun.

The query choices were recorded after the archive schema and early records were seen and before the reference-deletion statistics were computed. This is retrospective descriptive analysis, without blinded or preregistered taxonomic reassessment. `protocol.md`, `sources.json` and `prior_contributions.json` retain the choices, attribution and immutable prior-submission pins.

## Relation to the open problem

The synthetic spec audit in [#2595](https://github.com/Okidoki9903/unsolved-science/pull/2595), repeated in [#3496](https://github.com/Okidoki9903/unsolved-science/pull/3496), already shows that occurrence change and recovery change can have identical likelihoods under Poisson thinning. This contribution adds a source-record endpoint/reference diagnostic and a bounded anatomical/provenance check. It does not claim a new general identifiability theorem. Sparse-record and placement concerns also predate this analysis in the scientific literature. [Published-study critique](https://doi.org/10.1101/2021.02.16.431478)

The true evolutionary origin, the reason for the apparent abrupt appearance, and independent recovery constraints remain unresolved. This is an analytical reduction; the catalog's experimental/expert-review stage has not been completed.
