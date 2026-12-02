# Counting paired reference annotations

Sunoqrot et al. (2022) report 3,369 MRI inventory cases, 2,240 with lesion delineations and 56 with matched histopathology. They flag overlap across datasets. Treat these as the printed totals and temporarily suppose both annotations are attributes of the same inventory records. If $k$ records have both attributes, the four cell counts are

| Both | Outline only | Histopathology only | Neither |
|---:|---:|---:|---:|
| $k$ | $2240-k$ | $56-k$ | $1073+k$ |

Nonnegativity gives exactly $k=0,\dots,56$. Every integer in that range gives a table with the printed margins. This is a bound on what can be inferred from the totals alone.

## Check the units in Table 1

| Dataset | MRI cases | Pathology images as printed | Maximum one-to-one pairs within the row |
|---|---:|---:|---:|
| PROSTATE-MRI | 26 | 26 | 26 |
| Prostate Fused-MRI-Pathology | 28 | 16 | 16 |
| TCGA-PRAD | 10 | 14 | 10 |

The three pathology counts sum to 56. Within these rows, a one-to-one match can yield at most $26+16+10=52$ pairs if each listed pathology item can serve at most one MRI case. The upper bound addresses only that interpretation of these three rows. Aggregate counts do not reveal patient identity, cross-row links, how many sections correspond to one case, or how the authors obtained their paired-case total.

A benchmark using actual paired labels should report the counting unit, dataset versions, case-level linkage and deduplication. The arithmetic here uses published aggregates and entails no patient-level or performance claim.

[Source, Table 1 p. 4 and inventory description p. 3](https://www.procancer-i.eu/wp-content/uploads/2025/05/41747_2022_Article_288.pdf#page=4)
