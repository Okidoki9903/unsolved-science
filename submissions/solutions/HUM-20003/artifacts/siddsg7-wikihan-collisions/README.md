# Identical WikiHan input forms can require different reconstructions

On the 5,165 rows of the published WikiHan reconstruction splits, at least **189 rows** must be wrong under exact single-answer scoring for a deterministic predictor whose input is the released daughter tokens and language labels. Some different Middle Chinese targets have exactly the same modern-language evidence. When the input retains the other recorded pronunciations alongside the released first choices, the same bound falls to **84 forced errors**. On the published test split, 141 of 1,033 rows have an exact released input already present in training. That recurrence falls to 69 on the enriched representation.

The contribution addresses the protoform-reconstruction topic in List's article. The existing catalog audit concerns a separate task, loanword detection. This audit uses the fixed WikiHan splits from the ACL semisupervised work and the original TSV from the preprocessing repository. [List's open problems](https://doi.org/10.12688/openreseurope.16804.2) · [WikiHan data paper](https://aclanthology.org/2022.coling-1.314/) · [ACL benchmark paper](https://aclanthology.org/2024.acl-long.788/) · [Earlier catalog audit](../../jakeybakeypants-spec-audit-held-out-loanword-detection.json)

## Identical evidence and exact-score bounds

An input signature is a fixed-order tuple of the eight named daughter varieties, preserving the released token boundaries and representing an absent daughter by an empty tuple. The published data loader constructs its input from the daughter entries and languages. For an input `x` and a target token sequence `y`, let `n(x,y)` count rows with that pair. Every deterministic function of `x` must make the same prediction throughout an input class. Its maximum possible number of exact matches on the finite table is

```text
sum over x of max over y of n(x,y).
```

Selecting a modal target in each class attains the bound with access to the table's labels. Allowing two answers replaces the maximum with the sum of the two largest label counts. This supplies an empirical ceiling for the specified evidence and exact scoring. Predictors that receive character identity, semantics, or other evidence have a different input. Performance of trained models on unseen signatures remains unmeasured here. [Published data-loader source](https://github.com/cmu-llab/dpd/blob/45a8efae7cbb36feedf1beda1f70e33dd021a4b9/lib/dataset.py)

| Input representation | Classes with conflicting targets | Forced errors, all rows | Ceiling, all rows | Same-input test rows seen in train | Train-modal correct on those test rows |
| --- | ---: | ---: | ---: | ---: | ---: |
| Released first pronunciations and tones | 153 | 189 | 4,976 / 5,165 | 141 | 74 |
| First pronunciations plus all recorded normalized variants | 70 | 84 | 5,081 / 5,165 | 69 | 44 |
| Unordered normalized variant sets alone | 80 | 94 | 5,071 / 5,165 | 72 | 45 |
| Released pronunciations with daughter tone tokens removed | 423 | 668 | 4,497 / 5,165 | 274 | 85 |

The enriched representation retains the original first choices as well as an unordered set of recorded variants for each daughter. It therefore refines the released partition and isolates the added information. The variant-sets-only representation omits source ordering and gives a separate comparison. The tone ablation removes only terminal Chao tone tokens when present and keeps the Middle Chinese tone in every reference target. Nine nonempty released daughter cells lack such a terminal token and are left intact.

As a witness, 腑, 釜, and 拊 have the same released Cantonese `fuː˧˥`, Mandarin `fu˨˩` and Hokkien `hu˥˩` inputs, with the other five varieties missing. They have respective Middle Chinese targets `p j u 上`, `b j u 上` and `pʰ j u 上`. These three remain indistinguishable after all their recorded variants are retained. 撫 has the same first choices and the recorded Hokkien alternative `bu˥˩`, so its class changes when that evidence is kept. This example distinguishes persistent ambiguity from ambiguity introduced by selecting a single variant. [Pinned source TSV](https://github.com/cmu-llab/meloni-2021-reimplementation/blob/ebf1636ba84916cc5eb783ed450465947680ac26/data/chinese_wikihan2022.tsv)

For lookup, we train only a table of target counts on the published train split, break modal ties lexicographically by target token sequence, and abstain on unseen inputs. The 141 recurrent test rows span 129 signatures, and 82 of those rows have their gold form among the train labels for that signature. On the test rows alone, the optimal single-answer ceilings using all test labels are 1,025/1,033 with the released input, 1,028/1,033 with retained variants, and 978/1,033 without daughter tones. Those test-table ceilings and the train-only lookup are different quantities.

## A group-disjoint split

`grouped-split.tsv` contains all 5,165 row IDs with the original split sizes of 3,615 train, 517 development, and 1,033 test. A connected component links any rows sharing a character, released daughter tokens, unordered normalized variants, or the tone-ablated input. All members of a component go into the same split. This also groups every collision of the enriched representation, since it includes the released tokens. There are 3,811 components, with at most 24 rows per component. For these input types, exact matching from train to test has zero coverage by construction. The split gives a benchmark for generalizing to new signatures. The published split can still be used for a mixed recurring-and-new benchmark with separate scores for those two strata.

The full-input sample and projections onto fewer varieties also answer different questions. Among the same 953 rows with all eight daughters, the released signatures yield a ceiling of 942 exact matches. Across all 255 nonempty subsets of daughters on those rows, Hokkien plus Xiang makes 922 exact matches possible. One six-variety panel makes only 911 possible. These are corpus-specific complete-case ceilings. Models trained and scored on different masks would need their own group-aware evaluation.

## Provenance and replay

The audit matches the 3,615/517/1,033 benchmark rows by character and reading ordinal against the preprocessing TSV. It checks all 5,165 normalized reference forms and 24,293 nonempty daughter cells. In 5,176 cells the source contains multiple distinct normalized variant strings. The pinned original WikiHan reconstruction TSV and the preprocessing TSV differ in one cell, the Hakka reading for 鵡. The audit uses the latter because it matches the released split inputs. Exact token lists are retained from the release and extra variants use Unicode-normalized strings. [Pinned split files](https://github.com/cmu-llab/dpd/tree/45a8efae7cbb36feedf1beda1f70e33dd021a4b9/data/chinese_wikihan2022) · [First-choice preprocessing](https://github.com/cmu-llab/meloni-2021-reimplementation/blob/ebf1636ba84916cc5eb783ed450465947680ac26/preprocessing.py) · [Original WikiHan TSV](https://github.com/cmu-llab/wikihan/blob/410623360489e057d13a25067559fc5964d4c20f/wikihan-ipa-reconstruction.tsv)

`audit.py` verifies the hashes of the five public source files, checks the row-level collation, calculates the bounds, and generates the split. A fresh download reproduced both artifacts byte for byte. A separate SQLite aggregation matched 64 exact counts across four cohorts and four representations.

```sh
python3 audit.py --cache /path/to/wikihan-cache --output /path/to/replay
```

The original WikiHan data are published under CC0. [WikiHan license](https://github.com/cmu-llab/wikihan/blob/410623360489e057d13a25067559fc5964d4c20f/LICENSE)
