# How many spike-in proteins can enter a twofold comparison?

The previous PROT-40041 audit proposed a 65% sensitivity target for differential abundance at three replicates per group. We checked a necessary condition in two independent yeast-lysate experiments. All seven twofold comparisons in the deposited quantms tables have at least 32 of the 48 updated UPS1 standard proteins represented by positive features in two injections in each arm. At the nominal 25-to-50 contrast, exactly the same 48 targets qualify in both archives. One notebook's name filter also picks up a yeast protein as a spike-in. [Prior audit](https://github.com/Okidoki9903/unsolved-science/pull/385) · [Protocol committed before counting](https://github.com/RickyDash/unsolved-science/commit/a5c118de33af9c40835b657e65c3d789d648e9e8)

| Experiment | Low → high, deposited amounts in fmol | Eligible, ≥2 of 3 runs per arm | Maximum recall with that rule |
|---|---|---:|---:|
| PXD001819 | 0.125 → 0.25 | 43/48 | 89.6% |
| PXD001819 | 0.25 → 0.5 | 43/48 | 89.6% |
| PXD001819 | 2.5 → 5 | 45/48 | 93.8% |
| PXD001819 | 12.5 → 25 | 48/48 | 100% |
| PXD001819 | 25 → 50 | 48/48 | 100% |
| PXD002099 | 2 → 4 | 46/48 | 95.8% |
| PXD002099 | 25 → 50 | 48/48 | 100% |

Each archive supplies three distinct technical injection files per level. An eligible target has an unambiguous standard accession with a finite positive feature in the required number of distinct runs on both sides. Multiple peptide features and charge states in one run count once. Let E be the set passing that rule and T the 48 specified mixture targets. Every correct call from a method confined to E belongs to E ∩ T. Its sensitivity therefore has the upper bound |E ∩ T|/48. A perfect ranking of all eligible targets attains this bound in principle. Actual differential testing can fall below it. These are deterministic coverage bounds, conditional on the downloaded tables. [All thresholds and both product versions](coverage.tsv) · [Every target and supporting run](support.tsv)

## Reproducing the original target labels

The first PXD002099 notebook count uses a case-sensitive search for `UPS` anywhere in `ProteinName` after excluding decoys. Across the entire file this selects 49 distinct groups. Accession matching to the updated manufacturer's list gives 48. At the 2 and 4 fmol levels the notebook's rule gives 47 and 48 groups, while the standard accounts for 46 and 47. The extra group is `sp|P35200|UPS2_YEAST`, a mitochondrial protein from the yeast background. It contributes three positive feature rows across three injection files. PXD001819 uses lowercase `ups` in the corresponding count and reproduces the 48-target union without an extra group. This check follows the notebook source on the named archive revision. We do not infer an effect size on a final ROC curve or a paper figure from these three rows. [Dose counts](dose_counts.tsv) · [Matching original rows by run](name_matches_outside_standard.tsv) · [Yeast protein record](https://www.uniprot.org/uniprotkb/P35200/entry)

The technical bulletin lists 48 updated entries and documents two replacements. The earlier list contains P07339 and P08311 in place of O76070 and P01579. Using that list gives 46/48 distinct detected standards in each complete archive. The physical lot used by either study cannot be established from an identification string. The data contain the explicit tau accession P10636-8. Under the stricter three-of-three rule, 47 updated targets qualify at the shared high contrast in both experiments. Ubiquitin P62988 meets that rule only in PXD001819. The 65% coverage result holds under both product lists and all three run minima studied. [Technical bulletin](https://www.sigmaaldrich.com/deepweb/assets/sigmaaldrich/product/documents/393/537/ups1dat.pdf) · [Cross-study overlap](overlap_25_50.tsv)

## Verification criterion and scope

The catalog source concerns protein fold-change statistics. PR 385 already identified its structural-folding classification issue and tested a missing-value simulation. For a spike-in benchmark, record the lot or both candidate standard lists, ground-truth accessions, total target denominator, run-level eligibility by contrast and the achieved sensitivity and false discovery proportion separately. A percentage among testable targets alone can conceal losses from the intended 48. An accession with `UPS` in its yeast protein name must remain in the background. [Catalog source paper](https://doi.org/10.1039/d0mo00087f) · [Prior audit](https://github.com/Okidoki9903/unsolved-science/pull/385)

The two experiments have separate samples and data depositions. Quantms reprocessed both, so their software processing is shared. The first notebook selects the `quantmsMBR` feature table. A positive intensity, including one transferred by matching between runs, need not reflect a direct tandem-MS identification in that injection. The design labels in one table are in amol and are converted to fmol here. The shared numerical dose ratio does not establish identical preparation, instrument response or concentration per unit of background in the two experiments. The injections measure technical repeatability. These bounds leave the achieved sensitivity, false-discovery control, biological variation and other protein summarization methods open. [PXD001819 experiment](https://www.ebi.ac.uk/pride/archive/projects/PXD001819) · [Source paper](https://doi.org/10.1016/j.dib.2015.11.063) · [PXD002099 experiment](https://www.ebi.ac.uk/pride/archive/projects/PXD002099) · [Source paper](https://doi.org/10.1021/acs.jproteome.5b00183) · [quantms paper](https://doi.org/10.1038/s41592-024-02343-1)

## Reproduction

From this directory, use Python 3.12 and `curl`.

```sh
python -m pip install -r requirements.txt
python audit.py --data-dir cache --out run
python verify.py cache run
```

`repro.json` pins both original companion notebooks, their respective feature tables and the manufacturer bulletin by SHA-256. The analysis reads the target-selection expression from the notebook and the accession table from the PDF. It processes all 270,135 feature rows and emits TSVs recording the design, name matches, per-target support and contrast bounds. The independent SQL check recounts all 700 target-by-dose entries and all 42 eligibility counts. Both complete runs gave byte-identical outputs. [Pinned quantms repository](https://github.com/bigbio/quantms-research/tree/afbd06c38de71cefab9b1cbde2e5b2bfeb192b04) · [Input inventory](inputs.tsv)
