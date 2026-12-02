# Does a twofold spike-in benchmark recover the known proteins?

In two independent UPS1-in-yeast experiments raising the spike from 25 to 50 fmol, the same complete-data decision rule called **45 of 48 spike proteins and 17 yeast proteins** in PXD001819, and **0 of 48 spike proteins and 31 yeast proteins** in PXD002099. The yeast background was held constant by design. Across seven exactly twofold dose comparisons, none met both the proposed 65% sensitivity and 5% realized false discovery proportion. This result applies to the run-sum and variance-moderation procedure specified below. [Decision-rule protocol committed before scoring](https://github.com/RickyDash/unsolved-science/commit/6cac1e5a04cc71557394466bec1cb41bbdd28d50) · [Accepted upstream audit](https://github.com/Okidoki9903/unsolved-science/pull/385)

## Checking target coverage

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

The technical bulletin lists 48 updated entries and documents two replacements. The earlier list contains P07339 and P08311 in place of O76070 and P01579. Using that list gives 46/48 distinct detected standards in each complete archive. The physical lot used by either study cannot be established from an identification string. The data contain the explicit tau accession P10636-8. Under the stricter three-of-three rule at the shared high contrast, 48 targets qualify in PXD001819 and 47 qualify in PXD002099. Ubiquitin P62988 accounts for the difference. The 65% coverage result holds under both product lists and all three run minima studied. [Technical bulletin](https://www.sigmaaldrich.com/deepweb/assets/sigmaaldrich/product/documents/393/537/ups1dat.pdf) · [Cross-study overlap](overlap_25_50.tsv)

## Testing the proposed decision rule

The upstream audit simulated absolute changes of 1.5–2.8 log2 units and called proteins when their BH-adjusted P value was at most 0.05 and their absolute estimated change was at least one log2 unit. Here the intended change is exactly one. We sum the recorded positive feature intensities in each technical run, work on log2 sums, and test single-protein groups observed in all six runs. The complete-data statistic uses the upstream median prior variance, six prior degrees of freedom and four residual degrees of freedom. We retain the manufacturer's 48 targets in the sensitivity denominator. [Source implementation](https://github.com/Okidoki9903/unsolved-science/blob/3924a870f2e90afc335a10e943d37cfaca94fcdc/submissions/solutions/PROT-40041/artifacts/jakeybakeypants-baseline-audit-prot40041.py) · [All 28 summaries](calibration.tsv)

| Shared 25 to 50 fmol comparison | Proteins tested | Spike calls / 48 | Yeast calls | Realized false discovery proportion |
|---|---:|---:|---:|---:|
| PXD001819, BH alone | 930 | 47/48 | 27 | 27/74 (36.5%) |
| PXD001819, BH and twofold cutoff | 930 | 45/48 | 17 | 17/62 (27.4%) |
| PXD002099, BH alone | 781 | 0/48 | 31 | 31/31 (100%) |
| PXD002099, BH and twofold cutoff | 781 | 0/48 | 31 | 31/31 (100%) |

Median-centering each run before the same test left the joint-rule counts at 45 spikes and 17 yeast proteins for PXD001819. They became 9 spikes and 14 yeast proteins for PXD002099. Median estimated log2 changes among complete spikes on the deposited scale were 1.284 and 0.470 respectively. Equal nominal shifts and strong coverage therefore gave different calls. Under either scale, zero of seven contrasts met both performance thresholds. False discovery proportions here are observed fractions of called proteins in the constant background, conditional on the tested contrasts. Estimating an expected false discovery rate would need a replicate sampling design. [Per-target effects and adjusted P values](calibration_targets.tsv)

This follow-up reuses the statistic from the upstream simulation where all six values exist. It does not reconstruct missing-value imputation or the quantms MSstats figures. The notebooks use run sums in a quality-control calculation and use a separate model for differential analysis. Multiple proteins in an ambiguous group were excluded. A study of these archives previously documented differences between nominal and estimated effects. The new check applies the upstream decision rule to both archives with the same denominator and background definition. [Earlier source](https://livrepository.liverpool.ac.uk/3176846/) · [quantms notebooks and inputs](https://github.com/bigbio/quantms-research/tree/afbd06c38de71cefab9b1cbde2e5b2bfeb192b04)

## Verification criterion and scope

The catalog source concerns protein fold-change statistics. PR 385 already identified its structural-folding classification issue and tested a missing-value simulation. For a spike-in benchmark, record the lot or both candidate standard lists, ground-truth accessions, total target denominator, run-level eligibility by contrast and the achieved sensitivity and false discovery proportion separately. A percentage among testable targets alone can conceal losses from the intended 48. An accession with `UPS` in its yeast protein name must remain in the background. [Catalog source paper](https://doi.org/10.1039/d0mo00087f) · [Prior audit](https://github.com/Okidoki9903/unsolved-science/pull/385)

The two experiments have separate samples and data depositions. Quantms reprocessed both, so their software processing is shared. The first notebook selects the `quantmsMBR` feature table. A positive intensity, including one transferred by matching between runs, need not reflect a direct tandem-MS identification in that injection. The design labels in one table are in amol and are converted to fmol here. The shared numerical dose ratio does not establish identical preparation, instrument response or concentration per unit of background in the two experiments. The injections measure technical repeatability. The empirical call counts describe this particular protein summarization and complete-data rule. Other pipelines, biological variation and future experiments require their own evaluations. [PXD001819 experiment](https://www.ebi.ac.uk/pride/archive/projects/PXD001819) · [Source paper](https://doi.org/10.1016/j.dib.2015.11.063) · [PXD002099 experiment](https://www.ebi.ac.uk/pride/archive/projects/PXD002099) · [Source paper](https://doi.org/10.1021/acs.jproteome.5b00183) · [quantms paper](https://doi.org/10.1038/s41592-024-02343-1)

## Reproduction

From this directory, use Python 3.12 and `curl`.

```sh
python -m pip install -r requirements.txt
python audit.py --data-dir cache --out run
python verify.py cache run
python calibration.py --data-dir cache --out run
python verify_calibration.py cache run
```

`repro.json` pins both original companion notebooks, their respective feature tables and the manufacturer bulletin by SHA-256. The analysis reads the target-selection expression from the notebook and the accession table from the PDF. It processes all 270,135 feature rows and emits TSVs recording the design, name matches, per-target support and contrast bounds. The independent SQL check recounts all 700 target-by-dose entries and all 42 eligibility counts. A separate pandas reconstruction and the pinned original t-tail and BH routines checked all 672 target entries and all 28 call summaries. Repeated executions produced byte-identical outputs. [Pinned quantms repository](https://github.com/bigbio/quantms-research/tree/afbd06c38de71cefab9b1cbde2e5b2bfeb192b04) · [Input inventory](inputs.tsv)
