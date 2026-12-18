# When a held-out spectrum repeats a training restraint

In two independent mitochondrial crosslinking studies, a fivefold split by spectrum put a residue pair already visible in training behind **99.4% of held-out yeast spectra** and **78.6% of held-out human spectra** in expectation. Grouping by acquisition file gave 98.7% and 75.1%. Assigning the entire unordered residue pair to one fold removed exact pair overlap. These fractions describe an audit of potential benchmark splits on deposited data. The two mitochondrial studies published the identifications used here. [Linden et al., yeast](https://doi.org/10.1074/mcp.RA120.002028) · [Ryl et al., human](https://doi.org/10.1021/acs.jproteome.9b00541)

| Identification tables | Spectra | Files | Residue pairs | Expected overlap by spectrum | Expected overlap by file | Example repeated pairs, counted by held-out spectrum |
|---|---:|---:|---:|---:|---:|---:|
| Yeast, filtered | 44,367 | 63 | 2,641 | 99.40% | 98.73% | 44,084/44,367 |
| Yeast, less filtered | 47,029 | 71 | 3,910 | 96.98% | 96.39% | 45,593/47,029 |
| Human, filtered | 15,527 | 106 | 5,457 | 78.58% | 75.08% | 12,155/15,527 |

The last column uses one deterministic spectrum-level assignment. Every spectrum is tested once. The two yeast rows use overlapping data from a single study. The yeast authors filtered on spectral support and identification score. Their earlier tables show the effect persists under less stringent filtering. The human tables contain 5,518 link records with 16,002 explicit spectrum assignments. Each list matched its published count. We collapsed 234 duplicate assignments of the same spectrum to the same pair and excluded 118 spectra assigned to multiple pairs. All retained identifications are author-reported targets. [Yeast archive PXD017620](https://www.ebi.ac.uk/pride/archive/projects/PXD017620) · [Human archive PXD014675](https://www.ebi.ac.uk/pride/archive/projects/PXD014675)

## Why the split unit matters

The key for a link is the unordered pair of protein accessions and residue numbers. For a pair supported by $n$ spectra, a given held-out spectrum has no same-pair example in the other four folds with probability $5^{-(n-1)}$. For fold assignment by acquisition file, replace $n$ in the exponent with the number of files supporting that pair. Subtract the spectrum-weighted mean of these probabilities from one to obtain the expected fraction with already-seen pairs. The joint frequency table supports independent recalculation. The folds file records both numerator and denominator separately for every fold. [Frequency table](frequencies.tsv) · [Fivefold results](folds.tsv)

## A published AlphaLink2 validation

Jiang et al. describe assigning 340 chain-mapping entries from 85 observed crosslinks to an 80/20 split. Each observed pair had four possible chain mappings. They explicitly deduplicated the evaluation pairs and reported 46–54 represented pairs per test set. For a uniform fixed-size draw of 68 entries, we find an expected **50.3385 represented pairs**, **0.1265 pairs with all four mappings held out**, and an **87.98% probability that every represented test pair also has a training entry**. A training entry can specify a different chain mapping from its corresponding test entry. [Published method](https://doi.org/10.1021/acs.biochem.6c00511) · [Supporting Information, Table S6](https://doi.org/10.1021/acs.biochem.6c00511.s001)

For any one pair, the probabilities that none or all of its mappings are tested are respectively C(272,4)/C(340,4) and C(68,4)/C(340,4). Sum their contributions across the 85 pairs for the two expectations. The code computes the probability of at least one complete pair by inclusion–exclusion and checks it by coefficient counting.

A post-protocol check uses the five published test denominators. With 68 test entries and $d$ represented pairs, at most ⌊(68 − $d$)/3⌋ pairs can be entirely unseen. Each complete pair uses three entries beyond the one needed for representation. This gives lower bounds of 44/50, 42/48, 50/54, 40/47 and 39/46 on the represented pairs with another entry in training, in the authors' seed order. Individual split assignments would be needed to count exactly how many were unseen or to recover their satisfaction rates. [Bounds by seed](published_bounds.tsv)

## Interpretation and reproduction

The prior upstream audit proposed held-out restraints and examined synthetic noise, homooligomer ambiguity and model uncertainty. Here the outcome is previous exposure to a specific residue pair in two experimental archives and the consequences of a documented split design. For an unseen-pair benchmark, allocate every spectrum and chain alternative for each pair together before training and scoring. Report the number of previously unseen test pairs per fold. This step only establishes separation at the pair level. The same protein or complex can occur in both folds. Structural accuracy, effects of alternative chain geometry and the magnitude of any score change would require a separate model evaluation. [Prior upstream audit](https://github.com/Okidoki9903/unsolved-science/pull/399) · [AlphaLink](https://doi.org/10.1038/s41587-023-01704-z)

From this directory, with Python 3.12 and curl available, run

```sh
python -m pip install -r requirements.txt
python audit.py --data-dir cache --out run
python verify.py cache run
```

The manifest pins all four source files by SHA-256. Two complete runs produced identical outputs. A second implementation reads the spreadsheet XML directly, reconstructs all frequency cells and 45 fold counts in SQLite, recomputes the expectations using exact fractions, and enumerates admissible occupancy patterns for Table S6. The protocol was published before the first scores. [Preregistered protocol](https://github.com/RickyDash/unsolved-science/commit/2e0bc4b21afd81254a270aa83b621e4f221cd3c3) · [Provenance manifest](repro.json)
