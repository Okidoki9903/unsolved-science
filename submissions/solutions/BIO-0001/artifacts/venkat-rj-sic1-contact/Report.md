# How much does a scattering profile tell us about one contact in yeast Sic1?

In a pool of 44 deposited Sic1 conformers, residues 26 and 54 contact each other with probability 2.08% under the deposited weights. Changing only the weights lets that probability range from **0% to 56.63%** while preserving six calculated scattering intensities and mean squared radius to the stated tolerances. With forty intensities the range is **0% to 54.85%**. Requiring each conformer to receive at most twice its original weight narrows it to **0% to 4.17%**. A model's assumptions about the weights matter for this contact.

This is a controlled inverse problem on existing coordinates. The intensities come from an equal-scattering Cα bead model. Actual SAXS intensities include atom-dependent and solvent contributions. Sic1 has also been measured with independent NMR and fluorescence restraints. Those restraints can supply information outside this calculation. [Original Sic1 experiment and refinement](https://pmc.ncbi.nlm.nih.gov/articles/PMC9987321/) · [Protein Ensemble Database](https://proteinensemble.org/)

## Contact bounds

Use the three ensembles of unphosphorylated yeast Sic1 in PED00023. Give each ensemble one third of the mass and use its published weights within the ensemble. A contact means Cα separation strictly below 8 angstroms. We fixed ten residue pairs before computing the ranges and report each pair in the accompanying JSON.

For each conformer m, calculate its squared radius and its normalized Debye intensity at six q values between 0.03 and 0.18 inverse angstroms. A population vector w must be nonnegative and sum to one. Its mean squared radius must agree with the reference to within 0.01 square angstroms, and each normalized intensity to within 0.0001. For each contact vector c, minimize and maximize c·w using those linear constraints. Every contact probability between the two extremes is attainable by mixing their populations. For a scalar estimate made with only that information, the midpoint minimizes the worst possible absolute error over the admissible weights, and that error is half the interval width. The six-point witness for residues 26 and 54 gives a worst-case error of at least 28.31 percentage points. This statement treats all weights in the tolerance set as compatible with the available information.

Among the ten prespecified pairs, five had nonzero ranges in PED00023. None could form a contact in the supplied phosphorylated PED00001 pool. Such a zero indicates a limitation of that pool as a source of conformers. It cannot establish the contact's physical absence.

For a subsequent sensitivity check, use forty points at intervals of 0.005 through 0.20 inverse angstroms. Recalculate pair distances by a separate implementation and check the submitted six-point population witnesses. Repeat on later deposits, each containing 500 conformers, keeping the same residue pair and tolerances.

| Sic1 entry | Deposited contact | Feasible contact, forty points | With weights capped at twice their reference |
| --- | ---: | ---: | ---: |
| PED00023, original unphosphorylated | 2.08% | 0–54.85% | 0–4.17% |
| PED00159, unphosphorylated, SAXS and PRE refinement | 0.80% | 0–58.33% | 0–1.60% |
| PED00160, unphosphorylated, additional chemical-shift restraints in deposited refinement | 0.20% | 0–44.78% | 0–0.40% |
| PED00161, phosphorylated | 0% | 0–0% | 0–0% |

The optimization starts from each deposit's coordinates and recalculated intensities. It imposes no PRE or chemical-shift constraints on the new weights. Including those data in the original refinement of a deposit does not automatically preserve their fit when weights change.

## Predicting ensembles before seeing the target family

We also tested a fast generator of Cα ensembles on seven public targets across five families. It splices four residues at a time using local frames from unrelated training families and rejects nonlocal overlaps below 4 angstroms. The sequence-aware version preferentially samples similar residue classes. Its control uses the same empirical fragment bank, steric rule and number of conformers with no sequence preferences. Family names define the split: both Sic1 entries and both synucleins are held out together. Each run generated 128 conformers per target and method from the remaining entries. This small study uses public references and locally fixed rules. It has no maintainer-held blind scores.

| Frozen run, equal weight per family | Sequence-aware | Sequence-blind |
| --- | ---: | ---: |
| Wasserstein distance between coordinate-derived size distributions, Å | 2.689 | 2.709 |
| Mean squared error of contact probabilities | 0.0007765 | 0.0007664 |
| Mean absolute error of mean size, Å | 2.385 | 2.223 |

The prespecified requirement was improvement in both size and contact error. It failed. Four additional seeds changed the direction of the differences. None of the five seeds improved both metrics simultaneously. Contact error averages all pairs separated by at least twelve residues, so many low-occupancy pairs contribute. The length-only law 2.54 N^0.522 gave mean-size MAE 2.373 Å against these coordinate-based means. This comparison supplies no conformer or contact predictions from the length law. [Published length-scaling baseline](https://pmc.ncbi.nlm.nih.gov/articles/PMC6705226/)

## What information must a model receive?

When two entries have the same parent sequence and the model receives no modification or condition label, it must return one predictive distribution for both. If the two target distributions are distance D apart under a metric, at least one error is D/2 or larger. Independent Monte Carlo draws from the same predictor do not encode phosphorylation. A model given the modification state can make separate predictions.

Pooling all three deposited ensembles in each earlier Sic1 entry gives size Wasserstein distance 3.528 Å between the two reference distributions, hence a 1.764 Å lower bound on worst-case size-distribution error for that condition-blind input. In the later PED00159/PED00161 pair this bound is 0.937 Å. The mean coordinate-derived sizes move in opposite directions across the two deposit pairs. The later experiment reports SAXS-derived sizes of approximately 30 and 32 Å for unphosphorylated and phosphorylated Sic1 respectively. Deposit identity, construct, restraint set and experimental conditions matter when evaluating the model. [Gomes et al.](https://pmc.ncbi.nlm.nih.gov/articles/PMC9987321/)

A separate calculation uses experimental chemical shifts. We matched 88 Cα and 83 Cβ assignments by author residue number, atom name and parent residue in BMRB entries 16657 and 16659. On the six sites annotated as modified in the matched assignments, the pairwise Cβ RMS difference was 1.931 ppm. Any one condition-blind shift vector must have RMS error of at least **0.965 ppm** for one of those two six-site panels. The corresponding bound across **all** matched Cβ sites was **0.299 ppm**. These bounds concern the deposited measurements, and include any differences in reference or experimental conditions. The fragment generator itself does not predict chemical shifts. [BMRB 16657](https://bmrb.io/data_library/summary/index.php?bmrbId=16657) · [BMRB 16659](https://bmrb.io/data_library/summary/index.php?bmrbId=16659)

## Replay

The two manifests identify fourteen PED archives by URL, SHA-256, model count and topology. Each downloaded archive contains its deposited population weights. BMRB response hashes are also checked. PED and BMRB retain their own authorship and attribution. The artifact supplies calculations and population vectors and retrieves coordinates from their original sources.

Run with Python, NumPy 2.0.2, SciPy 1.13.1 and curl. From this directory the following commands reproduce the primary results. The optional ensemble directory receives every generated Cα trace with its residue numbers in angstroms.

```sh
python3 fetch.py ./cache
python3 folds.py ./cache --ensemble-dir ./generated
python3 ambiguity.py ./cache
python3 paired.py ./cache
python3 sensitivity.py ./cache
for seed in 19458 19459 19460 19461; do
  python3 folds.py ./cache --seed "$seed" --output "repeat-$seed.json"
done
python3 summarize.py
```

The primary protocol, unsuccessful generator comparison, all replicate scores and additional sensitivity tests are included. PRs #46 and #3287 identified difficulties defining the PED benchmark, and #2202 tested a different ensemble generator. This submission supplies feasible population vectors, independent checks and matched experimental shift bounds. A positive result against a locked external ensemble benchmark remains open.
