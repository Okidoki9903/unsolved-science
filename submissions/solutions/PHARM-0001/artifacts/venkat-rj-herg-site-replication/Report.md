# Does the same hERG block cutoff give the same answer across laboratories?

Three of eight marketed reference drugs received opposite laboratory calls under a proposed rule requiring less than 20% block of the human hERG potassium channel at 10 µM. Of 498 within-drug pairs of laboratories, 68 disagreed (13.7%). In 12 pairs, **every recorded measurement** in one laboratory fell below 20% while every measurement in the other was at or above it. The measurements were made at a nominal 10 µM. The release does not report an analytically measured free concentration for each observation. The proposed challenge rule specifies verified concentration. [Proposed rule](https://github.com/Okidoki9903/unsolved-science/pull/3280)

## Measured data

The CiPA study used blinded room-temperature automated patch-clamp measurements of hERG channel current with a common voltage protocol. The participating facilities used different cell lines, buffers and platforms. Stock solutions were centrally prepared. We used the study's 22 measured laboratory input files across two phases and 13 distinct laboratory identifiers. Every record in these files is in nM and reports percentage block. We retained the recorded negative values and values above 100%. The authors already documented inter-site variability. Our result quantifies the behavior of the proposed 10 µM decision rule on their measurements. [Primary study](https://doi.org/10.1016/j.taap.2020.114961) · [Pinned FDA data and study code](https://github.com/FDA/CiPA/tree/931beb426374e1ffaf4f483ad050905b1cd4b23c/BHM)

We selected canonical drug names from the authors' run configuration. Spelled variants and secondary sample labels outside that list were excluded, following the exact-name filter in their analysis code. Of 7,887 readouts, 7,761 had canonical names. We restricted analysis to active ingredients appearing in an FDA Orange Book product listed RX or OTC as of the November 2026 data file. Salt forms matched their parent name. The matched reference set contained 21 of the original 28 drugs and 5,880 finite observations. The matched FDA product identifiers and snapshot hashes are in `market-evidence.json`. [FDA Orange Book data files](https://www.fda.gov/drugs/drug-approvals-and-databases/orange-book-data-files)

For the primary comparison, a drug needed measurements at exactly 10,000 nM in at least two labs, each with at least three readouts. Eligible labs contributed their mean percent block. Eight drugs, 92 drug-lab means and 750 readouts qualified. A mean equal to 20% fails the strict cutoff.

| Drug | Labs below cutoff / evaluated | Lab means, min to max (%) | Disagreeing pairs / pairs |
| --- | ---: | ---: | ---: |
| Diltiazem | 0/13 | 26.23 to 67.03 | 0/78 |
| Ibutilide | 0/9 | 93.70 to 104.06 | 0/36 |
| Mexiletine | 7/13 | −1.56 to 34.30 | 42/78 |
| Ondansetron | 0/13 | 71.75 to 100.74 | 0/78 |
| Quinidine | 0/13 | 81.18 to 125.98 | 0/78 |
| Ranolazine | 1/13 | 14.47 to 76.70 | 12/78 |
| Sotalol | 7/9 | −6.48 to 38.47 | 14/36 |
| Tamoxifen | 0/9 | 51.60 to 102.05 | 0/36 |

Each laboratory contributes to multiple pairs and drugs, so 498 is a count of comparisons, not 498 independent experiments. Equal weighting of the eight drug-specific disagreement fractions gives 13.5%. This selected small panel cannot estimate an error rate for a new drug or clinical risk at a therapeutic exposure.

## Replication and sensitivity

For each site, we called the same cutoff on the median of the other sites' means. This predicted 83 of 92 held-out calls (90.2%). Fourteen of 15 below-cutoff calls and 69 of 77 at-or-above-cutoff calls were predicted correctly. This reproduces an observed assay decision; a consensus of labs supplies no clinical ground truth.

Using within-lab medians, 66 of 498 pairs disagreed. Requiring at least four readouts per site left 66 drug-site estimates and 25 disagreements among 249 pairs. Across all matched measured concentrations, 46 of 92 drug-dose conditions straddled the threshold; 744 of 3,710 pairs disagreed. Averaging within each condition, then across conditions within a drug, then equally across the 21 drugs gives 20.1%. The concentration distributions differ between drugs.

The primary conclusion is confined to transfer between laboratories. A report using this gate should retain the concentration basis, site readouts and replicate counts so a reviewer can see how close a candidate lies to the cutoff. The data here test existing products and do not supply measurements on a proposed challenge molecule.

## External manual patch-clamp study

A second paper reported manual patch-clamp observations from five labs at near-physiological temperature. Its supplement provides both nominal and author-corrected bath concentrations. Most corrections use losses measured by LC-MS/MS in matching satellite experiments. In one laboratory's second phase the investigators also measured samples from individual recording experiments. We fixed two analyses before scoring this workbook. Both use only main-series measurements and the same list of marketed reference drugs. [Manual study](https://doi.org/10.1038/s41598-025-15761-8) · [Source workbook](https://osf.io/download/4mn3c/)

| Included nominal 10 µM observations | Drugs with ≥2 eligible labs | Drug-lab means | Readouts | Discordant pairs |
| --- | ---: | ---: | ---: | ---: |
| All eligible main-series observations | 8 | 23 | 111 | 1/24 |
| Also require corrected bath concentration in [9,11] µM | 5 | 14 | 64 | 1/14 |

The workbook contains 2,710 rows, of which 1,570 were main-series marketed-reference readouts. At nominal 10 µM there were 131 raw rows; 84 survived the corrected-concentration window before enforcing the replicate and site minimums. Mexiletine crossed the gate in both analyses: lab 4 measured a mean of 22.10% block and lab 5 measured 18.79%, each based on four readouts. Its threshold disagreement therefore recurred in two study datasets. The two means are close to 20%. A 10% corrected-concentration window remains broader than exactly 10 µM.

The manual and automated studies use different protocols and drug-lab panels. The pair counts cannot establish that one platform is intrinsically more reproducible. The complement of the laboratory discordance fraction is an agreement rate, not clinical predictive accuracy.

## Replay

Use Python 3.10 or later. The normal replay uses the checked-in FDA product selection so later Orange Book updates do not alter eligibility.

```sh
git clone --depth 1 --branch Systematic_Strategy_hERG_Block_2020 https://github.com/FDA/CiPA.git cipa
git -C cipa rev-parse HEAD
python3 cross_site.py cipa
python3 audit.py cipa
```

The expected commit is `931beb426374e1ffaf4f483ad050905b1cd4b23c`. If the branch advances, fetch and check out that commit before replay. The independent audit checks all source hashes, rebuilds each 10 µM group with decimal arithmetic, and computes pair counts by a separate SQL join. To recreate the product selection from the same November 2026 Orange Book archive, pass `--orange-book EOBZIP.zip` to the first script. Drug/site estimates and the leave-one-site-out predictions are in the adjacent JSON lines. The fixed protocol and sensitivity plan are in `protocol.md`.

Earlier catalog work checked the availability of hERG evidence and proposed a quantitative rule. This submission contributes the matched cross-laboratory measurement benchmark for the cardiac-safety part of PHARM-0001. [Earlier catalog audit](https://github.com/Okidoki9903/unsolved-science/pull/56)

To replay the external comparison, download the OSF workbook and run both checks.

```sh
curl -fLsS https://osf.io/download/4mn3c/ -o herg-meta.xlsx
uv run --with openpyxl==3.1.5 python manual.py herg-meta.xlsx
python3 audit_manual.py herg-meta.xlsx
```

The first script checks the OSF file SHA-256 and reads the workbook. The second parses the underlying XML directly and reproduces the site means and discordant calls with decimal arithmetic.
