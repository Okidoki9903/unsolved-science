# Can fixed energy mixtures reach chemical accuracy on ROST61?

No constant convex mixture of the 18 published D3- or D4-corrected double-hybrid methods in ROST61 can reach a mean absolute error below 1 kcal/mol on its 38 first-row transition-metal reactions. Even the mixture with access to all 38 reference energies has error at least **1.26346095 kcal/mol** to the precision shown. An integer certificate proves the bound.

Including other density-functional predictions changes the answer on those same reactions. A mixture of eight published columns scores 0.99246829 in sample. When trained solely on the 23 other ROST61 reactions, the 88-method pool scores 1.8572 on the 38 first-row reactions. PWPB95-D4 alone scores 1.7889 on those reactions.

## What is bounded

A single weight vector is used for every reaction. Each weight is nonnegative and the weights sum to one. Combining predictions this way is equivalent to applying the same weights to the methods' separately computed molecular energies before constructing the reactions. Reoptimizing a self-consistent electronic density under a mixed exchange-correlation functional changes the predictions. That problem remains open.

Maurer et al. report signed reaction-energy deviations for 97 methods in Table S12. Their geometries and reaction definitions identify 38 first-row reactions with Sc (1), Ti (13), V (5), Cr (14), Co (1), Ni (1) and Cu (3). We included every reaction in each specified panel, including deviations the paper marked as outliers for particular methods. Table S13 supplies a separate extraction check. Its mean absolute deviation, mean deviation, RMS deviation, standard deviation and extremes match our reconstruction under the authors' exclusions within 0.011 kcal/mol. [Paper](https://doi.org/10.1021/acs.jctc.1c00659) · [Supporting information, Table S12](https://doi.org/10.1021/acs.jctc.1c00659.s001) · [Geometry and reaction definitions](https://github.com/grimme-lab/benchmark-ROST61/tree/d663e76fcdc0246904d57f106315bb223b6194b9)

| Fixed prediction pool | Methods | Best MAE on 38 first-row reactions | Best MAE on all 61 reactions |
| --- | ---: | ---: | ---: |
| D3/D4-corrected double hybrids | 18 | 1.263461 | 1.384127 |
| Primary DFA columns through revDSD-PBEPBE-D4 in Table S13 | 88 | 0.992468 | 1.304142 |
| All columns, including lower-cost and non-DFT methods | 97 | 0.908973 | 1.213188 |

Each cell has its own optimized weights. All units are kcal/mol. Each lower and upper bound differs by less than 0.000001 kcal/mol. The authors round the tabulated deviations to 0.01 kcal/mol. With nearest rounding, the optimum for unrounded deviations could differ from our estimate by up to 0.005 kcal/mol, since a convex mixture cannot amplify the largest cellwise rounding error. The smallest first-row 88-DFA in-sample margin is larger than that bound. Uncertainty in the coupled-cluster reference energies is a separate physical issue.

## Why the lower bounds hold

Let E contain the signed reaction-energy errors. For any feasible mixture w and any vector v with each entry in [−1,1],

    sum_i |(Ew)_i| ≥ sum_i v_i (Ew)_i ≥ min_j sum_i v_i E_ij.

Divide by the number of reactions for the MAE lower bound. A nonnegative normalized weight vector supplies the upper bound by direct evaluation. The file results.json gives both vectors as integers with a common scale, together with the exact numerators and denominator for each bound. The standalone checker recomputes them with integer arithmetic from the named columns in the raw PDF. It requires no linear programming software.

## What transfers to a different metal

Using the 88-column pool, we fit on the 23 4d/5d reactions and then evaluated the fixed weights on the 38 3d reactions. Five species identifiers occurred on both sides. This is a metal split within one published benchmark. All numbers are retrospective.

| Predictor | First-row MAE |
| --- | ---: |
| SCAN | 3.7287 |
| PWPB95-D4 | 1.7889 |
| Convex mixture trained on 4d/5d | 1.8572 |
| Leave-one-3d-metal-out fits, pooled over 38 test errors | 1.8520 |

The leave-one-metal-out errors are 3.8120 for Co (1 case), 1.6861 for Cr (14), 3.2419 for Cu (3), 2.9884 for Ni (1), 1.0750 for Sc (1), 1.5231 for Ti (13) and 1.8741 for V (5). Counts for four elements are three or fewer. Neither cross-metal analysis achieved the 1 kcal/mol target. Here the displayed transfer results correspond to the optimizer's particular solution of a potentially nonunique training problem.

## Reproduce

Use Poppler's pdftotext, Git, Python, NumPy and SciPy. Download the 2021 authors’ supporting information and clone their pinned structure archive, then run the analysis from this artifact directory. Only derived results are bundled.

```sh
curl -fLsS https://ndownloader.figshare.com/files/30836995 -o ROST61-SI.pdf
git clone https://github.com/grimme-lab/benchmark-ROST61.git ROST61
git -C ROST61 checkout d663e76fcdc0246904d57f106315bb223b6194b9
python3 evaluate.py ROST61-SI.pdf ROST61
python3 check_certificates.py ROST61-SI.pdf
```

The PDF SHA-256 is f52a73d6b1fcc543379d537d50c5a7933b833c5d4bc0a1cb1a2ab5a5dad06e9e. The two scripts use different Poppler text orders. The certificate checker reads the method names directly from Table S12. It reproduces all six bounds and all eight transfer evaluations. This study uses the authors' stored reaction energies and made no new PySCF runs. It establishes a finite prediction-pooling limit and two transfer results. The catalog's self-consistency, exact physical constraints and universal accuracy requirements remain open.
