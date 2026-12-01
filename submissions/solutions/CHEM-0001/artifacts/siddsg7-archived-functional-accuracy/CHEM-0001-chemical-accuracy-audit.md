# Chemical accuracy on first-row transition-metal reactions

December 1, 2026 · CHEM-0001

On 41 first-row transition-metal reaction energies from MOR13 and ROST61, the best of 16 archived density functional approximations had a pooled mean absolute error of **2.15 kcal/mol**. A fixed convex blend of all 16 could do no better than **1.61336 kcal/mol**, even with weights fit to all 41 reference values. An exact rational certificate verifies that lower bound. The result applies to mixtures of these archived energy predictions. Other functionals and reference data can give different results. [Benchmark paper](https://doi.org/10.1021/acs.jctc.5c01380) · [Pinned benchmark archive](https://github.com/JiashuLiang/GSCDB/tree/0624edaad9a694735a13cd5493e2bb63a27e0fd7)

| Outcome in kcal/mol | 41 reaction energies | 86 energy differences |
| --- | ---: | ---: |
| Best single functional, pooled MAE | 2.1481 | 2.7365 |
| Best single functional, worst dataset MAE | 2.4667 | 4.5736 |
| Best convex blend, pooled MAE | 1.61337 | 2.13256 |
| Best convex blend, worst dataset MAE | 1.61374 | 3.32754 |

I filtered systems by the elements in their input geometries. Each included energy difference contains a first-row metal from Sc through Zn and no heavier transition metal. MOR13 contributes 3 closed-shell organometallic reaction energies and ROST61 contributes 38 open-shell reaction energies. The broader panel adds 16 barrier heights from MOBH28, 10 diatomic bond energies from TMD10 and 19 ionization or spin-state energy differences from 3d4dIPSS. TMB11 contains zero qualifying entries. The archive supplies 16 methods with complete prediction columns at the chosen commit. The source paper describes a wider functional comparison. Related forward and reverse barriers remain grouped by dataset. The 41 reaction energies are a benchmark subset, so the figures do not estimate accuracy across all first-row chemistry. ROST61’s coupled-cluster reference energies also have estimated uncertainties that can exceed 1 kcal/mol. [GSCDB137 methods and reference data](https://doi.org/10.1021/acs.jctc.5c01380) · [ROST61 reference analysis](https://doi.org/10.1021/acs.jctc.1c00659)

For the worst-dataset comparison, I minimized the largest of the dataset MAEs over one common set of blend weights. In a stricter transfer check, I fit weights with one dataset entirely held out. On the primary panel, training on ROST61 gave **1.94 kcal/mol** on MOR13. Training on the three qualifying MOR13 examples gave **2.51 kcal/mol** on ROST61. On the expanded panel, the corresponding errors for held-out ionization and spin-state energies, barriers, closed-shell reactions, open-shell reactions and diatomic bonds were **4.98, 1.32, 1.20, 3.69 and 6.71 kcal/mol**. These are descriptive holdout tests on published sets. No self-consistent calculations or physical-constraint checks were performed for the energy blends.

I also reconstructed the energies available for the recent O159 functional from archived self-consistent molecular energies. Its data cover none of the 41 primary reactions. On the covered first-row data, O159 had MAEs of **4.20 kcal/mol** for the 19 ionization and spin-state entries and **6.36 kcal/mol** for the 10 diatomic bond energies. The local self-consistent ωB97M-V comparator gave **3.52** and **5.70 kcal/mol**, respectively. The reconstructed published ωB97M-V reaction errors agree entry by entry with the GSCDB archive to within \(2.1\times10^{-8}\) kcal/mol. [O159 preprint](https://arxiv.org/abs/2611.13329) · [Pinned self-consistent energies](https://github.com/BaratiLab/DFT_functional_agentic_searcher/blob/741bd205c5a9c339ecbba840221e2eefdb5c0ad7/results/gscdb137_subset_absolute_energies.csv)

## Exact lower bound and reproduction

Write \(e_{ij}\) for the signed error in entry \(i\) of functional \(j\), and \(w_j\geq0\) for common weights summing to one. For a group \(g\) of size \(n_g\), choose nonnegative \(\lambda_g\) with sum at most one and rational signed coefficients \(|z_i|\leq\lambda_g/n_g\). Then

\[
\max_g \operatorname{MAE}_g(w)
\ge \sum_i z_i\sum_j w_je_{ij}
\ge \min_j\sum_i z_i e_{ij}.
\]

Using one group gives the pooled score. The exact lower bounds for the four blend fits differ from the numerical optima by less than \(2.1\times10^{-7}\) kcal/mol. The separate verifier uses only Python’s standard library and checks the certificate inequalities against the original decimal errors.

```sh
sh fetch_data.sh data
python transition_audit.py data reproduced.json
python verify_certificate.py data/Results_errors.csv transition-results.json
python verify_certificate.py data/Results_errors.csv reproduced.json
```

The recorded numerical fit used Python 3.12, NumPy 2.2.6 and SciPy 1.15.3. The download script pins both source commits and verifies the five input hashes. The GSCDB data are attributed to Jiashu Liang and Martin Head-Gordon and are available under CC BY 4.0. [GSCDB license](https://github.com/JiashuLiang/GSCDB/blob/0624edaad9a694735a13cd5493e2bb63a27e0fd7/LICENSE)
