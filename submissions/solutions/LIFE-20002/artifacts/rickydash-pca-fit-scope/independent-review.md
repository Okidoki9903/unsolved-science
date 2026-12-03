# Independent PCA reconstruction

I checked the protocol at `6f3e336cde5cdfc38f0fd21dbb0d30bebfba0065`
and the unmodified task at `f37b6048a071ee81280b05e4b5c582903fa6287b`.
I independently verified the prepared dataset SHA-256
`ebd4d9fb921da72b505e219161f7c418fae9131123411cca635696b538106b5c`.

I decoded the HDF5 CSR matrix, category dictionaries, cell IDs and supplied
embedding directly using h5py. I obtained the centered top-50 PCA loadings
from the eigenvectors of the cell-by-cell Gram matrix and projected the
original float64 normalized expression onto those loadings. This gives an
independent numerical construction of the full-SVD PCA subspace. I used the
original float32 coordinates for the supplied arm. I fit the same default
scikit-learn estimators specified in the upstream source. Each classifier
received only its two reference batches' labels. I recorded all 18 vectors of
predictions before looking up the held-out truth for scoring. I calculated the
four metrics from integer confusion counts using rational arithmetic.

- All three batch holdouts appear once. Their smallest positive selector seeds
  are A29 = 1, A31 = 7 and A35 = 5. Their query sizes are 256, 181 and 163.
  Their distinct missing label counts are 1, 1 and 0 and their corresponding
  unseen-label cell counts are 1, 2 and 0.
- As an independent numerical check, a second computation using the sklearn
  full-SVD implementation agreed with the Gram-matrix reconstruction on
  every one of the 3,600 cell predictions.
- Adding a constant to the highest-variance reference feature in the held-out
  rows left the training-only center and training coordinates exactly equal
  in every fold and changed each fold's projected query. The all-cell center
  responded by the analytically expected amount.
- The input represents one study with three batches, and the data record shows
  that their IDs coincide with the three donor IDs in this fixture. The shared
  preparation and feature panel are held fixed. A comparison to the originally
  supplied PCs includes processing differences beyond which rows were fitted.
- The public reference score used during the earlier metric audit is exactly
  the supplied A35 KNN anchor. I compared all 163 cell IDs and KNN labels
  directly to the distributed solution and prediction files. The registered
  text's statement about the A35 anchor requires this correction in the
  outcome report.

The pinned resource identifies the data as the Immune Cell Atlas subsample,
normalization `log_cp10k`, the CELLxGENE collection
`62ef75e4-cbea-454e-a0ce-998ec40223d3`, and Domínguez Conde et al.,
*Science* (2022), DOI 10.1126/science.abl5197. The CELLxGENE Census
reuse documentation distinguishes the CC BY data from MIT software.

## Final evidence

I compared both completed runs with my reconstruction. I read all 18 raw
prediction H5ADs and 36 raw scorer H5ADs per run. All 3,600 cell predictions
matched exactly and all 72 official scores agreed with rational-count
calculations within 1e-12. I also checked every ordered train/query membership,
all six signed comparisons, the four unweighted fold means, class support and
all five Logistic Regression convergence warnings. In both command ledgers,
all 62 commands succeeded and the last prediction preceded the first scoring
call. The final counterfactual has a positive response in every query, and
the registration note correctly discloses the prior A35 KNN result.

| Method | Changed labels across 600 query cells | Equal-batch mean accuracy change | Equal-batch mean macro F1 change |
|---|---:|---:|---:|
| Logistic Regression | 222 | −0.02916904 | −0.08756261 |
| KNN | 214 | −0.04624892 | −0.07279972 |

Changes are training-only minus all-cells. A35 Logistic Regression accuracy
rose by one correct cell. Macro F1 uses the union of observed true and
predicted classes. Its number of classes differs between the matched arms for
A29 KNN (30 all-cells and 29 training-only). The supplied normalization,
feature panel and one-study batch structure bound the conclusions.

| Final verified file | SHA-256 |
|---|---|
| reproduce.py | `f3adc2074571d12cd8f7ab8bbfd6b029e95cd242bab0e986b6f25ecc1f9db6a9` |
| predictions.csv | `e0e0160b6474f741b64c8c4ffadbd4bb1bae3d571ace4c140abfd3ef6a164965` |
| results.json | `98fd5d465f7ec135a491bcac75831f1434b9603137f09d4b27b396a357449eb7` |
| folds.json | `f19b9dd0056d99ca06597b6d33e05c5228a64aa90bc5aa37d66d8c85d340c53c` |
| commands.json | `4cf53b15ead6a3acdadd601fb3e9253326e0f419ad0a3da61b69b608a319ed20` |

Independent AI source and numerical review passed for these files. Hosted
CI, container execution, performance on other studies and human peer review
are outside this check.
