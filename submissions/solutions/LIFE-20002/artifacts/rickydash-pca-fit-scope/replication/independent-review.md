# Independent mouse-islet replication review

I verified registration commit `174196c60dddf99518453b33395f15c5eac57ed6`
against protocol blob `5559446059fc5200567ea5c6289387618a59047f` and the prepared
input SHA-256 `a7d5b80c9c6c523935266a88eb0ade94a78cf0e4749f77edeb4fdc4883fb3c0e`.
The public S3 listing under `resources_test/common/` was untruncated and
contained exactly two resources with the `cxg_` prefix. The mouse H5AD
contains 600 unique cells, 1,500 fixed features, and the `log_cp10k`
normalization. All rows belong to CELLxGENE dataset
`49e4ffcc-5444-406d-bdee-577127404ba8` and their donor and batch IDs coincide.
The collection attributes the Mouse Pancreatic Islet Atlas to Hrovatin et al.,
*Nature Metabolism* (2023), DOI 10.1038/s42255-023-00876-x.

I reconstructed the three prespecified splits from the source HDF5 batch
codes. I decoded the normalized CSR matrix, supplied coordinates, cells and
labels directly using h5py. For each fold, I independently constructed PCA
from the centered cell Gram matrix, fitted the upstream default classifiers to
training labels and saved every prediction before looking up query truth
for scoring. A second full-SVD calculation with scikit-learn agreed on all
3,600 predictions. I calculated all scores using rational confusion-count
arithmetic. Perturbing a high-variance feature in query rows changed query
coordinates while keeping the reference-fitted center and reference coordinates
unchanged in each fold.

| Held-out suffix | Query cells | Smallest positive selector seed | Query cells with no reference label |
|---|---:|---:|---:|
| MUC13974 | 266 | 1 | 1 |
| MUC13975 | 123 | 7 | 10 |
| MUC13976 | 211 | 5 | 0 |

| Method | Changed labels across 600 query cells | Equal-batch mean accuracy change | Equal-batch mean macro F1 change |
|---|---:|---:|---:|
| Logistic Regression | 21 | +0.00870250 | +0.05771456 |
| KNN | 39 | −0.03983536 | −0.08911039 |

Changes are training-only minus all-cells. Logistic Regression's mouse
accuracy and macro F1 rose in each fold. Its mean changes have the opposite
sign to the human immune fixture. KNN's mouse mean changes remain negative.
KNN produced four different predictions on MUC13976 with equal accuracy.
In MUC13974 Logistic Regression, only two predictions changed. One became
correct. The change also reduced the union of true and predicted labels
contributing to the official macro F1 calculation from eight classes to seven.
The comparison is descriptive within each prepared resource.

## Native output and compatibility checks

I verified the generalized runner at SHA-256
`007ffe8bd1ab1885630c5595b9cb95cdb60e836e5eb8bb4a93ec8aec8097d2e3`.
For each of two mouse runs I checked all 18 raw prediction H5ADs, the 36 raw
score H5ADs, ordered cell membership, class support, labels, metadata and the
complete 62-command sequence. All predictions matched the independent
reconstruction and all 72 scores agreed within 1e-12. All six signed
comparisons and four equal-batch summaries matched. All mouse runs completed
without a Logistic Regression convergence warning. Prediction CSVs and fold
reports reproduced byte-for-byte across the two native runs.

The generalized runner's default mode also reproduced the original immune
predictions and fold evidence byte-for-byte and returned the same scores,
paired comparisons and five convergence warnings. I cross-checked all 3,600
predictions and 72 native scores against the earlier independent immune
oracle. Across both resources the components scored each dataset's labels
with classifiers fitted within that dataset.

| Primary mouse file | SHA-256 |
|---|---|
| predictions.csv | `8ee230bfbe9f05fcfa9c2cf724646f29725aa532b8b072e4452d486e4946005f` |
| folds.json | `3336ffb328731991d9c755e21f1912b17eb3ceebde60a7836ea10acaf0a878c2` |
| results.json | `c1727febf02ed11a6dca3d9849f5a0644f2acf3f24b6a5f5b07c60fdcfb069e9` |
| commands.json | `cddfb1860ffe5b7f9d17dfbfd3739a20eb7c278eebb90efe8621003365bfeba8` |

Independent AI numerical and source review passed for these files. The
evidence covers two small, prepared public resources and native Linux
execution. External expert review remains open.
