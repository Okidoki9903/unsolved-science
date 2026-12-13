# Predeclared numeric-provenance audit of the supplied PCA embeddings

This audit is registered after the fixed-class sensitivity at commit
`739ed1da1f4d0fbba7e0ccd56b3662dc55d543e4` and before computing any numeric
reconstruction residual, principal angle, variance discrepancy or
full-feature-versus-HVG comparison described below.

Before registration, inspection was limited to file structure, shapes, dtypes,
the number of `var/hvg` flags and public source history. Both frozen 600 by
1,500 inputs contain a float32 600 by 50 `obsm/X_pca`, float64 1,500 by 50
`varm/pca_loadings`, float64 variance metadata and 1,000 selected HVGs. The
Open Problems dataset builder at
`openproblems-bio/datasets@11842fab8e01ff50c6a4491a0625b31fccae4bcf`
states that it normalizes to log CP10k, selects 1,000 HVGs and computes a
50-dimensional PCA on those genes. Its PCA component calls `scanpy.tl.pca` on
the selected feature mask with seed zero. Those structural observations define
the tests; their numeric outcomes have not been inspected.

## Frozen inputs

- Human immune atlas SHA-256:
  `ebd4d9fb921da72b505e219161f7c418fae9131123411cca635696b538106b5c`
- Mouse pancreatic-islet atlas SHA-256:
  `a7d5b80c9c6c523935266a88eb0ade94a78cf0e4749f77edeb4fdc4883fb3c0e`
- Published all-1,500-feature PCA comparison and verifier: exact catalog
  successor `739ed1da1f4d0fbba7e0ccd56b3662dc55d543e4`
- Dataset-builder source: exact commit
  `11842fab8e01ff50c6a4491a0625b31fccae4bcf`. Record the hashes of the two
  resource scripts and PCA component used for source inspection.

Do not refit a classifier and do not alter any official benchmark score.

## Primary reconstruction

For each input, read the normalized sparse matrix `X`, supplied coordinates
`Z`, loadings `L`, Boolean HVG mask `H`, stored variance `v` and stored variance
ratio `r` directly with h5py/scipy. Compute in float64:

`Z_hat = (X - column_mean(X)) @ L`.

Report maximum absolute and root-mean-square residuals between `Z_hat` and
`Z`. Verify that every loading outside `H` is exactly zero and that the selected
loading columns are orthonormal. Treat the numeric artifact as internally
reconstructed if:

- maximum absolute coordinate residual is at most `5e-5`;
- residual RMS divided by `max(1, RMS(Z))` is at most `5e-6`;
- maximum absolute entry of `L[H].T @ L[H] - I` is at most `1e-10`; and
- no excluded feature has a nonzero loading.

The thresholds accommodate a float32 input matrix and stored coordinates while
remaining far below biological or classifier-scale differences.

## Independent eigenspace and variance checks

Independently center `X[:, H]`, obtain the top 50 right singular vectors from
the centered 600 by 600 Gram matrix, and compare that subspace with `L[H]`.
Report all 50 canonical correlations and principal angles. Require the smallest
canonical correlation to be at least `1 - 1e-8` for a source-consistent
subspace. Reconstruct the 50 score variances with denominator `n - 1` and the
explained-variance ratios using the total centered HVG variance. Report maximum
absolute and relative discrepancies against `v` and `r`; use `5e-6` relative
tolerance for the float32-derived metadata.

This second route must not import the PCA-scope reconstruction function.

## Descriptive full-feature contrast

Repeat the centered Gram calculation on all 1,500 prepared features, matching
the all-cell PCA definition used in the published #3825 study. Compare the
sample-space subspaces of the supplied 1,000-HVG embedding and the 1,500-feature
embedding using 50 canonical correlations/principal angles, orthogonal
Procrustes normalized RMS residual and Pearson correlation of upper-triangle
pairwise Euclidean distances. These are descriptive outcomes without a pass
threshold. They determine whether identical label predictions previously
observed from supplied and all-feature representations imply numeric identity.

## Verification and interpretation

- Preserve exact reduced or full-precision numeric outputs, source hashes,
  commands, software versions and a compact human-readable table.
- Add mutation tests for a changed coordinate, changed HVG flag, nonzero
  excluded loading, forged variance, duplicate/missing source artifact and
  forged summary.
- Have an independent reviewer reconstruct both datasets from the frozen H5ADs
  without importing the audit implementation and compare every reported field.
- Distinguish internal numeric reconstruction and consistency with public
  source code from proof of the exact historical execution environment. If the
  H5AD lacks a producer commit or dependency lock, say so explicitly.
- Treat the result as provenance and robustness evidence for these two prepared
  resources only. It does not change the PCA fitting-population experiment,
  official scores or biological generalizability.
