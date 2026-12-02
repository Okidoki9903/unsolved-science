# Numeric provenance of the supplied PCA embeddings

The two distributed label-projection resources contain legacy all-1,500-feature
PCA embeddings, not the 1,000-HVG embeddings described by the current dataset
builder. Their stored `pca_variance/variance` and `variance_ratio` arrays are
also interchanged. Both findings reproduce independently on the human immune
and mouse pancreatic-islet files.

This audit was [registered before any numeric residual or subspace comparison
was computed](https://github.com/RickyDash/unsolved-science/commit/a16d154ccf9cbb1217dfac0600109b8cc2f836f1).
The registered 1,000-HVG hypothesis was allowed to fail. The all-feature and
field-swap checks were added afterward to explain that failure and are labelled
post hoc throughout the machine-readable results.

## Registered result

| Frozen resource | Entries outside the HVG mask that have nonzero loadings | Excluded squared-loading mass | Masked-loading orthonormality residual | Masked subspace minimum canonical correlation | Registered 1,000-HVG recipe |
|---|---:|---:|---:|---:|---|
| Human immune | 25,000 / 25,000 | 0.3051 | 0.4047 | 0.0030 | Falsified |
| Mouse islet | 25,000 / 25,000 | 0.2300 | 0.2993 | 0.3660 | Falsified |

The excluded loading mass is substantial, rather than float noise. Restricting
the stored loading matrix to the 1,000 flagged genes destroys orthonormality
and does not recover the independently fitted HVG-only top-50 subspace.

## What the frozen bytes do support

Using all 1,500 prepared features, the stored loadings are orthonormal to
`2.22e-15` maximum absolute error in both resources. Directly calculating

`(normalized expression - column means) @ stored loadings`

reconstructs the supplied coordinates:

| Resource | Maximum coordinate residual | Residual RMS | Minimum canonical correlation with independent all-feature PCA | Maximum principal angle | Procrustes normalized RMS | Pairwise-distance correlation |
|---|---:|---:|---:|---:|---:|---:|
| Human immune | 7.84e-6 | 1.59e-6 | 0.99999999799 | 0.00364° | 7.47e-6 | 0.999999999981 |
| Mouse islet | 1.30e-5 | 8.50e-7 | 0.99999999980 | 0.00113° | 1.97e-6 | 0.99999999999995 |

Thus the previously reported agreement in classifier predictions did not arise
from two unrelated representations. The supplied coordinates and the #3825
all-1,500-feature PCA have nearly coincident top-50 sample subspaces, with
measured Procrustes normalized residuals of `7.47e-6` and `1.97e-6`; this does
not establish numerical identity or recover the unspecified historical solver.

The variance metadata matches only after swapping the field meanings and using
all 1,500 features. Maximum relative discrepancies are `1.44e-7` for human and
`1.73e-7` for mouse. For example, human PC1 stores approximately `0.03939`
under `variance` and `43.7250` under `variance_ratio`; these have the magnitudes
of an explained-variance ratio and variance, respectively.

## Source chronology and limits

The public S3 objects report last-modified dates of 6 March 2024 for mouse and
2 October 2024 for human. Contemporaneous Open Problems source snapshots from
[4 March 2024](https://github.com/openproblems-bio/openproblems/blob/ad99de291d6f669cd8439a493bf8f528966a971a/src/datasets/processors/pca/script.py#L22-L35)
and [8 September 2024](https://github.com/openproblems-bio/openproblems/blob/bf274d8279e2686df64b75a799c08aa9bf311101/src/datasets/processors/pca/script.py#L22-L35)
pass the full normalized layer to Scanpy PCA and unpack its two variance returns
in the reversed order. Both source files have SHA-256
`f9d8c007c5148a3e045e0cc8ef1e3f21345d480d8132f1aab4be2791993a2833`.

This is a strong byte-specific match to the historical algorithmic pattern,
not proof of the exact producing commit: neither H5AD records a producer SHA or
dependency lock. The modern builder added an HVG mask and deterministic seed
in 2026, and [the variance assignment was explicitly corrected](https://github.com/openproblems-bio/datasets/commit/c38449b7d1b0fea322d39121e677bd30a1205542)
before its current resource scripts. The software defect is therefore already
fixed upstream; the remaining reproducibility issue is that these legacy task
resource bytes and their metadata do not match the modern documented recipe.

## Reproduction and evidence

`analyze.py` reads HDF5 and sparse arrays directly, verifies both source
SHA-256s, reconstructs the coordinates, performs independent 600 by 600 Gram
eigendecompositions for the HVG-only and all-feature candidates, and writes all
100 component comparisons. `results.json` contains full-precision arrays and
provenance; `components.csv` and `summary.csv` are compact audit tables.
`release-metadata.json` records the public object headers. Nine mutation tests
cover changed coordinates, HVG flags, excluded loadings, variance, missing or
duplicate input artifacts, aggregate verdicts, unequal-variance score rotation
and forged summaries. The analyzer internally pins BLAS to one thread before
all numerical work. A separate verification mode recomputes and byte-compares
all three committed result files without replacing them; tolerance-based
scientific thresholds remain the portable cross-machine acceptance criteria.

From the parent artifact directory:

```bash
# First verify the shipped evidence without replacing it.
python numeric-provenance/analyze.py \
  --human-input /path/to/immune/dataset.h5ad \
  --mouse-input /path/to/mouse-pancreas/dataset.h5ad \
  --verify-existing

# Then, if desired, reproduce into a fresh directory.
python numeric-provenance/analyze.py \
  --human-input /path/to/immune/dataset.h5ad \
  --mouse-input /path/to/mouse-pancreas/dataset.h5ad \
  --output /tmp/pca-numeric-provenance
python -m pytest -q numeric-provenance/test_analyze.py
```

No classifier was refitted and no official score changed. This establishes
numeric provenance and a legacy metadata discrepancy for two fixed public test
resources; it does not establish biological generality.
