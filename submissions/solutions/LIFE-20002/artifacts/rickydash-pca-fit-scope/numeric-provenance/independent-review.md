# Independent verification

An independent agent reviewed the final analyzer and reconstructed both
hash-pinned CSR matrices without importing `analyze.py`. It recomputed every
reported dataset measurement, both machine-readable summary rows and all 100
component rows, including canonical correlations and angles, Gram spectral
boundaries, coordinate and variance errors, Procrustes residuals and distance
correlations.

- 861 checked values per dataset agreed within floating roundoff.
- The largest canonical-correlation difference was `5.33e-15`.
- The largest principal-angle difference was `9.93e-7` degrees; `acos` is
  ill-conditioned for canonical correlations close to one.
- All nine mutation tests passed.
- `--verify-existing` was byte-exact with incoming BLAS thread counts 1, 4 and
  9, and rejected three independent line-ending-only mutations.

The reviewer independently confirmed that the registered HVG-only recipe
fails in both resources: all 25,000 loadings outside the HVG mask are nonzero,
whereas coordinate reconstruction with the complete loading matrix passes.
The post-hoc all-feature subspaces nearly coincide and the two variance-field
meanings cross-match. The source and public-object chronology corroborate a
legacy algorithmic pattern, but neither H5AD identifies its exact producer.

Final output SHA-256s reviewed:

- `results.json`: `0a6eda0ea9298e0f3aace04832fa3da8aca3f981b68b3f2318ba94e51fc0a800`
- `components.csv`: `79a123dc39fb015fd514261b28cbd7b8de6db54722950cacd4137fef6614c3ab`
- `summary.csv`: `07df2a28d68d0fbab315d4733b74c3a30bab8576c3a82cd584e22120515104e0`

This was a local finite verification. External human review remains open.
