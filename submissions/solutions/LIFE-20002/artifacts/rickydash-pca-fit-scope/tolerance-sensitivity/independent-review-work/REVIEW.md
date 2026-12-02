# Independent review of the stopping-tolerance sensitivity

The three reconstructed PCA paths reproduced every published prediction and top-two probability margin. Concatenating the 22 published parts in manifest order produced the exact independent gzip stream. All 720 warning flags and maximum iteration counts matched, including the 360 records frozen at the default tolerance. SciPy's 24,000 default-tolerance labels matched the previous study. The earlier alternate-path archive recorded the identities of the changed cells. All 26 NumPy and 24 direct-SVD cell identities matched.

At default tolerance, all path differences occurred in human cells. Each path had 12,000 human prediction contexts and 24,000 contexts across both resources. The separate denominator correction gives these values and preserves the original registration. [Registered protocol](https://github.com/RickyDash/unsolved-science/commit/34df480ca8a90b47a62c6f2ed23188300a2acd4d) · [Frozen prior evidence](https://github.com/RickyDash/unsolved-science/commit/b628df40c4099f89c236a4cd8ca1e0b48152866d)

| Verified measure | Default tolerance, 1e-4 | Stricter tolerance, 1e-8 |
|---|---:|---:|
| Disagreements among the three path pairs | 76 / 72,000 | 0 / 72,000 |
| Cell contexts with a disagreement | 38 / 24,000 | 0 / 24,000 |
| Fits with a convergence warning | 0 / 360 | 0 / 360 |
| Minimum and maximum iterations | 43–576 | 202–1,874 |

Relative to each path's own default-tolerance predictions, 79 SciPy, 89 NumPy and 83 direct-SVD labels changed. All 360 fit-level change counts and all 720 per-fit path-pair counts matched. At the default tolerance, 63 of the 76 disagreement margins were at most 0.01. The smallest was 5.068915903294613e-6 and the largest was 0.04115254372490973. I verified the five quantiles and four threshold counts for every pair and tolerance. The stricter models agreed on all labels. Their largest between-path difference in a top-two probability margin was 8.302318984276802e-5.

Exact confusion counts reproduced 720 arm records and 360 paired fold contrasts for each of the three metrics. Each arm's official macro-F1 used its true-or-predicted classes. The fixed-class metric used the union of truth and both fitting arms within a path and tolerance. All 360 equal-batch metric means matched. Of 120 primary sign comparisons, 119 retained their direction. The sole exception was human all-feature 10-component fixed-class macro-F1 on NumPy's Gram path, which moved from +0.0002600933037016917 to −0.0008715034856865237.

I verified the H5AD identities, file digests, original cell and feature order, frozen HVG mask, three observed batches and all expected keys. Classifier training read only reference labels. The reconstruction wrote all 144,000 query predictions before a separate scoring process opened held-out truth. The registered all-cell and reference-only PCA arms used their specified expression rows for centering and fitting. The production anchor checks validate both frozen file hashes, individual SciPy labels and alternate changed-cell sets. All 17 production tests passed, including exact part reassembly and rejection of a forged part.

The two independent fit runs produced the same raw gzip, fit records and fold scores. The updated audit verified each run against every part and reproduced the same audit report. Removing the archive inventory from the packaged results JSON restored the previously verified scientific results digest, `87ae8d894f6ef7c0b3cbe7ceb6c136cb4f8be17c0f9318f4b964c46fa572dfde`. A separate read-only production rerun checked the archived prediction stream, results JSON and summary CSV byte-for-byte. I found no discrepancy in the registered comparison. Its conclusions apply to the six prepared holdouts, the three recorded PCA paths and the pinned software.

## Reproduction evidence

The reconstruction and scoring programs are `reconstruct.py` and `audit.py`. Exact invocations are in `commands.txt`. The [published prediction parts](../prediction-parts/) contain the compressed per-cell results. The [raw-output reference](raw-output-reference.txt) gives the assembly command, whole-stream digest, Git blob and byte length. Independent model-level records and all paired scores are preserved in `independent-fits.json` and `independent-fold-scores.json`.

| Artifact | SHA-256 |
|---|---|
| Source human H5AD | `ebd4d9fb921da72b505e219161f7c418fae9131123411cca635696b538106b5c` |
| Source mouse H5AD | `a7d5b80c9c6c523935266a88eb0ade94a78cf0e4749f77edeb4fdc4883fb3c0e` |
| Prediction and margin CSV, gzip | `098a9f4ff67772dc09f412efe58b63d19942010e297a48ebf03043b42681f1ce` |
| Packaged results JSON | `7e9c94b369547dab2f9f8214ab4e06c04361e739f800325664c1086e71d1fb26` |
| Published summary CSV | `a60a53fc6b9eb557561c33cc69c7415e4097ba714d0478899b0d08f8d1353d5f` |
| Independent fit records | `84f3f8629a3774c0e82f250f38502d5797382d6e6fdf8a924724a30a4bc5e9c7` |
| Independent paired fold scores | `0248c8a830fb958d750322cc2e2d92781003c8b6fc7ebf16062ac6a1f8d6db7e` |
| Independent results JSON | `c84beb7accdb84a4edb549dc94a37ec5867eb95c592737880c4635e38d0e2fcb` |
