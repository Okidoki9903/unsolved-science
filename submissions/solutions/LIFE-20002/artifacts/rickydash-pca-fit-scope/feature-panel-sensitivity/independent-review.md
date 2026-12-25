# Independent verification

An independent agent verified the archived preregistration, both H5AD
SHA-256s and dataset identifiers, the task commit and recorded software
metadata. It did not import `analyze.py`.

Two independent numerical routes—a full symmetric Gram eigendecomposition and
direct SVD of the centered selected-feature matrix—reproduced all 9,600
predicted labels. All 4,800 all-feature labels were also checked against both
prior cell-ID CSVs and 24 archived native prediction H5ADs.

Exact rational confusion counts reproduced:

- 144 arm scores;
- 72 fold differences;
- 24 equal-batch means;
- 12 feature-panel interactions;
- 24 changed-prediction counts and all class cardinalities;
- seven convergence-warning flags; and
- all eight registered direction checks.

All 16 PCA component boundaries agreed; the maximum relative eigenvalue
difference was `2.33e-15`. Six mutation tests passed. A separate read-only run
with four ambient BLAS threads verified all three output files byte-for-byte,
and the standalone verifier recreated the compressed prediction bytes.

Final SHA-256s reviewed:

- `predictions.csv.gz`: `f5942a442238d79c7530f36953a3c916582e9020a3279e81a5068d00bb0e1dcc`
- `results.json`: `724ce4d2f88c9869300e7e42f22d8a0e08db252e9a3ab4d1a27e26cd4c471322`
- `summary.csv`: `df6b9a2866b2774021f4e790f2854ce992ed680dd8809d7de2a0684193426079`
- `analyze.py`: `1bc2db7ce3e2964ed1d26010b032d8f2d693d8ac4bf28b84b6dab7706e58c8d4`

The reviewer also rechecked the corrected interaction prose and all five of 24
official class-universe changes. Human Logistic Regression accuracy is the only
direction reversal among the eight registered direction checks. Conclusions
are limited to these six prepared batch holdouts; external human review remains
open.
