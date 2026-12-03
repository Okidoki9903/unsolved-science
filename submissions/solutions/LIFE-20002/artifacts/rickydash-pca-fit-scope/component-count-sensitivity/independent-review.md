# Independent verification

An independent agent read the preregistration and reconstructed the comparison
without importing either sensitivity implementation. Full symmetric Gram
eigendecomposition and direct SVD of each centered selected-feature matrix each
fitted all 240 classifiers and reproduced the same 48,000 predictions. All
9,600 frozen 50-component anchor labels matched by cell ID.

Exact confusion counts independently reproduced:

- 720 arm scores;
- 360 fold differences;
- 120 equal-batch metric means;
- 80 primary sign values; and
- all 16 invariance and lower-dimension match-count decisions.

All 80 registered eigengaps were positive. The maximum relative eigenvalue
difference was `3.09e-15`. All 70 Logistic Regression convergence warnings,
including the seven previously verified 50-component human warnings, matched.
The small 30-component HVG human KNN accuracy mean is exactly `11 / 944096`,
derived from fold correct-count differences `-8/256`, `-1/181` and `+6/163`.

The reviewer verified that official class sets differ between fitting arms in
41 of 120 pairs. Their cardinalities differ in 39: two 10-component human
Logistic Regression pairs exchange one class at equal size. Only the two
10-component mouse Logistic Regression equal-batch means have different signs
for official and pairwise-fixed macro-F1, as documented in the README.

Both completeness validators are on the production path. All eight mutation
tests passed independently. A read-only command with four ambient BLAS threads
reproduced all three output files byte-for-byte.

Final reviewed SHA-256s:

- `predictions.csv.gz`: `15c58abf22d0aeb5890b894951f664edfda73fa9f42feefcaa85d79301021ed2`
- `results.json`: `2348c46ebe2ca4ee5291091befa3c6d315b992515d776a3111624cc61a99c2e5`
- `summary.csv`: `b83dc5eae42cc6c0d150c242986bf283c756e6130669570a8e44f5f4df3d1cf1`
- `analyze.py`: `189037f256e0a7260d0982bcc99daeaac79a8ddd979a7d76640b6755365fa733`
- `test_analyze.py`: `907a15440839b7645f6e3ef9270e569bfc009e14cfe0623e90e74af6c23dcea0`

No material finding remains. These are local computational checks; external
human scientific review remains open.
