# Correction to the supplied-embedding disclosure

On 2 December 2026, an independent reviewer identified an overlap between the
public KNN scoring fixture and the supplied-embedding anchor for A35. All 163
cell IDs, their order, ground truth and KNN predictions coincide. The preceding
metric-encoding audit had already evaluated that prediction when
[the PCA protocol was registered](https://github.com/RickyDash/unsolved-science/commit/6f3e336cde5cdfc38f0fd21dbb0d30bebfba0065).

Five of the six supplied-embedding anchors therefore had known scores: both
methods on A29 and A31, and KNN on A35. Logistic Regression on A35 was the
remaining anchor. All twelve recomputed-PCA method runs, comprising the six
primary paired comparisons, were specified before their outcomes were inspected.
The frozen protocol remains available with its original wording.
