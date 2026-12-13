# Independent verification

An independent agent implemented the complete comparison without importing the
published analyzer. With the registered SciPy full-Gram eigendecomposition, it
fitted all 240 classifiers and reproduced the compressed prediction file
byte-for-byte: 48,000 predictions across 1,200 distinct query cells. All
24,000 default predictions and 360 default arm scores also match the frozen
component-count evidence.

Exact count-based reconstruction reproduced 720 arm scores, 480 arm class
counts, 360 paired fold differences, 120 equal-batch means, all 240 warning
flags and all 40 primary sign decisions. It confirmed 55 human and 15 mouse
default warnings, no higher-iteration warning, 395 human and four mouse
changed predictions, and no changed prediction in a default arm that did not
warn. The sole registered sign exception is human frozen-HVG 30-PC accuracy.
The independent program writes predictions before loading held-out labels for
scoring. Source hashes, dataset IDs, feature/cell identities, all 80 positive
component boundaries and the exact classifier parameter difference were also
checked.

The review additionally performed an explicitly post hoc numerical-path check.
Relative to the registered SciPy path:

- NumPy full-Gram eigendecomposition changed 26 of 24,000 higher-iteration
  human labels in 20 fits and retained 38 of 40 primary signs. Human
  all-feature 10-PC fixed-class macro-F1 is the additional exception, with a
  higher-iteration mean of `+0.0002600933` rather than the registered
  `-0.0016382535`.
- Direct feature-matrix SVD changed 24 higher-iteration human labels in 15 fits
  and retained the registered 39 of 40 signs.
- Both alternatives reproduced every default label and warning flag, every
  mouse label and the human frozen-HVG 30-PC accuracy exception.

All 80 projected cell-by-cell Gram matrices agree to maximum relative
Frobenius errors of `3.13e-14` (NumPy Gram) and `3.03e-14` (direct SVD), so the
label changes occur despite basis-invariant projected geometry agreeing at
floating-point precision. The sensitivity result is therefore valid for the
pinned numerical path, while small higher-iteration directions require the
documented implementation qualifier. Frozen official/default evidence is
stable across all three paths.

The bundled `independent-review-work/` directory preserves the independent
implementation, exact commands, full reconstructed results, verification log
and per-fit alternate-decomposition evidence. The published analyzer also
verified all outputs byte-for-byte with four ambient BLAS threads, and all 11
mutation cases passed after both registered budgets were independently
mutated. No discrepancy remains in the pinned evidence. External human
scientific review remains open.
