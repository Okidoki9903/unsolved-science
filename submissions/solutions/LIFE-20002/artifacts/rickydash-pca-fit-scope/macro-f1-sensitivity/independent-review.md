# Independent computational review

**Passed.** I verified the registered protocol at
`3da7a21aa1e00a3767bfcfb15ce908e3c8e7fe02` and the frozen evidence against
Git objects at `6aaa252a6bf05bac311033a72c72e65200c1bc09`. My reconstruction
used direct h5py reads, integer confusion counts, rational arithmetic and a
second calculation with explicit class lists in scikit-learn 1.6.1. It did not
use the sensitivity implementation.

The public archives contain predictions and scores. For truth, I checked all
1,200 ordered source-cell identities and labels against the two
checksum-pinned original H5ADs and all six native held-out solution files. I
also checked the 108 archived prediction and score H5ADs, including the
published accuracy and macro-F1 values.

All 12 matched comparisons, 16 equal-batch summary fractions and 430
per-class rows reproduced exactly, including each integer TP, FP, FN, support
and reduced F1 fraction. Two pairs had an arm-specific official class set.
Human A29 KNN contributed +0.0059652753 through removal of `plasmablast`, and
mouse MUC13974 Logistic Regression contributed +0.0834556884 through removal
of `pancreatic acinar cell`. The other ten components were exactly zero. Both
fixed universes preserved every sign. The dataset-truth delta equals the
pairwise-union delta multiplied by the ratio of their class counts in these
data.

The corrected predicates are used by the production analysis, the six frozen
evidence SHA-256s match, and I independently reran the seven tests
successfully. Verified `results.json` SHA-256:
`e8f28fdc4c7cb377203ee2d1ea86cdfdc5c0aeb6305961e4500ce8e8b1c9f442`.
This AI review covers the two frozen resources and their predictions. The
original benchmark scores remain authoritative.
