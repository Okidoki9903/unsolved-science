# Independent source, protocol and discovery review

Separate AI review, 2 December 2026; not human peer review.

## Revisions and scope

Task base: `f37b6048a071ee81280b05e4b5c582903fa6287b`.
Final local candidate: `8e88c4a98cb1a982594bb30e2c32506abe60eade`, tree
`7f9a8ab851b2e3c131137e746a4bdfabc3fe7e37`. The parent published that tree at
`461f02501f8f25c7430b9ceb1ebeef1539720428`.

The protocol is pinned at `7b8570f6d8559305063bd9e9148d4f9b60b034c6` and the
pre-campaign correction at `144af0a49b7a6847b666de3a8d769fb5f8b1ed36`.
Both preceded the official random-control campaign. The amendment preserves
the original protocol and supersedes its incorrect old-CLI expectation.

This is an optional reproducibility extension. Unseeded stochastic controls are
not inherently erroneous. The default remains unseeded; this patch does not
automatically configure seeds in a full benchmark orchestration.

## Production change and compatibility

Only the random-label component, its local regression/configuration, and the
changelog change. An optional Viash `long` argument admits integers from zero
through 4294967295. Omission keeps the original global `numpy.random.choice`
path. An explicit seed constructs a local `RandomState` and uses the same
weighted, with-replacement algorithm. Training-frequency computation, row order
and prediction provenance are unchanged. The local generator avoids resetting
callers' global NumPy state. Other components and metric formulas do not change.

The negative control reads only train/test inputs. Its API also provides a
solution, which it does not open. Majority vote likewise uses train/test;
true_labels intentionally copies the supplied solution as its positive control.

## Regression adequacy

The synthetic fixture has nonuniform A/B training frequencies, an unused
categorical label of zero weight, and unrelated solution labels. Six controlled
cases cover zero, nonzero and omitted seeds under two fixed ambient states,
checking predictions, full global RNG state, and actual input read paths.

Eight native CLI cases cover repeated zero/nonzero seeds, the uint32 maximum,
omission, and both invalid boundaries. Rejections must leave no prediction file.
These do not rely on two unrelated unseeded runs differing. Both complete
campaigns pass the candidate's three scripts and each original control's two
existing scripts.

## Corrected old-CLI discovery

With all required synthetic inputs supplied, the original native executable
warns that `--seed` is undefined and will be treated as positional, exits zero,
and writes an unseeded prediction. The corrected command, log, output, and source
were inspected. An earlier command missing required inputs exited one for that
separate reason; it does not establish seed rejection.

The controlled synthetic probe executes the full original Python body with an
extra `par['seed'] = 0` under ambient seeds one and two. Its outputs match the
respective legacy draws, its full-state assertions pass, and the fixed vectors
differ at nine of 32 positions. Source inspection confirms the old body never
reads that key. This is direct-Python evidence under controlled ambient state,
not a native seed option being honored.

The pre-campaign amendment correctly changes the diagnostic expectation to
warning plus successful output. Its ordinary unseeded prediction is retained,
never scored or counted among the 32 draws, and excluded from seeded byte
comparisons. This patch does not change Viash's general unknown-option parser.

## Conditional accuracy and scaling

For fixed training counts t_l (total m), query supports q_l (total n), and
with-replacement probabilities p_l=t_l/m, the conditional sampling model gives:

```
E[accuracy]   = sum(q_l * t_l) / (m*n)
Var[accuracy] = sum(q_l * t_l * (m-t_l)) / (m*m*n*n)
```

The exact rational calculation conditions on observed labels; it does not
quantify biological or population-frequency uncertainty. Repeating the same
32 seeds does not add 32 Monte Carlo samples. Sample SD uses denominator 31.
F1 retains the official observed-label union, which can vary across predictions;
this work introduces no fixed-vocabulary macro F1.

The reporting source snapshots at `b8223c2edcc67106f44b43e7e3fb68fcc1d5873b`
derive per-dataset/per-metric control minima/maxima and apply the shared affine
transform. The audit correctly uses one random draw plus majority/true labels
per seed, retains bound ownership/ties, and excludes altered-truth predictions.
It reconstructs the formula without executing R. The R template later replaces
missing scaled values with zero; this audit declares degenerate ranges undefined.
None occurred. The common positive transform cannot reverse within-metric order.

## Independent-verifier method and limits

The verifier derives all accuracy/F1 values using rational TP/FP/FN arithmetic
and all analytic moments from integer counts. It reads raw H5AD files, not just
summaries. It reconstructs all 32 seeded vectors from `RandomState.random_sample`
uniforms and weighted CDF inversion, without calling the task or `choice`.

The algorithm was checked against NumPy 2.2.6's primary source:
https://raw.githubusercontent.com/numpy/numpy/v2.2.6/numpy/random/mtrand.pyx

Its checksum is in `external-source-review.json`; full third-party source stays
outside the contribution. The verifier uses NumPy for the uniform stream, so it
is not an independent implementation/statistical certification of MT19937.

Cyclic truth rotation preserves label marginals. Invariance alone cannot rule
out use of those marginals; source inspection and the registered actual-read
check add evidence of the negative control's train/test-only behavior. This is
a bounded constructed probe, not a universal leakage detector or OS isolation.

No material source, API, regression, protocol or interpretation issue remains.
Execution and numerical results are in `FINAL_REVIEW.md` and the JSON reports.
