# Independent source and protocol review: metric input pairs

Separate AI review, 2 December 2026. This is not external human peer review.

## Reviewed revisions

- Unchanged task: `f37b6048a071ee81280b05e4b5c582903fa6287b`.
- Candidate local final commit: `df4e5d7ec438567489c34ec39c654e7ff535fee7`.
- The parent subsequently published the same candidate tree at
  `fca2c2599c3754a64e7362594e2ad881e6ada024`; publication was handled by the parent.
- Declared protocol: catalog commit `309b5ab80c8df510f8ce74d4a1f226317fa459a4`.
- Label-encoding compatibility source: task commit
  `e9c4d353b8d625bf6404a772ebfb0c39cbb5e093` (PR #42).
- Common: `d2678f23bc1ac2ec0a87574b6622bbbc00828e6f`.
- Core: `1a25802f0a764a3edc7ec17947ac24c6d5c2a12d`.

## Finding and contract

The original metrics already reject unequal ordered cell identifiers. This
contribution should not be described as adding their first identity check.
However, an equal duplicated index cannot establish an unambiguous mapping
between individual cells. A permutation within duplicated names can leave the
index equality check unchanged while changing the compared labels. Empty pairs
also do not define a usable evaluation population.

The new nonempty/unique requirements are an explicit contract tightening. The
previous file schema did not prohibit those inputs, and a duplicate-ID score is
not necessarily numerically wrong when the positional correspondence happens to
be correct. The API description and declared protocol now explain this nuance.

Both input schemas already require `dataset_id` and `normalization_id`. Inspected
official method/control producers copy these identifiers from the query; the
benchmark workflow pairs a state's prediction with that state's solution. An
unchecked metadata mismatch can yield a numerically plausible score carrying
the solution identifiers, concealing that the prediction came from a different
declared dataset or preparation. The guards protect attribution and do not
prohibit methods' internal preprocessing.

## Minimality and compatibility

The production change is limited to the two metric scripts. Both reject empty
or duplicated indices, retain strict ordered equality, and check presence and
equality of the two provenance fields. Validation occurs before label encoding
and before an output score is constructed. It does not sort, reindex, rename,
drop cells, repair labels, choose a label vocabulary, or change a metric formula.
The scripts' complete source tails from `print("Encode labels", flush=True)`
onward remain byte-identical to the pinned original implementations.

The guards are intentionally duplicated in these two short executable scripts;
the change does not introduce a dependency/helper framework. API documentation
and one inherited test resource cover both components. Missing metadata is
checked symmetrically, although the official-resource robustness campaign only
mutates the prediction side; synthetic regression coverage checks either side.

The two methods, processor, prepared fields, seed, and method defaults are
unchanged. Existing seed-zero, batch-selection, label-storage, and F1-meaning
contributions remain distinct. Compatibility here means preserving valid scores
and the separately tested label-encoding fix, not proving that every external
producer complies with the tightened API.

## Regression adequacy

Each metric inherits 16 cases: one valid pair with scores derived from a small
confusion table and 15 rejection cases. Coverage includes duplicated IDs on
either/both sides, a within-duplicate permutation, empty inputs on either/both
sides, ordinary reordering, unequal lengths, and missing/mismatched provenance.
Tests require a diagnostic and no output file on rejection. The valid case also
checks metric identifiers and provenance. Categorical label storage deliberately
keeps this regression independent of PR #42.

The final test-only follow-up runs the duplicate-both case before asymmetric
duplicates. Against original scripts it therefore demonstrates actual acceptance
of an ambiguous pair, rather than failing first because a pre-existing rejection
has a different error message. Production guards did not change in that follow-up.

In an isolated reviewer checkout, the final pair guards/tests and PR #42's exact
label-encoding behavior/tests coexist. With the completed `metric-env`, both
native Viash suites exited zero, each passing all four test scripts. Exact
combined sources, environment, patch, fixture identities, commands, and logs are
recorded in `coexistence-record.json`, `coexistence.patch`,
`coexistence-fixtures.json`, and the `coexistence-*-complete-env.log` files.

The first combined-suite attempt in the older `batch-env` failed the existing
configuration checker because `requests` was absent. The remaining three scripts
per metric passed. That attempt and its logs are retained; it was not counted as
a successful suite. The final suites used the parent's complete 31-package
environment, without disabling URL/config checks. A separate review environment
was installed during coordination but was not used to run scorers or tests.

## Protocol and execution review

The protocol identifies exploratory synthetic discovery, a fixed official small
resource, two unchanged methods, a locked seed and split, ten fixed malformed
variants, every requested metric, and fresh-source repeat requirements. It
acknowledges that the valid baseline scores were already public. This is an
integrity/compatibility confirmation, not a blinded performance experiment.

The runner completes both prediction processes before loading ground truth for
audit/scoring. Method commands receive only training and query files. Source
inspection confirms the official methods fit the supplied training PCA/labels
and predict on supplied query PCA. The offline verifier confirms the query lacks
labels, all row values match the pinned input, and no solution path enters a
prediction command. This is source/argument/input inspection, not a filesystem
access sandbox trace.

Preserving supplied PCA/HVG fields does not demonstrate training-fitted
preprocessing; the protocol makes no such claim. Batch categories are not
presented as independent studies or donors. Every query cell and all label
support, including unseen query labels, remain in the scores. No cell-based
biological uncertainty interval is estimated.

## Disposition

No material source, API-documentation, regression, or protocol issue remains.
Numerical/evidence review is recorded separately after completed campaigns.
Container/Nextflow execution and hosted CI remain separate gates; local native
Viash results do not establish either.
