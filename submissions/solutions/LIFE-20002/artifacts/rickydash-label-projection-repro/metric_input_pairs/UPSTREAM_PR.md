## Describe your changes

The accuracy and F1 components currently accept an empty prediction/solution
pair and write accuracy/macro/weighted NaN values (micro F1 is zero). They also
accept equal duplicated observation-name sequences, and discard conflicting or
missing prediction dataset/normalization metadata when attributing scores.

This patch validates the pair before encoding labels: require nonempty inputs,
unique and identically ordered observation names, and present/matching dataset
and normalization identifiers. The API help states that contract. It does not
sort or rename cells, alter label encoding, change metric formulas, or restrict
a method's internal normalization. Ordinary row-order mismatch was already
rejected and remains so.

The uniqueness/nonempty requirements are made explicit here; AnnData permits
duplicate identifiers, and their previous position-based scores are not all
numerically wrong. Rejection prevents ambiguous cell-to-prediction correspondence.
Both metadata fields are already required by the API and copied by official
method/control producers.

## Executed evidence

- Shared registered regression: sixteen CLI cases per component, with independently
  derived valid scores and rejection-before-output assertions.
- Unchanged production fails first on accepting a duplicated-ID pair and writing
  a score. Candidate accuracy and F1 each pass all three native test scripts.
- Two complete fresh-source/download campaigns on the pinned official 600-cell
  resource: 62 component commands each (32 zero, 30 intended nonzero), plus eleven
  successful setup commands; twelve pairs × two scorers × two variants.
- All twenty candidate malformed-pair scorer calls reject without output.
  Valid Logistic Regression/KNN predictions yield exactly unchanged official
  accuracy and macro/micro/weighted F1. Every query cell remains.
- Separate AI review reconstructs all pairs, independently derives all forty raw
  values/nonfinite entries per run from confusion counts, and verifies fifty
  stable files byte-for-byte across campaigns.
- In a separate combined checkout with PR #42, both components pass all four
  registered scripts. This establishes execution compatibility; overlapping
  source hunks may still need an ordinary merge resolution.

These are constructed robustness inputs on one small resource, not evidence that
the published benchmark is corrupted or a claim of biological generalization.
The predeclared comparison uses already-public scores and makes no accuracy-gain
claim. Independent AI review does not replace human review.

Execution used Viash 0.9.7 generated native executables, Python3.12.16 and pinned
dependencies. Docker/Nextflow and hosted container CI have not run. Initial
missing-requests test failures and the reviewer's corrected empty-weighted-F1
expectation are disclosed with retained logs.

The LIFE-20002 evidence is maintained in existing catalog
[#3416](https://github.com/Okidoki9903/unsolved-science/pull/3416), with
[the protocol committed before confirmation](https://github.com/RickyDash/unsolved-science/commit/309b5ab80c8df510f8ce74d4a1f226317fa459a4).
Full code, raw outputs, reports and exact commands are in the
[metric input-pair bundle](https://github.com/RickyDash/unsolved-science/tree/a99b485a879190e5c8a5825a8589794993a193b6/submissions/solutions/LIFE-20002/artifacts/rickydash-label-projection-repro/metric_input_pairs).
This remains separate from processor fixes #41/#43 and label-encoding repair #42.

## Checklist before requesting a review

- [x] Self-review and separate AI source/evidence review completed.
- [x] Breaking changes: formerly accepted empty/ambiguous/provenance-invalid pairs
  are now rejected; the tested valid official pairs keep identical scores.
- [ ] New functionality.
- [ ] Major changes.
- [x] Minor changes.
- [x] Bug fixes.
- [x] Proposed changes described in CHANGELOG.md.
- [ ] CI tests succeed: native tests pass; hosted container CI has not run.

Prepared by RickyDash with GPT-6 Astra Pro assistance; Open Problems authors and
data contributors are credited in the evidence bundle. Draft for maintainer review.

Hosted status: [Test run46828027083](https://github.com/openproblems-bio/task_label_projection/actions/runs/46828027083) is `action_required` with zero jobs started. Hosted container execution remains pending.
