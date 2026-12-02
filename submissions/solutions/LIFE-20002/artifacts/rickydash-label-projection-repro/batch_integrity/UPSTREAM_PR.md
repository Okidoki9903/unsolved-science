# Published focused upstream draft

https://github.com/openproblems-bio/task_label_projection/pull/43

## Describe your changes

The processor samples all categorical batch levels, including levels with no cells, and accepts holdout counts that leave an empty training or query partition. On the official 600-cell immune resource, adding one unused category makes seed 9 write **600 train / 0 query** cells with exit 0. Requesting zero or all three batches similarly writes an empty side.

This patch samples only observed groups, rejects missing batch assignments, and requires `1 <= num_test_batches < n_observed_batches` before output writes. Existing categorical order is retained. The declared string-column API also works for plain strings; their newly supported order is explicitly lexicographic. No classifier, metric, seed default or sampling algorithm is changed.

## Evidence and compatibility

| Case | Original train / query | Repaired behavior |
|---|---:|---|
| Unmodified resource, seed 123 | 344 / 256 | Same ordered memberships |
| Unmodified resource, seed 9 | 419 / 181 | Same ordered memberships |
| One unused category added, seed 9 | 600 / 0 | 419 / 181, identical to unmodified input |
| Zero / all holdout batches | 600 / 0 or 0 / 600 | Rejects before outputs |
| Missing batch assignment | Accepted; unknown-group cell enters training | Rejects before outputs |

The unused/missing metadata inputs are constructed robustness cases; the unmodified official resource is not alleged to contain these defects.

- The registered regression runs 12 independent CLI cases: five valid and seven invalid, including category order, numeric-suffix plain strings, custom batch columns, multiple held-out groups, and empty/single-group inputs.
- Original production code fails the new regression deterministically. The repaired component passes both registered test scripts.
- Two complete campaigns each execute 34 expected command outcomes, including 14 real-resource processor cases. Unchanged Logistic Regression/KNN predictions and all 16 official accuracy/F1 values agree across original and repaired valid splits.
- Independent AI review reconstructs both campaigns from full input/split H5ADs and recomputes scores from TP/FP/FN. A separate checkout combining this repair with [seed-zero PR #41](https://github.com/openproblems-bio/task_label_projection/pull/41) passes all three registered scripts. Overlapping changelog/registration edits may need ordinary merge resolution.

[Complete executed evidence and independent verifier](https://github.com/RickyDash/unsolved-science/tree/b8834e4d964056dbea4b53df4cb1185485352832/submissions/solutions/LIFE-20002/artifacts/rickydash-label-projection-repro/batch_integrity) · [Protocol committed before execution](https://github.com/RickyDash/unsolved-science/commit/64cbd008de2396a915e584404b5fdec47b356273) · [Existing LIFE-20002 catalog audit](https://github.com/Okidoki9903/unsolved-science/pull/3416).

Executed with Viash 0.9.7's native executable runner, `-c '.engines := []' --runner executable`, Python 3.12.16 and pinned dependencies. Docker/Nextflow were unavailable; the [hosted Test workflow](https://github.com/openproblems-bio/task_label_projection/actions/runs/46820201063) reports `action_required` and has started zero jobs, so hosted container CI remains pending. Fresh runs used fresh sources/downloads and the same installed Python environment. The evidence establishes software correctness/compatibility, not biological generalization or an accuracy gain.

## Checklist before requesting a review

- [x] Self-review and independent AI review completed; findings resolved.
- [x] Bug fix documented in CHANGELOG.md.
- [x] Both registered native test scripts pass; combined seed/batch suite also passes.
- [ ] Hosted/container CI completed.

Prepared by RickyDash with GPT-6 Astra Pro assistance. Independent AI review is not external human peer review. Draft for maintainer review.
