# Independent review of observed-batch validity follow-up

Separate GPT-6 Astra Pro reviewer, 2026-12-02. This is independent AI review,
not external human peer review. The reviewer did not implement the repair or
choose model settings. **No unresolved material finding remains.**

## Reviewed candidate and resolved finding

Final task tree: local commit `4a23fc6988d0db27c4ca2b21bf9b850963229691`,
published identical tree at `229ab9a6776a88162cc7a96ea3fdc6f68ab1a13a`.
The final four source hashes are recorded in `final_reviewed_source_hashes.json`.
The patch is confined to the processor, its argument help, a registered test,
and the changelog. Original base is `f37b6048a071ee81280b05e4b5c582903fa6287b`.

The first review found an inaccurate comparison between pandas lexical sorting
and AnnData's natural sorting. The final source/help now explicitly says
lexicographic sorting; its plain-string regression uses `batch1`, `batch10`,
`batch2`. The comparison to ordinary AnnData writing has been removed. This
resolves the finding. Arbitrary categorical and plain-string encodings are not
claimed to generate identical splits: categorical order remains authoritative.

The production change preserves the category order and sampling algorithm for
valid categorical inputs. It excludes unused levels, refuses missing batch
assignments, and rejects counts outside `1 <= k < n_observed_groups` before
output-writing code. The nonzero/omitted seeding mechanism is unchanged. The
seed-zero repair remains a separate patch.

## Executable evidence independently checked

An independently built candidate copy passed fourteen additional native CLI
probes, including unused levels inserted before/between/after observed groups,
nonalphabetical category order, numeric-suffix strings, invalid counts, missing
values, exact cell partitions, query-label absence, and numeric-row fidelity.
These initial probes used the candidate before the comment/test clarification;
the production logic is identical. See `SOURCE_REVIEW.md` and the probe records.

In a separate checkout of the final candidate, the reviewer combined the
production guard from seed-zero PR #41 and its unchanged `test_seed.py` with the
batch repair and registered both tests. Native Viash 0.9.7 reports **all three
test scripts succeeded**: the official-resource test, twelve batch cases, and
the seed suite (six controlled RNG cases and five independent CLI invocations).
See `coexistence-tests.log`. This demonstrates execution compatibility; it is
not a claim that Git can merge overlapping changelog hunks automatically.

## Both real-resource campaigns verified offline

`verify_campaign.py` is a separate verifier. It does not import `reproduce.py`
or scikit-learn metrics. It reads the checksum-verified official input and each
campaign's full split H5AD files, raw predictions/scores, CSVs and command log.
It was run successfully on both `/workspace/scratch/04ec67b05786/batch-run1`
and `/workspace/scratch/04ec67b05786/batch-run2` after each completion marker
existed. Both campaigns reused the same pinned installed Python environment;
this is not independent-environment replication.

For each campaign, independent verification checked:

- All 34 command exit statuses, including five intended nonzero exits, and the
  fact that all four prediction commands precede any scoring command.
- All fourteen processor cases and thirty actual split H5AD files. Expected
  ordered memberships were reconstructed from the full input and declared RNG
  draws. Invalid cases wrote no files. Complete/disjoint partitions, selected
  groups, PCA/count/normalized-expression rows, feature metadata, label fidelity,
  all class support and unseen query labels matched the published reports.
- Derived inputs preserve the full input's metadata/numeric fields except for
  the one declared batch transformation. The unused level is constructed;
  the unmodified official file is not alleged to contain it.
- Four raw prediction H5AD files align exactly with the 256 A29 query cells.
  All predicted labels belong to the reference vocabulary. The original and
  candidate predictions agree cell-for-cell for both methods.
- Accuracy and macro/micro/weighted F1 were independently calculated from
  integer TP/FP/FN counts and agree with all sixteen raw official metric values
  and reported summaries to within `2e-15`.

| Method | Correct / query | Accuracy | Macro F1 | Micro F1 | Weighted F1 |
|---|---:|---:|---:|---:|---:|
| Logistic Regression | 121 / 256 | 0.47265625 | 0.3282285417758491 | 0.47265625 | 0.4486729880766783 |
| KNN | 99 / 256 | 0.38671875 | 0.2113425145206600 | 0.38671875 | 0.3211704880993108 |

Both versions have these same values. Runtime differences are ordinary measured
run variation; no speed or accuracy improvement follows from this comparison.

Across the two campaigns, all **46 checked files** are byte-identical: four
prediction H5AD files, eight score H5AD files, four prediction CSVs, and thirty
full split H5AD files. The independent verification JSONs also agree exactly.
See `independent-repeat-check.json` and the two independent verification reports.

## Runner review and limits

The runner checks fixed source/data/tool hashes, keeps raw failures in its
command log, uses new output directories, preserves the supplied PCA and all
classes, and runs unchanged default Logistic Regression/KNN. Scoring occurs only
after all four predictions. No held-out label enters model fitting or tuning.
The fixture/resource results support software validity and compatibility; they
do not establish new-study generalization or solve LIFE-20002.

The first development campaign stopped because its audit required exact storage
dtype equality after a valid string-to-categorical round trip. The final audit
allows dtype variation while retaining index/value and numerical-field checks;
this is an appropriate correction. Its stopped state is separately disclosed.
The reviewer's first CSV cross-check likewise inferred numeric cell IDs as
integers; the final independent verifier explicitly reads opaque IDs as strings.
Those development checker failures do not represent scientific results.

Execution here used native Viash with `.engines := []`. Docker/Nextflow and
upstream hosted CI were not executed by this reviewer. Human maintainer review
remains necessary.

## Re-run the independent offline check

After executing the published campaign and retaining its work directory:

```bash
python verify_campaign.py --work-dir /tmp/batch-run --input /tmp/dataset.h5ad --output independent-verification.json
```

Use the campaign's pinned Python requirements. The full official input must match
the SHA-256 embedded in the verifier. No network access or model execution is
performed by this check.
