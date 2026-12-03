## Contribution

- **Type:** spec_audit
- **Problem:** LIFE-20002
- **Submission file:** `submissions/solutions/LIFE-20002/rickydash-label-projection-split-reproducibility.json`
- **Models / engines used:** GPT-6 Astra Pro; existing Open Problems components executed with native Viash 0.9.7 and pinned Python dependencies.

## 2026-12-03 follow-up: validate source labels before splitting

The existing processor accepts actual missing source annotations. A native
12-cell fixture writes five null training labels; default KNN emits a literal
`nan` prediction while frequency controls omit nulls and predict A. This is a
concrete inconsistency in the label vocabulary presented to benchmark methods.
The official 600-cell resource itself has zero missing annotations.

[Focused task draft #46](https://github.com/openproblems-bio/task_label_projection/pull/46)
adds an explicit configured-column/null guard before split creation and writes,
argument help, an eight-case CLI regression and changelog. Literal label strings,
custom annotations, seed/batch logic and valid data remain unchanged. This is
complementary to metric label-storage PR #42; invalid training annotations must
be caught before fitting.

The [protocol](https://github.com/RickyDash/unsolved-science/commit/1d8bf5bed22d008d89546780f3d2c63a53eec5fc)
preceded full native confirmation and official-resource execution. Two campaigns
each completed 38 component commands and 11 setup commands with every exit status
expected, including original-code regression failure. Existing processor/LR/KNN
tests and all eight new CLI cases passed. Four method/processor combinations
yield 16 independently reconstructed raw metric values per campaign. Valid
original/candidate splits, predictions and scores are byte-identical; one null
inserted in either an official-source training or query row is rejected before
outputs. Those invalid official copies are never fitted or scored.

LR accuracy/micro F1 remains 0.47265625 (macro 0.3282285417758491,
weighted 0.44867298807667827); KNN remains 0.38671875 (macro 0.21134251452066,
weighted 0.3211704880993108). Every query cell, including the unseen progenitor
cell, is retained. No score improvement or independent-study claim is made.
Separate AI review verified 110 stable artifacts across fresh-source/resource
runs in the same pinned environment, including 28 small result files and 59 source
files. A wording-only report-key correction is documented with original reports,
executed runner, exact diff and checksums; raw outputs/logs did not change.

Evidence and reproduction are under
`artifacts/rickydash-label-projection-repro/input_labels/README.md`.
Task implementation commit: `9ba527d2b6e3259ab6ce6c92a3472a13e403301c`.
Task hosted [Test 47029738609](https://github.com/openproblems-bio/task_label_projection/actions/runs/47029738609)
is `action_required` with zero jobs; completed local native execution is separate.
Docker/Nextflow and human peer review are not claimed. The catalog remains a
manual-review spec_audit with its existing routing failure disclosed.

## Catalog CI routing failure requiring maintainer disposition

On delivery head 7a8d9b0d, submission verification, artifact checks and the informational prior-art check passed. The new [System-1 workflow failed](https://github.com/Okidoki9903/unsolved-science/actions/runs/46867070181/job/143411131505) after routing LIFE-20002 to math_lean: "No .lean proof file found in submission directory."

The [upstream registry](https://github.com/Okidoki9903/unsolved-science/blob/54eb6fadbcfe91be45dd7965fd867428c14969ba/verifiers/registry.py#L21-L53) omits LIFE and defaults unmatched prefixes to mathematics. The dispatcher does not filter contribution types. No documented field is missing from this spec_audit; current contribution instructions retain maintainer review. A read-only import reproduced the routing. The current biology plugin is also not a label-projection verifier.

`random_control/evidence/CATALOG_CI_DIAGNOSTIC.md` preserves the source, observed failure and independent audit. The protection snapshot lists the successful validate-and-verify context as required; the new failed job is not listed there, but remains an actual failure. No grading infrastructure, acceptance condition, permission or contribution category was changed. Both scientific campaigns remain complete and independently verified. This draft does not claim all CI passed.

## 2026-12-02 follow-up: reproducible random-label controls

The existing random-label control uses a separate global NumPy stream and has no seed option. The focused [task draft #45](https://github.com/openproblems-bio/task_label_projection/pull/45) adds an optional uint32-range seed, including zero, with an isolated legacy RandomState. Omission preserves incoming global-stream behavior; training frequencies, sampling, output schema and cell ordering stay unchanged. This is an opt-in extension, not a claim that stochastic controls are inherently erroneous or that one seed guarantees whole-workflow determinism.

- Two completed native Viash 0.9.7 campaigns, each with 134 component-related commands, eleven setup commands and 76 scorer calls yielding 152 raw values. Two recorded calls are explicitly direct-Python original-script references.
- The new regression covers six controlled full-script and eight native CLI cases. Candidate tests pass all three registered scripts; unchanged random/majority/true controls each pass both existing scripts.
- The declared 32 seeds (0–31) are repeated in the second campaign, not treated as 64 samples. Independent AI review reconstructs every draw, all raw values, exact conditional chance moments and all 256 scaled entries per campaign. All 137 stable full-run files match byte-for-byte; 132 small outputs are published.
- On the unchanged 344/256 seed-123 split, random accuracy averages 0.05749512 (SD 0.01382793), versus analytical expectation 0.06113735. Raw Logistic Regression accuracy stays 0.47265625, while reconstructed control-scaled accuracy ranges 0.42796610–0.45344130. Macro-F1 scaling stays constant because majority sets its lower bound. The shared affine scaling preserves metric order; R reporting/Nextflow was not executed.
- The original CLI warns about an undefined --seed and succeeds with an unseeded output. A published pre-campaign amendment corrects the initial rejection expectation; those diagnostic outputs are retained but not scored.
- The scoped truth-rotation check preserves marginals, so it is supplemented by source/read-call checks and is not a universal leakage proof. No biological confidence interval, new-study claim, classifier tuning or accuracy-improvement claim is made.

[Complete executed evidence and independent verifier](https://github.com/RickyDash/unsolved-science/tree/d334e0b719c2098caa285d8bb0b5acafd6359c64/submissions/solutions/LIFE-20002/artifacts/rickydash-label-projection-repro/random_control) · [Published protocol](https://github.com/RickyDash/unsolved-science/commit/7b8570f6d8559305063bd9e9148d4f9b60b034c6) · [Pre-campaign correction](https://github.com/RickyDash/unsolved-science/commit/144af0a49b7a6847b666de3a8d769fb5f8b1ed36).

All scientific, reviewer and upload jobs have finished. Nested/combined manifest, submission and PR-author checks pass; these are static packaging checks. Task hosted [Test run 46866436565](https://github.com/openproblems-bio/task_label_projection/actions/runs/46866436565) is action_required with zero jobs started. Native success is distinct from hosted/container CI and external human review. This extends existing #3416; the separate encoding, PCA, donor-overlap and plate-layout work is preserved.

## 2026-12-02 follow-up: valid metric input pairs

The same executed audit now covers the scoring boundary. The original accuracy/F1 components accept an empty pair and write accuracy/macro/weighted NaN values (micro F1 is zero). They also accept conflicting or missing prediction dataset/normalization metadata and equal duplicated cell-ID sequences. Ordinary unique-ID row reordering was already rejected and is acknowledged.

The focused repair validates nonempty, unique, identically ordered cell IDs and present/matching provenance before encoding. It makes uniqueness/nonempty requirements explicit; previous duplicate-ID scores were not necessarily numerically wrong. No sorting, label recoding, formula change or method fitting change is introduced.

- Two completed native campaigns: 62 component commands (32 zero, 30 intended nonzero), 11 setup commands and 48 scorer invocations each.
- Both metric suites pass all three registered scripts; the new regression has 16 CLI cases per metric. A separate combined checkout with label-encoding PR #42 passes four scripts per metric.
- Independent AI review reconstructs all 12 pairs and all 40 raw numeric/nonfinite values per campaign, including all 16 valid baseline values.
- Valid Logistic Regression/KNN scores and all query cells are preserved. Fifty full-execution stable files match byte-for-byte; expression-bearing inputs stay outside Git and are regenerated.
- Initial missing-requests test failures and a corrected reviewer expectation are preserved. Both scientific campaigns and reviewer processes have stopped successfully.
- Manifest/submission checks are static packaging checks. Native execution is separate from task hosted/container CI and external human review.

[Focused task draft #44](https://github.com/openproblems-bio/task_label_projection/pull/44) · [Executed evidence and independent verifier](https://github.com/RickyDash/unsolved-science/tree/a99b485a879190e5c8a5825a8589794993a193b6/submissions/solutions/LIFE-20002/artifacts/rickydash-label-projection-repro/metric_input_pairs) · [Declared confirmation protocol](https://github.com/RickyDash/unsolved-science/commit/309b5ab80c8df510f8ce74d4a1f226317fa459a4).

This remains in existing #3416. Seed/batch repairs #41/#43 and the other continuation's encoding, PCA, macro-F1 and numeric-PCA work are preserved. The malformed pairs are constructed robustness inputs; no corruption of published benchmark results, biological generalization or performance improvement is claimed.

## 2026-12-02 follow-up: observed-batch validity

The same split audit now includes a separately predeclared and independently reviewed repair for unused batch levels and invalid holdout sizes. On the official 600-cell resource, adding one unused category makes the original processor write 600 training / 0 query cells with exit 0. The repair retains the unmodified 419 / 181 partition. Zero/all holdouts and missing batch assignments now fail before output writes; valid categorical order is preserved and plain-string ordering is explicit.

- Two complete native campaigns, each 34 expected command outcomes and 14 official/perturbed processor cases.
- The new 12-case regression and ordinary component test pass. A separate checkout combining this patch with the seed-zero repair passes all three registered scripts.
- Existing Logistic Regression/KNN predictions and all 16 official accuracy/F1 values on the valid seed-123 split are unchanged.
- Independent AI review reconstructs all split memberships and recomputes scores from TP/FP/FN. Across campaigns it verifies 46 raw prediction/score/CSV/full-split files byte-for-byte.
- The new and combined repro manifests and current author-aware submission check pass. These are static packaging checks. Original execution outputs are preserved unchanged.
- Both scientific campaigns and reviewer processes have finished. Native execution is distinct from hosted/container CI, which has not run for the task draft.

[Focused task draft #43](https://github.com/openproblems-bio/task_label_projection/pull/43) · [Executed evidence and independent verifier](https://github.com/RickyDash/unsolved-science/tree/b8834e4d964056dbea4b53df4cb1185485352832/submissions/solutions/LIFE-20002/artifacts/rickydash-label-projection-repro/batch_integrity) · [Pre-execution protocol](https://github.com/RickyDash/unsolved-science/commit/64cbd008de2396a915e584404b5fdec47b356273).

This follow-up stays within this existing catalog contribution. The newer metric-label audit [#3823](https://github.com/Okidoki9903/unsolved-science/pull/3823) and PCA study [#3825](https://github.com/Okidoki9903/unsolved-science/pull/3825) were checked and preserved. The metadata perturbations are constructed robustness inputs; no biological generalization or accuracy improvement is claimed.

## Original seed-zero contribution

The existing Open Problems label-projection processor ignores an explicit seed of `0` because it checks seed truthiness before calling `random.seed`. This makes the requested split depend on the ambient RNG state. The defect is still present at task revision `f37b6048a071ee81280b05e4b5c582903fa6287b`.

This is a focused **specification audit and reproducibility contribution** for LIFE-20002. It builds on the Open Problems ecosystem and credits its authors. The earlier catalog audit [#484](https://github.com/Okidoki9903/unsolved-science/pull/484) is acknowledged; this submission adds a distinct, executed label-projection finding.

## Included work

- A minimal upstream patch using `seed is not None`, configuration clarification, and deterministic regression coverage. Nonzero seeds and omitted-seed semantics remain compatible.
- A bounded split-audit utility recording input/configuration hashes, selected batches, ordered cell IDs, partition integrity, feature/label fidelity, all observed class supports, and unseen query labels.
- A pinned reproduction runner, exact dependencies, source revisions, provenance/license evidence, raw predictions and official metric outputs, command logs, resource measurements, and an independent AI subagent review.
- Two completed runs on the official 600-cell immune-cell-atlas test resource, using the unchanged Logistic Regression and KNN components and supplied PCA. Seeds `0` and `123` and the comparison were committed [before inspecting scores](https://github.com/RickyDash/unsolved-science/commit/6ed517041919fb19b67f6532a863a7a3dc74a967). All query cells and labels were retained.

The complete bundle is under `submissions/solutions/LIFE-20002/artifacts/rickydash-label-projection-repro/`. Start with its `README.md`, `results/metrics.csv`, and `evidence/independent-review.md`.

## Evidence and validation actually run

- Original processor: deterministic new regression failure, with compatibility evidence for nonzero and omitted seeds.
- Repaired processor: both registered test scripts pass through Viash 0.9.7's generated native executable.
- Split-audit unit tests: five tests pass, including eleven deliberate corruption subcases.
- Primary and fresh-source reproduction: each reaches all 25 expected command statuses (24 successes and the intentional original regression failure). The fresh run reproduces four prediction CSVs and two split reports byte-for-byte, and all 16 official metric values.
- Separate AI review independently recomputes accuracy and macro/micro/weighted F1 from TP/FP/FN counts and checks source/PCA/partition fidelity.
- `sci_check.py`, `unsolved.py check`, and `verify_submissions.py --base 3924a870f2e90afc335a10e943d37cfaca94fcdc --pr-author RickyDash` pass. These are static packaging checks and explicitly retain manual scientific-review requirements.

The executed contribution is preserved at [67fce37a](https://github.com/RickyDash/unsolved-science/commit/67fce37acf178f9f09ddf17ca59ce1a83f9f0f14).

## Scope and limits

This does not solve LIFE-20002, claim leaderboard credit, introduce a new classifier, or claim improved accuracy or biological generalization. The official task remains batch holdout; no new-study-transfer claim is made. Prepared PCA is preserved, and unseen query labels are reported rather than discarded. The default seed-zero Logistic Regression convergence warning is retained and disclosed without tuning after seeing results.

Execution used native Viash with `.engines := []`; Docker, Nextflow, and the normal container workflow were unavailable. Fresh reproduction reused the pinned installed Python environment. No registered LIFE-20002 scientific verifier exists, so this draft requests manual review.

The task-repository repair is fully preserved in `upstream.patch` and published at https://github.com/RickyDash/task_label_projection/commit/6b2691d6a8c79134ab4a122e9701de012c49e789 . Its dedicated upstream draft is [openproblems-bio/task_label_projection #41](https://github.com/openproblems-bio/task_label_projection/pull/41). The patch bytes and consumed source hashes match the previously executed and reviewed version.

Prepared by RickyDash with GPT-6 Astra Pro assistance. Independent AI review is not external human peer review. No pull requests were merged; auto-merge, force pushes, and unrelated branch changes were not performed.


## Applicable contribution checklist

- [x] Submission created with `submit-init` and completed under the current schema.
- [x] Local submission and manifest checks pass; current PR-author check uses `RickyDash`.
- [x] Public contributor handle used; no private contributor data included.
- [x] All code and evidence are under the prescribed LIFE-20002 artifact directory.
- [x] Problem brief, existing audits, and known dead ends were checked.
- [x] The contribution diff does not modify verification infrastructure.
- [x] The spec audit identifies a concrete reproducibility failure and an executable additional check.
- [x] Scientific limits and remaining maintainer review are explicit.
