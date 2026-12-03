# Processor null-label guard: implementation and native verification

Recorded: 2026-12-03T03:31:30.930909+00:00

## Scope

Branch: `codex/label-projection-continuation-20261203-0317`
Base task commit: `f37b6048a071ee81280b05e4b5c582903fa6287b`
No commit or push performed by this implementer.

Production change: immediately after `ad.read_h5ad`, require the configured `obs_label` column to exist and have no actual `Series.isna()` values. Raise explicit `ValueError` with the selected column name. No string conversion, filtering, imputation, alternate split, output write, seed change or batch-selection change.

Help declares missing values disallowed. Changelog records the input contract. The registered `test_labels.py` uses only existing Python dependencies and invokes the generated executable for every case.

## Command actually run

```bash
cd /workspace/scratch/04ec67b05786/task_continue_20261203
PATH=/workspace/scratch/04ec67b05786/life20002-env-20261203/bin:/workspace/scratch/04ec67b05786/continuation_setup:$PATH PYTHONPATH=/workspace/scratch/04ec67b05786/core_20261203/packages/python/openproblems/src OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1 viash test src/data_processors/process_dataset/config.vsh.yaml -c '.engines := []' --runner executable > /workspace/scratch/04ec67b05786/processor-labels-tests-20261203.log 2>&1
```

Result: exit **0**, **2 of 2** test scripts succeeded. Viash 0.9.7 generated native executables; Docker/Nextflow not executed.

- Existing generic test: official 600-cell / 1,500-feature input; output format validation passes. This generic test omits seed and its observed split is not an experiment or a fixed score comparison.
- New regression: 8 independent CLI invocations. Valid baseline passes; training-bound and query-bound nulls reject; valid literals `nan`, `None`, `NA`, `unknown`, empty and whitespace strings remain unchanged; mixed literal/actual-null input rejects; custom annotation passes despite unused all-null `cell_type`; selected absent column rejects clearly; preexisting output sentinels remain byte-identical after rejection.
- Successful cases compare exact cell membership/order, label categorical values/categories/ordered status, count and normalized layers, and supplied PCA. Test data contain no selected label column or `label` field.
- Every invalid fresh-output case asserts no train/test/solution output file exists. Sentinel case checks all three old byte strings unchanged.
- Fixed nonzero seed 1 and categorical order `query, train` choose query independently of annotation values. No model or metric results were examined.
- `git diff --check` exits 0.

Expected baseline failure marker: `training_null: processor accepted invalid labels`. First case is valid_baseline, so candidate test applied to baseline must reach a valid native success before failing for missing-label acceptance. Parent campaign will execute and record baseline test separately; it has not been executed by this implementer in this turn.

## Reviewer focus

Check exception placement before config read/sampling/writes, null-only semantics, configured annotation selection, no production seed/batch changes, and faithful native-test invocation. This guard applies to source data passing through this processor; external pre-split inputs are outside it. It says nothing about valid label ontology or biological generalization.

## File SHA-256

- `CHANGELOG.md`: `6200b76e7380a60c9b009bafc3634c2d9910366b08d77359f86f579b94902653`
- `src/data_processors/process_dataset/config.vsh.yaml`: `be23289792d0bc8e1c1392c73cfeb15892d6c845a7439b87d594bb0254e3e4e3`
- `src/data_processors/process_dataset/script.py`: `e4196855cef304a6874c46d273aaeb2670ef4ebc176a69b66621855cdc0dd788`
- `src/data_processors/process_dataset/test_labels.py`: `a577ab9eaa81f87e105df66c79b4c5b9fe110e425782cdcd1e119390ee17004d`

Log SHA-256: `c848bbbafa950708719547182a5e302cb658836129e8540aa7e207820a087a37`
