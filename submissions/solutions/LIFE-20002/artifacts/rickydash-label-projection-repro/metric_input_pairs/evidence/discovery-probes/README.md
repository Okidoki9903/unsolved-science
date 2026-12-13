# Exploratory metric input-pair probes

These recreated probes preserve the earlier exploration that used temporary
files. They use constructed synthetic labels and identifiers, not an official
biological evaluation. They execute the complete production Python metric body
with its Viash parameter block replaced, including H5AD reading and score writing.
They do not run Viash, Nextflow, or a container.

## Executed commands

```bash
/workspace/scratch/04ec67b05786/batch-env/bin/python probe.py \
  --repo /workspace/scratch/04ec67b05786/task_label_projection \
  --output /workspace/scratch/04ec67b05786/metric-pair-review/probes/original
/workspace/scratch/04ec67b05786/batch-env/bin/python probe.py \
  --repo /workspace/scratch/04ec67b05786/task_metric_pairs \
  --output /workspace/scratch/04ec67b05786/metric-pair-review/probes/repaired
```

Choose fresh output paths when repeating; the script refuses to overwrite an
existing output directory. Each output directory contains twelve subprocess
outcomes in `report.json`, source snapshots and their SHA256 values, input H5ADs,
raw score H5ADs where created, the invocation wrapper, and full subprocess logs.
NaN scores are represented explicitly as the string `NaN` in JSON; the raw H5ADs
preserve the original floating-point values.

The repaired probe ran against the uncommitted candidate source. Its report's
`repo_head` is therefore the upstream base, not a claim that the candidate code
was present in that base commit. The snapshotted source hashes are authoritative
for what ran. The same source was subsequently committed locally as
`5fb6317815280789a7cac1946001d1af4cf72e8a`.

## Observations

For both original metrics, valid pairs score 1.0, duplicated IDs are accepted,
and swapping the first two predictions under a repeated ID changes all metrics
from 1.0 to 0.5 while retaining the same observation-name sequence. AnnData emits
a warning about nonunique names; the metric does not reject the input. A unique
ID reorder is correctly rejected already.

Wrong prediction dataset and normalization metadata are accepted by the original
metrics, and the score output takes metadata from the solution. Empty inputs exit
successfully and produce accuracy NaN and F1 macro/weighted NaN, micro zero.

The candidate accepts the valid pair with identical scores and rejects the other
five constructed cases before score-file creation. Each probe runs independently
for accuracy and F1, for twelve invocations per source version.

The registered component regression is broader than these probes (16 cases per
metric), including missing metadata fields, distinct single-side empty/duplicate
inputs, and a hand-derived valid comparison with nontrivial class imbalance.
The parent agent will record the native Viash component and real-resource runs
separately. These exploratory probes are not a substitute for that campaign.
