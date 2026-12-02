# Common difference partitions and full-order replays

For each order 14–18, one prescribed partition of the required edge differences into triangle triples was used for every shape. The partition is different for each order; `fixed14.txt` through `fixed18.txt` give its rows in the searcher's input format. `fixed_difference_parts` in each receipt lists the corresponding triples. The order-14, order-15 and order-18 labelings use the strict near-graceful convention; orders 16 and 17 use graceful labelings.

| Order | Graphs and fixed-partition witnesses | Recorded check | Receipt |
|---:|---:|---|---|
| 14 | 98,473 | Python topology, labels and partition | [fixed14.json](evidence/fixed14.json) |
| 15 | 321,572 | Lean labels; Python partition and graph-hash match | [fixed15.json](evidence/fixed15.json) |
| 16 | 1,063,146 | Lean labels; Python partition and graph-hash match | [fixed16.json](evidence/fixed16.json) |
| 17 | 3,552,563 | Lean labels; Python partition and graph-hash match | [fixed17.json](evidence/fixed17.json) |
| 18 | 11,982,142 | Python topology, uniqueness, literal labels and fixed partition. Lean independently accepted the identical ordered witness stream. | [Python](evidence/audit18.json) · [Lean replay](evidence/fixed18.json) |

For order 17 the independent Python audit of the original witnesses verified the topology, distinct shapes and labels. Its ordered graph hash matches the order-17 fixed-partition replay. For orders 15 and 16, the fixed replay matches the graph hashes from the separately audited centroid inventories. For order 14 the fixed replay itself checked the full topology and found the same sorted shape hash as the original audit. “Independent” here means separate algorithms within this project, not an external replication. Lean proves the literal label checks, not the topology, completeness, or fixed-partition property.

Order 18 used the same hooked table in both runs. The first pass found 11,982,129 labelings and the second pass found the remaining 13. For uniqueness the compact checker converts each balanced diameter-centered tree code to an integer, retaining the center type. Types then alternate along every incidence edge, so the center type and bracket structure recover the full typed code. The checker stores the exact integers for duplicate detection. The published SHA-256 summaries identify the streams for replay. The separate generating-function count also gives 11,982,142. The [Python receipt](evidence/audit18.json) includes the count by number of cut vertices.

## Commands

Run from this directory with Python 3, a C# compiler and, for orders 15–18, the native Lean checker built as described in [LEAN.md](LEAN.md). Use a new work directory for each command. The graph inventories and witnesses are generated as streams; the work directories contain logs and solver binaries. Full runs can take substantial time and memory. For Windows PowerShell, replace `./FiniteCactus.exe` with the built executable's path if needed.

```text
python -I -B stream_census.py 17 banks17.txt <new-audit17-dir> --match-graphs 79bc66f3d58fc51995f362355233a3073c126d41bf2baf757f61cc5a92049ee1
python -I -B stream_census.py 14 fixed14.txt <new-fixed14-dir> --fixed --match-graphs deac9cb5178ba8d7768d2a2f26ec7ebcdd76945524a0edba4042c64af80f587c
python -I -B stream_census.py 15 fixed15.txt <new-fixed15-dir> --fixed --lean ./FiniteCactus.exe --match-graphs 6439d15f7bd039af6a9f04417dc600f9e496d621920a508c491af331f0469859
python -I -B stream_census.py 16 fixed16.txt <new-fixed16-dir> --fixed --lean ./FiniteCactus.exe --match-graphs cac9b85dc4847f4bbf363f21570177991b61df3d94e6062f7d5808148406afd1
python -I -B stream_census.py 17 fixed17.txt <new-fixed17-dir> --fixed --lean ./FiniteCactus.exe --match-graphs 79bc66f3d58fc51995f362355233a3073c126d41bf2baf757f61cc5a92049ee1
python -I -B stream_census.py 18 fixed18.txt <new-audit18-dir> --fixed --compact --match 588e697c9d9f2f3e725d69fd16f1f5eb7697fc9be089b272ddedf3de1a73b09f --match-graphs b3fefbdb625461e76ee685c208d385dba7fd351e59e1de764a9ad24d68bdc656
python -I -B stream_census.py 18 fixed18.txt <new-lean18-dir> --fixed --lean ./FiniteCactus.exe --match 588e697c9d9f2f3e725d69fd16f1f5eb7697fc9be089b272ddedf3de1a73b09f --match-graphs b3fefbdb625461e76ee685c208d385dba7fd351e59e1de764a9ad24d68bdc656
```

A successful fixed replay must finish without error, report the expected graph count, have no unresolved or alternate-table witnesses, and report `fixed_partition_witnesses` equal to the graph count. For orders 15–18 it must also report the matching `lean_driver_output`. The current script records alternate-table witnesses separately, so inspect `search_passes` and `unresolved.jsonl` rather than treating exit status alone as proof of a fixed partition. Earlier receipts predate the `fixed_partition_witnesses` field: their successful pass counts sum to the total and contain no status 0 or 4. `--match-graphs` checks the ordered graph bytes, not the witness bytes; the original and fixed labelings need not have the same record hash. Full streams are not included in this repository.
