# Lean check of the finite witnesses

`FiniteCactus.lean` contains both the executable RSC1 record checker and its soundness proofs. It uses only Lean's standard library. The native executable feeds every record to `checkAt`, which decodes one record and runs the literal label and edge-difference checks.

## What Lean proves

- `decode_layout` proves the position of every triangle ID and label read from the supplied bytes. The decoder requires all `5n+1` bytes at the record offset.
- `graph_edge_iff` identifies each canonical edge with a pair of distinct vertices in the same triangle. `ValidWitness.edgeVertices` bounds the endpoints and `ValidWitness.edgesDistinct` rules out duplicate occurrences of unordered edges.
- `checkAt_sound` proves that each accepted record has `n` triangles with valid IDs and that its labels are injective on all `2n+1` vertex IDs. For `n ≡ 2,3 mod 4`, the labels are at most `3n+1` and exclude `3n`. In the other classes they are at most `3n`.
- `distance_is_absolute` relates the computed natural-number difference to the absolute value of an integer subtraction. `ValidWitness.edgeMultiplicity` proves that every positive allowed value occurs exactly once on the graph's edges and every other value occurs zero times.

The proofs cover individual records. The native driver also checks the header, record boundaries, the supplied record count and end of input. The archive replays use Lean's native compiler and runtime. Separate fixed-partition streams for orders 15–18 also passed the native Lean checker; Python checked the prescribed partitions and matched their ordered graph hashes to the audited inventories. Lean does not prove the fixed-partition or census claims. Python reads and validates gzip and records the stream hashes. The independent Python census and the written counting argument establish that the supplied graphs are connected triangular cacti, pairwise nonisomorphic and exhaustive at each reported order.

The order-18 driver accepted all 11,982,142 records. Both the graph hash and the complete ordered witness hash agree with the fixed-table Python census. [Order-18 command and receipts](FIXED.md)

## Recorded results

| Triangles | Accepted records | Replay time |
|---:|---:|---:|
| 14 | 98,473 | 2.285 s |
| 15 | 321,572 | 8.065 s |
| 16 | 1,063,146 | 29.449 s |

Each archive replay matched the expected uncompressed SHA-256 and passed four positive controls, twelve native rejection controls and one adapter rejection control. The times cover decompression, checking and hashing, excluding the controls and compilation. See the replay receipts and the Lean axiom report.

The fixed-partition stream for order 17 passed the native checker for 3,552,563 records; see [its receipt](evidence/fixed17.json) and [FIXED.md](FIXED.md). The original order-17 stream was audited separately in Python, and the graph hashes match. The original and fixed streams contain different labelings, so their record hashes differ.

## Replay

Build from this directory with Lean 4.36.0 and its bundled C compiler.

```text
lean -j 1 -c FiniteCactus.c FiniteCactus.lean
leanc -O2 -o FiniteCactus.exe FiniteCactus.c
```

On Windows, add the Lean toolchain's `bin` directory to `PATH` before running the executable. For PowerShell:

```powershell
$leanBin = Join-Path (lean --print-prefix) bin
$env:PATH = "$leanBin;$env:PATH"
```

Run the controls by omitting the archive argument. For a full replay, provide the archive, order and expected record count. The optional hash is the SHA-256 of the uncompressed stream.

```text
python -I -B lean_replay.py ./FiniteCactus.exe
python -I -B lean_replay.py ./FiniteCactus.exe order14.rsc.gz --order 14 --records 98473 --expected-sha256 57b8e59f02a92e789608a780237df97c3c7d95bd7ceca5dc9d297af4087cd8eb
python -I -B lean_replay.py ./FiniteCactus.exe order15.rsc.gz --order 15 --records 321572 --expected-sha256 696da9f260e90d5c51e3af13a7f312525541ac20d366fb5dec085ca1fe646925
python -I -B lean_replay.py ./FiniteCactus.exe order16.rsc.gz --order 16 --records 1063146 --expected-sha256 dc41b4c60becbf75e0d5495a952522fc34c8f394f7ce5b4aaa4bef0c13dfe05a
```

The controls cover both label classes, vertex renaming, row order, multi-chunk input, format and length failures, out-of-bounds IDs, repeated labels, and wrong edge differences. The strict hooked control has the exact edge spectrum but uses the excluded vertex label. A separate control detects a damaged gzip checksum.
