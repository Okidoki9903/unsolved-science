# Order-ten coloring-game sweep

## Statement

The designated-opening sweep found **zero three-to-four-color reversals** among all 12,005,168 unlabeled simple graphs on ten vertices, including 288,597 disconnected graphs. Alice's first move was fixed in each comparison, and Bob moved next. [Full sweep](recorded/full.json) · [Checkpoint journal](recorded/full.checkpoints.jsonl) · [Verification](recorded/verified.json)

| Designated-opening outcome | Count |
| --- | ---: |
| Alice wins at three colors and at four colors | 105,740 |
| Bob wins at three colors, so four was unnecessary for this comparison | 119,945,940 |
| Alice wins at three and Bob wins at four | 0 |
| Unresolved | 0 |
| **All designated openings** | **120,051,680** |

An empty-board Alice win means that at least one first move is winning. Color names are interchangeable at that first move. The lower solver found a winning first move on 32,254 graphs, and each of those graphs had a winning first move at four colors. Bob wins from the empty board at three colors on the other 11,972,914 graphs. This also excludes a three-to-four-color reversal from the empty board at order ten.

## Method and exact coverage

An exact static three-colorability check excludes lower-palette Alice wins on graphs that have no proper three-coloring. The solver runs minimax on the remaining graphs. For each Alice-winning first move at three colors it resolves four colors independently. If a designated reversal is found, the program checks every other four-color opening on that graph as well. A degree bound and a scheduling argument close some positions early. To use the latter, sort the at-risk uncolored vertices by their number of available colors. If the vertex at index `i` has more than `2i` available colors on Alice's turn, or more than `2i+1` on Bob's turn, Alice can color them in that order before any can be blocked. She skips vertices that Bob has already colored. [Solver](order10/OrderTen.cs)

The pilot chose one random row per equal-sized catalogue interval using seed `1020610`. It checked 12,000 graphs and compared the selective classification against exact minimax run at both palettes on every sampled opening. All required answers matched. The measured search times were 0.183 seconds for the selective solver and 6.802 seconds for the all-opening baseline. Including the catalogue scan, the whole-run forecast was about 184 seconds. The full run used 139.672 CPU seconds and 141.573 wall-clock seconds on a single worker. [Pilot](recorded/pilot.json)

The Python audit checked the summed outcomes and all 49 consecutive row ranges and ran independent named-color minimax on 240 sampled palette decisions. All agreed. A skipped upper decision is recorded as `HighNotRun` because the corresponding lower opening already favors Bob. [Audit](recorded/verified.json)

## Remaining empty-board palette pairs

The full run resolved every graph at each remaining adjacent pair. All pairs had zero reversals and zero unresolved comparisons. [Full empty-board run](recorded/empty-full.json) · [Checkpoint journal](recorded/empty-full.checkpoints.jsonl) · [Verification](recorded/empty-verified.json)

| Empty-board palette pair | Lower Bob win | Upper Alice win | Reversals |
| --- | ---: | ---: | ---: |
| 3→4 | 11,972,914 | 32,254 | 0 |
| 4→5 | 2,250,370 | 9,754,798 | 0 |
| 5→6 | 333,443 | 11,671,725 | 0 |
| 6→7 | 7,415 | 11,997,753 | 0 |
| 7→8 | 223 | 12,004,945 | 0 |
| 8→9 | 11 | 12,005,157 | 0 |
| 9→10 | 0 | 12,005,168 | 0 |

Each row partitions the entire order-ten catalogue. If both facts are available for a graph, it appears under lower Bob win. Alice can win with one color only on an edgeless graph, and Borowiecki and Sidorowicz prove that an empty-board win with two colors carries over to every larger palette. All palettes of size ten or greater exceed the maximum degree. Thus the exact checks and the endpoint arguments exclude empty-board palette reversals at order ten. [Borowiecki and Sidorowicz, Section 4](https://doi.org/10.1016/j.disc.2005.11.060)

For each adjacent pair from `4→5` through `9→10`, a lower Bob win or an upper Alice win settles the graph. The selected solver tries the upper palette first where a static lower obstruction has yet to be found. It independently evaluates the lower palette whenever the upper palette favors Bob. A degree bound certifies every palette above the maximum degree. The inventory records lower-loss proofs, upper-win proofs, and reversals separately for each pair. Individual palette decisions made unnecessary by these proofs are recorded as `NotRun`.

For palettes four and five, the exact game state consists of the uncolored vertices and, for each color, the uncolored vertices where that color is forbidden. Coloring a vertex removes it from each set and adds its remaining uncolored neighbors to the set for the chosen color. This suffices for all future moves. Two colors with identical forbidden sets are interchangeable, and sorting the sets identifies more equivalent states. At larger palettes the solver stores the colored vertex classes directly. [Empty-board solver](order10/EmptyTen.cs)

The same 8,000 catalogue rows were used to compare search orders and a marking-game certificate. In the marking game the players alternately choose an unmarked vertex. An Alice strategy that keeps fewer than `q` marked neighbors at every unmarked vertex gives a legal strategy in the coloring game with `q` colors, regardless of Bob's color choices. The certificate helped some individual decisions. Upper-first without marking had the lowest projected total time at 1,841 CPU seconds, compared with 2,034 seconds for upper-first with marking and 4,960 seconds for lower-first with marking. Every evaluated outcome matched the all-palettes reference on the pilot. The selected whole-order run took 1,650.734 CPU seconds and 1,695.338 wall-clock seconds. [Upper first](recorded/pair-upper-pilot.json) · [Upper first with marking](recorded/pair-upper-mark-pilot.json) · [Lower first with marking](recorded/pair-lower-mark-pilot.json)

The audit validated 49 designated-opening checkpoints and 121 empty-board checkpoints. Independent named-color controls matched 240 designated-opening decisions and 44 further empty-board decisions. One additional empty-board control reached its 200,000-state limit. Every production comparison was resolved.

## Bob-first three-to-four comparison

The separate Bob-first sweep also resolved all 12,005,168 order-ten graphs. Alice wins at three colors with Bob starting on 22,083 graphs, and all of those graphs also favor Alice at four. The remaining 11,983,085 graphs already favor Bob at three. There were zero reversals and zero unresolved production comparisons. The run took 77.531 CPU seconds and its audit checked 49 checkpoint ranges. It includes all 288,597 disconnected graphs. [Pilot](recorded/bob-first-pilot.json) · [Full run](recorded/bob-first-full.json) · [Checkpoints](recorded/bob-first-full.checkpoints.jsonl) · [Audit](recorded/bob-first-verified.json)

The Bob-first position is unchanged if Alice first colors a newly added isolated vertex. This covers the designated isolated opening on eleven-vertex graphs for the same palette pair. The prior empty-board results consider Alice as the starting player.

The fixed-seed pilot drew 12,000 graphs and compared each needed outcome against exact minimax without the static-colorability filter or scheduling shortcut. The separate named-color audit models the added isolated vertex explicitly. It matched 28 decisions and reached its 220,000-state budget for two additional controls. The replay wrapper points to the catalogue in `order10/`. [Solver](bob-first/BobFirstTen.cs) · [Audit source](bob-first/verify.py)

After fetching the catalogue to `order10/`, replay this sweep from the artifact directory.

```sh
pwsh -NoProfile -File bob-first/run.ps1
pwsh -NoProfile -File bob-first/run.ps1 -Full
python -B bob-first/verify.py
```

To check the recorded evidence directly, use `python -B bob-first/verify.py --reports recorded --prefix bob-first-`.

## Limitations

The finite exclusion uses the complete catalogue of simple graphs at order ten. The empty-board conclusion covers every palette. The designated-opening sweep compares three and four colors after one specified legal first move. Independent named-color controls used a finite state budget, while the production comparisons were all resolved. The finite exclusion is presented for mathematical and source review. Upstream has no registered machine verifier for this problem.

## Catalogue and earlier work

The downloadable catalogue is described in [CATALOGUE.json](CATALOGUE.json). The reports use Brendan McKay's complete order-ten simple graph file, including disconnected graphs. Each run hashes the compressed input while reading it and streams the decompressed graph rows. [McKay catalogue](https://users.cecs.anu.edu.au/~bdm/data/graphs.html) · [CC BY 4.0 release](https://users.cecs.anu.edu.au/~bdm/data/) · [Graph6 format](https://users.cecs.anu.edu.au/~bdm/data/formats.txt)

The earlier independent empty-board computation through nine vertices was reported by `siddsg7`. The order-ten solver in this package was implemented independently. [Prior finite computation, PR #2684](https://github.com/Okidoki9903/unsolved-science/pull/2684) · [Pinned prior commit](https://github.com/Okidoki9903/unsolved-science/pull/2684/commits/cec252b81e6fe86774ec0ee660dd8646aa8898f0)

The underlying question was posed by Xuding Zhu. The ordinary alternating game considered here is also the starting point of Hollom's later work on ordered variants. [Zhu's question](https://doi.org/10.1006/jctb.1998.1878) · [Hollom](https://arxiv.org/abs/2308.03528)

## Reproduction

Run in this artifact directory with fresh report tags. The recorded run used PowerShell 7.6.9 with .NET 10.0.14, Python 3.12, and one search worker. Install Python's named-control dependency with `python -m pip install -r requirements.txt` in the environment you want to use. The solvers compile with PowerShell's `Add-Type`.

```sh
curl --fail --limit-rate 512K --output order10/graph10.g6.gz https://users.cecs.anu.edu.au/~bdm/data/graph10.g6.gz
pwsh -NoProfile -File order10/run.ps1 -Tag pilot
pwsh -NoProfile -File order10/run.ps1 -Full -Tag full
python -B order10/verify.py
pwsh -NoProfile -File order10/empty.ps1 -Strategy UPPER -Tag pair-upper-pilot
pwsh -NoProfile -File order10/empty.ps1 -Strategy UPPER -Marking -Tag pair-upper-mark-pilot
pwsh -NoProfile -File order10/empty.ps1 -Strategy LOWER -Marking -Tag pair-lower-mark-pilot
pwsh -NoProfile -File order10/empty.ps1 -Full -Strategy UPPER -PilotTag pair-upper-pilot -Tag empty-full
python -B order10/verify_empty.py
```

Compare the `Counts`, `InputSha256`, and `OutcomeSha256` fields with the two full reports under `recorded/`. The outcome hashes encode the ordered graph6 rows and their decisions. Machine timing is expected to vary. The inventory checks compare every checkpoint to the final totals.

To audit the recorded reports without replaying the searches, copy this artifact directory to a fresh working directory. Copy the files under `recorded/` into `order10/` and run the two Python verifiers. This audit needs the Python dependency and can use the recorded reports directly. The solvers and both audits are supplied as source, and `SHA256SUMS` lists the replay sources, recorded evidence, and data manifest.
