# A ten-layer, two-flag syndrome extraction for five-block CSS codes

SkyMason · PHYS-0001 · finite-circuit reduction

A concurrent round measures all X and Z checks in ten disjoint CNOT layers. The matched serial round uses twenty. Both rounds apply the same gates in the same order on each syndrome meter, and preserve the full directional circuit distances. On the 2,750-data-qubit code, both use 22,000 CNOTs per round. Concurrency increases the live wire count from 6,050 to 9,350 and reduces data idle locations per round from 52,800 to 19,800.

## Which codes and distances enter the experiment?

The matrices come from the five-block family over $(C_{11}\rtimes C_5)\times C_T$. The two generator lists for the cyclic coordinate have voltages $(-1,-1)$ and $(-5,-3)$. Each check has six distinct data neighbors. The four edge blocks have total data degree four and the vertex block has degree eight. The problem's weight limit concerns the number of data sites in a check. The published matrices, generator order and stabilizer rows stay the same in each comparison. [Earlier distance certificates](https://github.com/Okidoki9903/unsolved-science/pull/3875)

| Period | Data qubits | Logical qubits | Rate | Exact $d_X=d_Z$ | Registered distance upper bound |
|---:|---:|---:|---:|---:|---:|
| 5 | 1,375 | 279 | 20.29% | 5 | 5 |
| 6 | 1,650 | 334 | 20.24% | 8 | 12 |
| 10 | 2,750 | 554 | 20.15% | 10 | 10 |

The registered verifier checked commutation, both ranks, weights and rates for all three native matrix payloads. It reported its distance status as `upper_bound_only`. The bundled independent enumeration excludes every lighter logical in each sector and supplies a witness attaining each entry in the exact column. `static_controls.json` contains both sets of results.

## Why ten layers work

Write $X_j(g)$ for an X meter, $Z_i(h)$ for a Z meter and $Q_{ij},V$ for data blocks. For $s,t\in\{0,1\}$, the $Q_{ij}$ contacts are at $L_i^s g$ and $R_j^t h$. The $V$ contacts are at $R_j^{-t}g$ and $L_i^{-s}h$. Each left permutation commutes with each right permutation. A shared $Q_{ij}$ contact therefore has a paired common contact on $V$. The calendar gives the two contacts the same relative X-before-Z order. Consequently their unwanted X-meter to Z-meter terms cancel in binary arithmetic. Checking every input direction of the CNOT map also verifies the phases because CNOTs are phase-free permutations. The construction needs no nearest-neighbor layout. Hardware routing, crosstalk and reset latency beyond the declared clocks are outside the noise model. [Lifted-product circuit scheduling](https://arxiv.org/abs/2608.19917)

Each meter owns six data gates and four flag gates, giving a lower bound of ten disjoint entangling layers. The chosen schedule attains it. A census of 630 possible local words up to flag renaming gives four that meet the zero-observed-flags fault budget. The search finds 1,114,624 labelled calendars in the stated row-uniform, termwise-cancellation class. The noisy experiment uses one fixed calendar throughout. Swapping just the two X0 contacts on Q00 retains the local words and gate matchings. It creates 1,100 incorrect syndrome-transfer coefficients at period ten. The local flags extend the two-flag measurement construction of Chamberland and Beverland. Parallel schemes using shared flags have different ancilla and decoding assumptions. [Flag circuits](https://quantum-journal.org/papers/q-2018-02-08-53/) · [Shared-flag circuits](https://arxiv.org/abs/2407.00607)

For a zero-detector fault configuration, the two observed flags bound each check's final spreading-component error by the number of faults on that check, modulo its own stabilizer. Errors that travel through shared data enter a foreign meter in its nonspreading Pauli component. Summing the matching-basis initial, successive and terminal detector equations gives the final syndrome. A logical change with zero detectors therefore costs at least $d_X$ physical faults for Z memory and $d_Z$ for X memory. Independent readout flips on a minimum logical attain this bound when the complete logical basis is read. This argument applies to any positive number of complete rounds in the stated local Pauli model. `concurrent_distance.md`, `concurrent_fault_receipt.json` and `circuit_witnesses.json` give the proof, fault controls and literal minimum-weight readout injections.

The ten-layer circuit also attains a peak-width lower bound under the private two-flag, local-certificate assumptions. Immediately after the third data contact a meter fault can spread onto three of six data sites. If fewer than two flags are open, at most one further readout fault hides this hook. Both flags must be open then. Because a meter participates in every layer, this cut occurs for all meters between layers five and six. With $c$ total checks and $n$ data qubits, at least $n+3c$ wires are simultaneously live. See `width.md` for assumptions and proof, and `CALENDAR.md` for the calendar and count.

| Resources per round, period 10 | Matched serial | Concurrent | Concurrent with extra idle ticks |
|---|---:|---:|---:|
| Live wires | 6,050 | 9,350 | 9,350 |
| CNOT gates | 22,000 | 22,000 | 22,000 |
| CNOT layers | 20 | 10 | 10 |
| All extraction ticks including ancilla preparation and readout | 24 | 12 | 24 |
| Data idle locations, all extraction ticks | 52,800 | 19,800 | 52,800 |
| Idle locations across all live wires | 88,000 | 55,000 | 167,200 |

## Physical sampling and decoding

Stim samples full, separately prepared X and Z memories. A CNOT is followed by two-qubit depolarizing noise at probability $p$. Every idle live wire in an extraction tick receives single-qubit depolarizing noise at $p$. A preparation has a basis-flipping Pauli and a readout has a classical flip, each independently at $p$. Initial data preparation and terminal measurement are noisy. Extracting X and Z sequentially permits an ancilla bank to be reset and reused. Concurrent extraction needs both banks at once. The padded control holds the concurrent wires live for twelve extra idle-only ticks at every round. It restores the serial round time and data-idle count while increasing ancilla idle exposure.

The matched serial control uses exactly the *new* calendar's per-meter order. Reusing a count from the prior serial study would change both the clock and a local gate order. This experiment reruns both arms with independent physical samples. `design.json` fixes the four-round endpoints, seed banks, sample sizes, decoder prefixes and all 24 primary comparisons. It also fixes the four padded controls. No flagged shot or decoding failure was discarded. [Earlier serial decoder study](https://github.com/Okidoki9903/unsolved-science/pull/3916)

Both arms receive the same decoding procedure with priors from their own physical circuit. Fifteen iterations of min-sum belief propagation estimate a physical data correction, followed when needed by a residual correction using spreading-check flags and terminal ordered-statistics decoding of order zero. Only the matching syndrome history and flags of the spreading checks are decoder inputs. Final individual data and the complete logical basis enter only the evaluator. Block failure means at least one encoded bit is wrong. A second decoder, belief propagation with order-zero localized statistics decoding, was run on a fixed prefix of both seed banks. Per-shot wrong-bit counts, fallback calls and stream fingerprints are in `measured.json`.

The independent model audit derives detector and readout sensitivities by propagating Paulis backward through the literal circuit. It checks raw physical signatures and the complete joint probabilities of retained detector parities and all encoded logicals against forward calibration or the original mixed-basis Stim model. The period-one control also retains every detector from both bases. `TRANSFER.md` describes each check and `model_audit_receipt.json` lists per-circuit counts and differences.

## Observed full-block failures after four rounds

Each entry counts physical shots with at least one wrong logical bit. The serial and concurrent arms use independent seed banks. All totals across codes and bases are descriptive. The size- and basis-specific uncertainty and multiplicity-adjusted tests are in `summary.json`.

| Physical noise | Matched serial | Concurrent |
|---:|---:|---:|
| 0.05% | 21/576 | 2/576 |
| 0.1% | 395/768 | 40/768 |
| 0.2% | 768/768 | 590/768 |
| 0.8% | 384/384 | 384/384 |

The per-code table reports **serial / concurrent failure counts on equal-sized, independent arms**. Each column heading gives the number of blocks per arm.

| Data qubits | Memory | 0.05% (96) | 0.1% (128) | 0.2% (128) | 0.8% (64) |
|---:|:---:|---:|---:|---:|---:|
| 1,375 | X | 6 / 1 | 54 / 6 | 128 / 92 | 64 / 64 |
| 1,375 | Z | 5 / 1 | 67 / 8 | 128 / 97 | 64 / 64 |
| 1,650 | X | 1 / 0 | 46 / 9 | 128 / 96 | 64 / 64 |
| 1,650 | Z | 3 / 0 | 69 / 4 | 128 / 87 | 64 / 64 |
| 2,750 | X | 3 / 0 | 72 / 5 | 128 / 109 | 64 / 64 |
| 2,750 | Z | 3 / 0 | 87 / 8 | 128 / 109 | 64 / 64 |

Each of the six 0.1% comparisons and six 0.2% comparisons favors the shorter schedule after Holm adjustment across the 24 prespecified primary comparisons (two-sided Fisher tests, family level 0.05). At 0.05% failures were rare and the individual comparisons did not reach this adjusted criterion. At 0.8% every sampled block failed with both schedules. The code provides Wilson intervals per arm and pointwise Newcombe intervals for risk differences.

At period six, restoring twelve idle ticks per parallel round increased failures at 0.1% from 9/128 to 110/128 in X memory and from 4/128 to 112/128 in Z memory. At 0.2% the corresponding counts were 96/128 to 128/128 and 87/128 to 128/128. Padding exposes all live ancillas as well as data, so it changes more than data wait time.

The fixed localized-statistics decoder prefix failed 82/204 serial and 34/204 concurrent blocks across the grid. Only two prefix shots per schedule, code and basis were allocated at 0.8%. The per-shot pairing for this decoder comparison is **within** each schedule. The main circuit contrasts use independent shots.

## Distance-matched duration and equal extraction time

The separate duration experiment sets the noisy round count to the measured distance (5, 8 and 10). At 0.1%, full-block failures across the six code/basis combinations totaled 153/192 for serial and 44/192 for concurrent extraction. At 0.8%, both failed 96/96. The duration-matched cells have 32 physical shots per arm at 0.1% and 16 at 0.8%.

On the period-six code, four serial extraction rounds and eight concurrent rounds both take 96 extraction ticks. At 0.1% the serial and concurrent Z memories failed 69/128 and 6/32, respectively (six-test Holm-adjusted two-sided Fisher $p=0.0020$). The corresponding X counts were 46/128 and 5/32 ($p=0.167$ after adjustment). The runs at 0.075% and 0.8% also appear in the packet. At equal extraction time the two arms still differ in wire count, number of two-qubit gates, and distribution of idle locations.

## Reproduce the results

The quick check needs Git and Python 3.10 or newer. From the artifact directory in an upstream checkout, run the following command. It verifies file hashes, recomputes the primary tables from every saved shot and checks the bundled native matrix with the registered upstream verifier.

```sh
python3 replay.py --stored
```

For fresh sampling use Python 3.12, a C++20 compiler and the pinned Python packages. On a Mac, the Command Line Tools for Xcode provide a C++ compiler. The code uses CPU sampling. The commands below assume the current directory contains this study.

```sh
python3.12 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
python replay.py --workers 2
```

The fixed banks specify sampler versions, seeds and shot boundaries. Stim can produce different bit streams on different CPUs or releases. File hashes and the stored-shot analysis are platform independent. The binary transfer, local flag certificate and circuit distance have separate exact checks. The following commands run those controls or reproduce each physical detector signature. Put the generated receipts in a temporary directory.

```sh
result=$(mktemp -d)
python calendar_check.py --verify
python ten_layers.py --compare-calendar calendar.json --compare-payload solution.json.gz --receipt "$result/map.json"
python interleaved_paths.py --suite --out "$result/faults.json"
python controls.py --out "$result/witnesses.json"
python mixed_audit.py --output "$result/models.json"
```

The distance-matched and equal-clock experiments have a separate self-contained packet and a second way to reconstruct the raw readouts. This command checks its stored observations. Add `--fresh --workers 2` to its final line to regenerate the additional 704 physical shots and repeat its readout audit.

```sh
packet=$(mktemp -d)
python -m zipfile -e PHYS_0001_memory_duration.zip "$packet"
python "$packet/duration/replay_duration.py"
```

The finite data support a comparison of two circuits under one specified stochastic model and decoder. The depth and width bounds apply to the defined private two-flag gadget. The 0.8% circuit-level threshold and asymptotic distance milestones remain open for this submission. The fixed-voltage family itself has a previously documented bounded-distance obstruction. [Fixed-voltage obstruction](https://github.com/Okidoki9903/unsolved-science/pull/3894)
