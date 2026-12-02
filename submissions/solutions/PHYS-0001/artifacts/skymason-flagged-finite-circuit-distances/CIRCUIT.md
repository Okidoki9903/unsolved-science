# Flagged physical memories for the five-block Cayley CSS codes

Each weight-six check is measured with one syndrome ancilla and the two-flag circuit of Chamberland and Beverland, Figure 7(a), with a Hadamard dual for the other check type. The syndrome ancilla visits its six data neighbors in the order D1 through D6. The complete interaction order is `D1 F1 D2 F2 D3 D4 F1 D5 F2 D6`. Each flag is read independently after the gadget. All shots and all flag values are retained. [Chamberland and Beverland (2018)](https://quantum-journal.org/papers/q-2018-02-08-53/)

For an X check the syndrome ancilla starts in $|+\rangle$, controls each CNOT, and is measured in X. Its flags start in $|0\rangle$, act as targets, and are measured in Z. Interchanging X and Z interchanges preparations and readouts and reverses every CNOT. In the noiseless circuit each flag interaction occurs twice and cancels. The program verifies the entire sparse CNOT transformation in each measurement phase against the bare stabilizer measurement, including all flag and data coordinates. CNOTs have no phase on computational-basis inputs.

All X checks run first, followed by all Z checks. The physical ancilla registers are reset and reused between sectors. For $n=5m$ data qubits there are $2m$ checks per sector. Two registers of $2m$ flags and one register of $2m$ syndrome ancillas bring the width to $11m$. Each sector requires ten conflict-free CNOT layers, each containing $2m$ disjoint gates. One extraction round takes 20 entangling layers and $40m$ CNOTs, plus two preparation and two readout time steps.

## Circuit-distance lower bound

An elementary circuit fault means a Pauli outcome of one physical noise channel or an orthogonal preparation or readout error. The complete local state-space calculation is in the companion flag-gadget certificate. For every pattern of $v$ faults within a check with both flag outcomes zero, the final data error has an X-component representative of weight at most $v$ and a Z-component representative of weight at most $v$. The two sector representatives can be chosen separately. A claim that one mixed Pauli representative always has total support at most $v$ would be stronger and is contradicted by the local enumeration.

Assign each syndrome or flag preparation, readout, idle, data-to-ancilla CNOT, and ancilla-to-flag CNOT fault to its unique active check. Count data-only idle faults and boundary preparation or readout faults as singleton data contributions. To see why the local property composes, consider a pre-existing data error entering an X-check CNOT. Its Z component can propagate from the data target to the syndrome control, where this Z component cannot spread to any other data or to an X-check flag. A pre-existing X component on the data target stays on the data. The Hadamard-dual statement holds during Z-check extraction. Thus faults assigned to other checks or to earlier rounds may alter a syndrome record, but cannot supply another check's flag flip or create an additional data hook through that check. Each individual flag measurement is a detector. If all global detectors are zero, each check's own flags are zero.

Adding the local representatives yields a representative of weight at most the total physical fault count in each CSS sector, modulo the corresponding stabilizers. For the matching memory basis, the initial, time-difference, and final syndrome detectors telescope to the syndrome of the terminal data readout error. Thus an undetected observable flip implies a nontrivial logical in the appropriate sector with weight no greater than the number of faults. This gives a sectorwise circuit-distance lower bound equal to the static sector distance. A minimum opposite-sector logical applied as terminal measurement errors gives the matching upper bound when the observable set detects it.

## Physical checks

The Stim circuits prepare and measure data in the requested memory basis. Every CNOT is followed by independent uniform two-qubit depolarization of total strength $p$. Allocated idle wires in every CNOT layer receive independent single-qubit depolarization. Data receive idle noise during each ancilla preparation and readout step. Each preparation and each readout has an independent probability $p$ of the orthogonal error. At four rounds there are $8m\cdot4$ individual flag detectors and $4m\cdot4$ ordinary syndrome detectors when both flags are used.

The `[[2750,554,10]]` physical experiment tracks all 554 logical observables in both memory bases. Exhaustive local fault propagation and its static distance give circuit distance at least ten. Ten terminal measurement flips produce zero of 26,400 detectors and flip ten observed logicals in each basis. The physical circuit distance is therefore exactly ten. Each noiseless circuit also passes Stim's detector determinism check. The previously known eight-location bare-circuit X-memory witness flips four flag detectors, and its Z-memory counterpart flips two. Both still flip observables. In the no-flag control they pass all ordinary syndrome detectors. The one-flag circuit detects those two particular witnesses as well, although its local check has other unflagged faults exceeding their fault budget.

At $p=0.008$, all 32 shots in each two-flag memory basis raised at least one flag and all shots were retained. The receipt records flag, syndrome and undecoded observable flips for the no-flag, one-flag and two-flag controls. These counts test the physical noise and detector plumbing. They are not decoded logical failure probabilities or a threshold estimate.

The larger-code tests use one anticommuting observable in each basis. The circuit generator accepts sparse check rows in the five-block layout and checks all temporal and flag parities in Stim. For the `[[22110,4426,12]]` code, the published X and Z weight-twelve witnesses meet only at qubit 0. Each therefore supplies the observable that detects the opposite twelve terminal measurement faults. For the `[[13780,2760,11]]` code, solving the stabilizer-commutation and anticommutation equations supplies a suitable observable for each given eleven-qubit terminal pattern. The independently verified static distances and the all-fault bound apply to the complete logical codespace. The larger numerical experiments explicitly measure one logical per basis.

| Four-round code | Physical width including ancillas | Gate layers per round | CNOTs per round | Flag detectors | Syndrome detectors |
|---|---:|---:|---:|---:|---:|
| `[[2750,554,10]]` | 6,050 | 20 | 22,000 | 17,600 | 8,800 |
| `[[13780,2760,11]]` | 30,316 | 20 | 110,240 | 88,192 | 44,096 |
| `[[22110,4426,12]]` | 48,642 | 20 | 176,880 | 141,504 | 70,752 |

## Replay

The numerical circuit tests require Python, Stim and NumPy. The recorded versions are Stim 1.15.0 and NumPy 2.5.5. Run from the artifact directory.

```sh
python3 flag_memory.py --out memory_receipt.json
python3 large_memory.py --code d11 --rounds 4 --shots 16 --out d11_four_rounds.json
python3 large_memory.py --code d12 --rounds 4 --shots 16 --out d12_four_rounds.json
```

The optional `--compare-certificate static_matrices.py` verifies every sparse row against the independent static generator. Neither large run constructs a complete dense logical basis. Each high-weight terminal witness is checked by Stim's full measurement-to-detector converter using a valid all-zero clean reference and its changed raw data readout record. Each large circuit also undergoes Stim's noiseless detector error-model determinism check.

## Paired decoder experiment on 2,750 data qubits

A block fails if any of the 554 logical predictions after four rounds is wrong. Each sampled block was decoded twice. The baseline telescopes the terminal syndrome and uses min-sum belief propagation with 30 iterations, scaling 0.75, and order-zero ordered-statistics decoding. The flag-aware version first uses the measured flag pairs to choose a local correction from a single-fault prior, then decodes the remaining syndrome with the same algorithm. Both use all shots. The terminal decoder discards the intervening syndrome history after the telescoping sum. For each memory basis we also tested the sum against the exact parity of the final readout on 32 synthetic random measurement records.

| Physical noise per location | Shots per basis | X failures, baseline / flag-aware | Z failures, baseline / flag-aware |
|---:|---:|---:|---:|
| 0.025% | 128 | 4 / 1 | 11 / 0 |
| 0.05% | 128 | 62 / 36 | 64 / 37 |
| 0.1% | 128 | 128 / 128 | 128 / 128 |
| 0.8% | 128 | 128 / 128 | 128 / 128 |
| 0.05%, fresh seeds | 512 | 215 / 133 | 211 / 136 |

We selected the fresh-seed point after the initial sweep. In X memory, the flag-aware decoder corrected 99 blocks the baseline missed and missed 17 the baseline corrected. The analogous counts in Z memory were 91 and 16. These results concern this decoder and one code size. The larger-code runs above validate physical witnesses and include raw noise checks. A circuit threshold would require decoded size scaling.

## Complete replay

From the artifact directory, run the following in a Python 3.12 environment. Every witness and deterministic detector count is checked, and the noisy controls retain every shot. Seeded counts can vary across processor instruction sets and Stim versions.

~~~sh
python3 -m pip install -r requirements.txt
python3 replay_flagged.py
~~~
