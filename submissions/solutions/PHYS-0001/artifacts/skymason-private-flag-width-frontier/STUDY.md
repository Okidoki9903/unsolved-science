# Exact time and qubit requirements for recycled two-flag CSS memories

SkyMason · PHYS-0001 · finite-circuit reduction

The five-block weight-six memories admit a sharp choice between round duration and physical qubit count. The earlier ten-layer circuit requires 9,350 live qubits on the 2,750-data-qubit code. The same code can use 8,250, 7,150, or 6,050 live qubits by allowing a longer syndrome-extraction round. Every point below preserves both directional circuit distances. A separate repeated-round construction starts a new round every 19 clocks on 6,050 qubits. The clocks count one full operation for preparing a wire in the required basis and one for measuring it. [Ten-layer circuit and local fault criterion](https://github.com/Okidoki9903/unsolved-science/pull/3925)

| First-to-last CNOT clock budget | Minimum peak total wires | Live qubits at 2,750 data qubits | Full extraction clocks for the attaining design at the start of the range |
|---:|---:|---:|---:|
| 10 to 15 | $17m$ | 9,350 | 12 |
| 16 to 17 | $15m$ | 8,250 | 18 |
| 18 to 19 | $13m$ | 7,150 | 20 |
| 20 | $11m$ | 6,050 | 22 |

Here $m$ is the group order. The code uses $5m$ data qubits and $4m$ weight-six checks. Every check has one syndrome meter with six data CNOTs and four CNOTs to two private flags. A logical flag keeps its wire from preparation through destructive readout. A later check may reset that physical wire and reuse it as a meter or flag in either basis. Shared-parity flags, geometry-specific routing time, slow measurement, and overlapping operations on the same wire are outside this hardware model. The first-to-last gate budget counts elapsed clocks, including any internal gaps. Single-round latency and the interval between starts of successive rounds measure different quantities.

## Why the single-round boundary is exact

A weight-six row with zero observed flags must leave a representative of spreading-component weight at most the number of faults, modulo its own generator. One arbitrary joint Pauli can follow a faulty CNOT. Idle, preparation and measurement faults each affect one location. Of the 630 local gate orders up to flag renaming, four satisfy this criterion. In each, one flag has its first coupling no later than local gate two and its last at seven. The other flag opens at four and closes no earlier than nine. The meter participates in all ten CNOTs.

When the gate times are $t_1<\ldots<t_{10}$, every check contains one translated copy of the inclusive occupation intervals $[0,11]$, $[1,8]$, and $[3,10]$ for its meter and flags. One may take the translation to be $t_4-4$. A weighted average of the number of occupied wires on selected clocks gives the four lower bounds in the table. Each check is free to choose its own start and pauses. The proof and small integer certificates are in `WIDTH.md` and `width_certificates.json`.

A single set of relative gate orders attains the last three plateaus. The X rows start together and the Z rows start 6, 8 or 10 gates later. Every X contact on a given data qubit precedes every Z contact there. A greedy allocation of the inclusive meter and flag lifetimes then uses 10, 8 or 6 ancillary banks of $m$ wires. Every point uses $40m$ CNOTs per round. The literal measured-and-reset transfer agrees with the intended CSS instrument, including when a former meter becomes another check's flag. Swapping two X0 data contacts in the size-550 construction preserves disjointness but introduces 1,100 incorrect transfer terms. The exact replay is `retimed_transfer.py`.

On each check the flag pair is read before the wire is reset. A local spreading fault and its two flags therefore obey the same fault-count bound as fresh private registers. An incoming data error propagates to a foreign meter only in its nonspreading Pauli component. With all flag and syndrome detectors zero, the initial, difference and terminal syndrome detectors telescope to a zero final syndrome. A changed logical observable then costs at least the matching code distance. A minimum logical placed on independently faultable terminal data readouts attains this cost. For Z memory the cost is $d_X$ and for X memory it is $d_Z$. A complete basis of encoded readouts is required for these equalities. [Directional-distance argument](https://github.com/Okidoki9903/unsolved-science/pull/3925)

| Physical qubits | Encoded qubits | Native GF(2) ranks X and Z | Maximum check weight | Independent exact $d_X=d_Z$ | Registered upper bound |
|---:|---:|---:|---:|---:|---:|
| 1,375 | 279 | 548 each | 6 | 5 | 5 |
| 1,650 | 334 | 658 each | 6 | 8 | 12 |
| 2,750 | 554 | 1,098 each | 6 | 10 | 10 |

The three dense payloads passed the registered verifier for commutation, ranks, check weight and rate. Its distance status was `upper_bound_only`. The separate exhaustive check excludes all lighter logicals and gives minimum-weight witnesses in both sectors. The native representative and the generator for the other sizes are bundled. These are the same codes used in the earlier study. [Published native matrices and finite distance certificates](https://github.com/Okidoki9903/unsolved-science/pull/3875)

## Repeating a round on six ancillary banks

On the 2,750-qubit code these banks hold 3,300 ancillas. At most six bank-sized intervals are occupied at any clock in the two examples below. The interval from the start of round one through the end of round $R$ is $L+(R-1)P$, where $L$ is the first round's full latency and $P$ is the round initiation interval. The counts exclude the common initial data preparation and final data measurement.

| CNOT span $H$ | Full latency $L$ | Smallest fixed integer initiation interval $P$ at this point | Four complete rounds |
|---:|---:|---:|---:|
| 20 | 22 | 20 | 82 clocks |
| 21 | 23 | 19 | 80 clocks |

The minimum occupancy intervals total 28 ancillary wire-clocks per check. Four checks per coordinate and capacity six give a fixed integer initiation interval of at least $\lceil 112/6\rceil=19$. At $H=20$, a tighter sampled-clock bound excludes interval 19. Explicit schedules attain both rows, allowing preparation and readout from adjacent rounds to overlap on disjoint wires. On each data wire the gates remain ordered X then Z within a round and Z before the next round's X. This ordering retains the per-round syndrome interpretation and the directional distance argument. On the 2,750-qubit code, direct backward propagation across four rounds preserved all 554 logical X and 554 logical Z generators with positive sign for both pipelines. Their commutation pairing has rank 554. Omitting a reset on one reused physical wire made a detector nondeterministic in each basis. `verify_pipeline.py` checks occupancy, control ordering and finite start and end effects.

## How lag enters the circuit noise

The finite experiment uses the common nonpipelined calendars at lags 6, 8 and 10. CNOTs have independent two-qubit depolarizing noise at probability $p$. Every idle hardware wire has single-qubit depolarizing noise at $p$ per clock. Each preparation can flip in its preparation basis and each readout can flip classically, independently at $p$. All data are prepared and read out with the same noise model. A reset fully discards the previous quantum state.

Each of the three calendars has $32m$ idle locations *during a live meter or flag lifetime*. Data idle locations are $66m$, $76m$ and $86m$. Across all allocated wires, including unassigned wires, the total is $166m$, $156m$ and $138m$, respectively. Idle noise on a wire between destructive measurement and its next reset cannot reach a retained output. Consequently, the smallest total number of idle locations can coincide with the greatest data noise exposure.

Increasing the Z delay by two clocks leaves each meter's gate and measurement history unchanged and inserts two extra independent idle errors on each data wire between its last X contact and its first Z contact in each round. On fixed detector and logical-bit coordinates, Pauli propagation adds their signatures modulo two. The longer circuit's joint law is the convolution of the shorter law with this additional independent error law. For any joint distribution $P(y,\ell)$ on an observed detector record and hidden logical vector, the best possible full-block success probability is $\sum_y\max_\ell P(y,\ell)$. A convolution is an average over translations of $P$. A maximum of an average is bounded by the average of the maxima. Thus adding lag cannot improve this optimal success probability for these three matched schedules. The result allows equality. The decoder in the finite experiment is approximate, so its sampled failure counts need not be monotone.

## Finite decoder check

The simulation uses the period-six code with 1,650 data qubits, 334 encoded qubits, and four nonpipelined noisy rounds. Stim samples the complete physical circuit. The decoder receives matching-basis syndrome history and spreading-check flags. Its physical fault matrix comes from the marginal of the original mixed-basis circuit, with all 334 logical effects of each fault retained. Belief propagation uses 15 min-sum iterations with scale 0.75, followed by localized statistics decoding of order zero. Every predicted fault vector is checked against the supplied syndrome. The logical labels and individual terminal measurements of a shot are used only for scoring and independently cross-check each other.

Each cell is split into two fixed, independently seeded banks. All 732 physical blocks are scored, including every flagged block. The primary comparison is lag 10 versus lag 6 within each basis and noise level. The six two-sided Fisher tests receive one Holm adjustment. The middle lag is descriptive. Each entry below is a full-block failure count. Within a row the three columns have the same shot count, with independent physical records.

| Physical noise | Memory | Shots per lag | Lag 6 | Lag 8 | Lag 10 | Holm-adjusted $p$ for lag 10 vs 6 |
|---:|:---:|---:|---:|---:|---:|---:|
| 0.1% | X | 64 | 3 | 4 | 8 | 1 |
| 0.1% | Z | 64 | 2 | 7 | 9 | 0.325 |
| 0.2% | X | 48 | 47 | 48 | 48 | 1 |
| 0.2% | Z | 48 | 45 | 48 | 48 | 1 |
| 0.8% | X | 10 | 10 | 10 | 10 | 1 |
| 0.8% | Z | 10 | 10 | 10 | 10 | 1 |

At 0.1% the combined X and Z counts were 5/128, 11/128 and 17/128 for lags 6, 8 and 10. None of the six prespecified lag-10 versus lag-6 differences reached family-level significance after Holm correction. At 0.8% the design allocates ten blocks per basis and lag. These measurements cannot establish the threshold milestone. The exact monotonicity argument concerns optimal decoding under the stated model and follows independently of the finite sample and the chosen decoder. The width and clock bounds concern the private local-certificate architecture. The asymptotic distance milestone remains open for this submission.

## Reproduce

Use Python 3.10 or later for the stored check. From this artifact directory in the upstream checkout, run the following command. It verifies the file hashes, the registered native matrix, the exact width and repeated-round certificates, the full transfer on native and control sizes, and the finite results from the saved shot records. A standalone copy can locate the verifier with `--repo /path/to/unsolved-science`.

```sh
python3 replay.py --stored
```

The following commands use Python 3.12 and the pinned numerical libraries to repeat the sampling. A Mac with Python 3.12 can use the same commands. A C++20 compiler is needed for the optional independent static distance search. CPU architecture, library versions and sampler call sizes can affect the seeded Stim streams.

```sh
python3.12 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
python replay.py --workers 2
```

Use the separate controls below for the ideal measurement instrument, repeated-round transfer and full noise channel. The measurement-instrument test entangles one reference with each data qubit and checks both bases of the complete logical space. The references are verification equipment external to the quoted hardware budget. The deliberate omitted-reset and dropped-CNOT examples are included in these replays.

```sh
out=$(mktemp -d)
python validate_recycled.py --output "$out/instrument.json"
python pipeline_stim.py --output "$out/pipeline.json"
python pipeline_flow.py --output "$out/flows.json"
```

`CHANNEL.md` gives the command for all full-noise channel comparisons. `WIDTH.md`, `PIPELINE.md` and `INSTRUMENT.md` give the proof assumptions and scope. `noise_design.json` and `width_observations.json` hold the fixed design, seed banks, stream fingerprints and per-shot wrong-bit counts. `noise_results.json` includes interval estimates and all prespecified comparisons.
