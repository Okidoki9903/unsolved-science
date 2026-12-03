# Four-round decoding of two-flag quantum LDPC memories

On paired physical shots at 0.05% noise, a decoder using the time of each syndrome and flag produced 14 full-block failures. The terminal-plus-flags baseline produced 108 failures on the same 384 blocks. At 0.1% the counts were 208 and 383. At 0.2% and 0.8% both methods failed all 384 blocks at each noise level. Each total spans three code sizes and both memory bases. The tables below give the individual comparisons.

## Codes and physical experiment

The codes are five-block CSS codes over $(C_{11}\rtimes C_5)\times C_T$. The $C_5$ generator acts by multiplication by 3. The two pairs of generators share base indices $(11,24)$ and have central voltages $(-1,-1)$ on the left and $(-5,-3)$ on the right. Periods 5, 6 and 10 are quotients of a common integer-layer construction. A direct cover between periods requires divisibility. The period-ten parity checks, their order and the physical two-flag circuit match the earlier submissions. [Static period-ten code](https://github.com/Okidoki9903/unsolved-science/pull/3875) · [Flagged memory and terminal decoder](https://github.com/Okidoki9903/unsolved-science/pull/3897)

| Period | Data qubits $n$ | Encoded qubits $k$ | Rate | Rank of each check matrix | Exact $d_X,d_Z$ | Official distance upper bound |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 1,375 | 279 | 20.29% | 548 | 5, 5 | 5 |
| 6 | 1,650 | 334 | 20.24% | 658 | 8, 8 | 12 |
| 10 | 2,750 | 554 | 20.15% | 1,098 | 10, 10 | 10 |

The unmodified PHYS-0001 verifier returned zero commutation violations and maximum generator weight six on each dense binary input. Its three distance reports are sampled upper bounds. The independent exhaustive search in `verify_matched_sizes.py` branches on a violated check that every remaining completion must intersect. Central translation puts the least occupied block/base site's layer at zero. A minimum nontrivial logical has no proper closed subset, since removing a stabilizer subset would leave a smaller logical. Each reported lower bound is paired with a checked nontrivial logical witness. The native reports and search receipts are in `matched_controls_final.json`.

Each shot prepares all data in one basis, measures four rounds of X and Z checks, and reads every data qubit in its prepared basis. Checks of each type run in parallel, with ten CNOT layers per type, X first. The two flag ancillas and syndrome meter per active check are reset and reused between types. The circuit applies a two-qubit depolarizing channel of strength $p$ after each CNOT, a one-qubit depolarizing channel at each modeled idle, a preparation flip with probability $p$, and a measurement flip with probability $p$. Both decoders see the same gates and noise. This is the two-flag weight-six schedule used in the previous circuit study. [Flag construction](https://quantum-journal.org/papers/q-2018-02-08-53/)

## What the decoder can observe

With $c=2n/5$ checks per type, the decoder gets $5c$ bits from the matching syndrome history, including both boundaries, and $8c$ bits from the two flags on each spreading check in each round. The terminal detector uses only a stabilizer parity of the final readout. Individual final data bits and all logical labels are reserved for scoring. Other-basis syndrome results and the remaining flag type are integrated out. The model is exact for this selected single-basis marginal of the stated Pauli channel.

A separate calibration circuit tracks the error component of interest on every final data wire. For X memory its CNOT network is conjugated by global Hadamards. In the resulting classical bit-transfer circuit the same physical fault produces a selected detector signature $s$ and a physical data error $f$. Stim computes the detector error model without approximate disjoint-error or graphlike decomposition. Equal signatures with stabilizer-equivalent data errors are aggregated by odd parity, with probability $(1-\prod_j(1-2q_j))/2$. A silent column is dropped only after checking that its data component belongs to the stabilizer rowspace. The resulting matrices map an inferred fault vector to selected detectors and a predicted terminal data frame.

An independent backward circuit calculation obtains the same event probabilities directly from the physical locations. For a two-wire depolarizing gate the selected-component patterns 10, 01 and 11 each have probability $4p/15$. The same law can be represented by independent parity toggles on these three patterns with per-toggle probability $(1-\sqrt{1-16p/15})/2$. An idle flips the component with probability $2p/3$. At $p=0.001$, the forward and backward enumerations matched all 7,865 unquotiented signatures per basis at period 1 and all 78,650 per basis at period 10. The maximum event-probability discrepancy was below $1.25\times10^{-15}$. [Stim](https://quantum-journal.org/papers/q-2021-07-06-497/)

A third check uses the original mixed-basis physical circuit. At period 1, both bases matched on all 167 independent terminal quotient parities and all 1,430 selected detectors. At the three study sizes, $p=0.008$, both bases matched on every selected detector and 24 terminal quotient parities, with zero missing or extra events and maximum probability discrepancy below $7\times10^{-17}$. The larger direct checks cover a projection of the terminal quotient. The full-wire comparisons and the direct physical checks are in `true_signature_receipt.json` and `quotient_checks.json`.

## Paired methods and scoring

- **Terminal** uses the XOR of the five matching syndrome blocks and runs min-sum belief propagation with order-zero ordered statistics decoding (OSD).
- **Terminal plus flags** adds the earlier decoder's local first-order flag corrections and uses the same final syndrome solver. It is the baseline for the main comparison.
- **Physical BP with fallback** uses min-sum belief propagation on the calibrated physical fault columns, with 15 iterations and a scaling factor of 0.75. If its prediction leaves detectors unexplained, it applies the terminal-plus-flags solver to the *remaining* flag and syndrome record and composes the two data corrections. This fallback is part of the decoder and was used on 1,525 of the 1,536 shots. Every output matches the measured terminal syndrome.
- **Physical BP with localized statistics decoding (LSD)** uses the same fault columns and priors, followed by order-zero LSD when needed. Its final fault list is checked against every selected detector. This more expensive comparison uses fixed prefixes of the same shot banks. [Localized statistics decoding](https://www.nature.com/articles/s41467-025-63214-7)

The data are sampled from the original noisy mixed-basis circuit. For a syndrome-closed residual, an X-memory shot succeeds exactly when its corrected final bitvector belongs to the rowspace of $H_Z$. A Z-memory shot uses the rowspace of $H_X$. The scorer compares this rowspace-membership test with a complete independent $k$-bit logical readout on every evaluated prediction. At the three study sizes an explicit Stim observable test also agreed on 37,344 noisy bits at 0.8% and 37,344 ideal bits. Examples include injected nontrivial logicals and stabilizers. A full-block failure means that at least one encoded bit was wrong. Individual numbers of wrong bits depend on the chosen logical basis.

## Full-block failures on identical physical shots

The fixed grid used two distinct 32-shot seed banks per size, basis and probability. The primary and both terminal decoders processed all 1,536 shots, with no postselection. Each cell below gives **terminal plus flags / physical BP with fallback**, out of 64. The decimal noise parameter $p=0.008$ corresponds to 0.8%.

| Data qubits | Memory | 0.05% | 0.1% | 0.2% | 0.8% |
|---:|:---:|---:|---:|---:|---:|
| 1,375 | X | 17 / 2 | 63 / 32 | 64 / 64 | 64 / 64 |
| 1,375 | Z | 18 / 7 | 64 / 33 | 64 / 64 | 64 / 64 |
| 1,650 | X | 18 / 1 | 64 / 27 | 64 / 64 | 64 / 64 |
| 1,650 | Z | 17 / 0 | 64 / 36 | 64 / 64 | 64 / 64 |
| 2,750 | X | 23 / 1 | 64 / 39 | 64 / 64 | 64 / 64 |
| 2,750 | Z | 15 / 3 | 64 / 41 | 64 / 64 | 64 / 64 |

At 0.1%, the paired full-history comparison has fewer failures in all six strata after Holm correction for the complete set of 24 primary comparisons. At 0.05%, four of six pass this test. For the 2,750-qubit X memory at 0.05%, 23 baseline failures became successes and one baseline success became a failure. For Z memory, the respective numbers were 14 and two. The raw matched 2 by 2 tables, pointwise 95% Wilson intervals, exact two-sided McNemar tests, Holm-adjusted primary test values and both seed banks are available in `summary.json` and `measured.json`.

The LSD prefixes use 24, 24, 12 and 4 shots per size and basis in ascending noise order. In the following table each cell gives **terminal plus flags / physical BP with LSD** on the very same prefix. At 0.8% the LSD comparison contains only four shots per stratum.

| Data qubits | Memory | 0.05% (24) | 0.1% (24) | 0.2% (12) | 0.8% (4) |
|---:|:---:|---:|---:|---:|---:|
| 1,375 | X | 7 / 0 | 24 / 6 | 12 / 12 | 4 / 4 |
| 1,375 | Z | 7 / 1 | 24 / 8 | 12 / 12 | 4 / 4 |
| 1,650 | X | 6 / 0 | 24 / 5 | 12 / 12 | 4 / 4 |
| 1,650 | Z | 9 / 0 | 24 / 9 | 12 / 12 | 4 / 4 |
| 2,750 | X | 8 / 0 | 24 / 5 | 12 / 12 | 4 / 4 |
| 2,750 | Z | 8 / 1 | 24 / 5 | 12 / 12 | 4 / 4 |

At both higher noise levels every tested primary block failed. A schedule with four rounds, three finite codes, and a block endpoint that covers a different number of encoded qubits at each size cannot certify a family threshold. No crossing, asymptotic lower bound on distance, or threshold bound is claimed here. This cyclic construction already has a family-specific bounded-distance obstruction. [Cyclic-tower analysis](https://github.com/Okidoki9903/unsolved-science/pull/3894)

## Secondary decoder checks

A sequential approximation on the period-ten code conditions one noisy syndrome step on its next difference, with one terminal closure. At 0.05%, terminal-plus-flags versus sequential decoding gave 74 versus 56 X-memory failures and 66 versus 53 Z-memory failures in 256 shots per basis. At 0.1%, the counts were 256 versus 242 and 256 versus 240. Every block failed at 0.2% and 0.8%. The 2,048-shot companion includes previous baseline seeds for replication and additional seeds. `history_replay.py` rebuilds its paired results and validates its recorded hashes.

A second approximation computes the two-flag posterior of each spreading gadget and uses the resulting soft error probabilities in a smaller decoding graph. On its 32-shot held-out period-ten comparisons at 0.1%, failures fell from 22 to 9 in Z memory and 29 to 23 in X memory when the decoder included the flags. The period-one X-memory comparison at 0.05% worsened from 4 failures to 6 out of 32. At 0.8% both compact decoders failed all 272 sampled blocks. `soft_results.json` contains the full 1,072-shot pilot, including its separate 0.01% control. These two companion studies have their own paired baselines and seed banks. Some banks reuse seeds from other comparisons, so their sample counts should be interpreted separately.

## Local replay

From this artifact directory in a checkout of the project, the first command checks the recorded shot outcomes, recomputes the statistics, verifies the bundled file hashes and passes the dense period-ten matrices to the registered verifier. It needs only Python 3.10 or newer.

```sh
python3 replay.py --stored
```

For fresh physical simulation, use Python 3.12 and install the pinned scientific packages. The finite-distance search also uses a C++20 compiler available as `c++`. The replay writes fresh results under the working directory. A Mac with the Xcode command-line tools can use the same commands.

```sh
python3.12 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python replay.py --workers 2
```

To rerun the two secondary experiments, run `python history_replay.py` and `python soft_flags.py --low-control --out soft_replayed.json`. To regenerate any of the three dense native matrices and both sector certificates, run `python verify_matched_sizes.py --repo /path/to/unsolved-science --emit-directory native`. At the checkout root, `python tools/unsolved.py verify PHYS-0001 /path/to/native/T10/solution.json` runs the registered verifier directly. The checked revision was `3924a870f2e90afc335a10e943d37cfaca94fcdc`. Stim's seeded physical streams can differ across versions, CPU instruction sets and sampling call patterns. The artifact provides seed-bank input digests and shot-level outcomes so that the recorded result and a fresh simulation can both be examined. [Stim seeding documentation](https://github.com/quantumlib/Stim/blob/main/doc/developer_documentation.md)
