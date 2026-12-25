# Decoding a four-round weight-six CSS memory with opposite-sector detector information

At a circuit depolarizing probability of 0.15%, conditioning the decoder on up to three additional measured detector bits per fault class reduced complete-register failures from 416 to 231 on 1,280 paired blocks. The result held in each memory basis of both finite codes. On an independently seeded replication of the 1,375-qubit experiment, failures fell from 172 to 101 on 512 paired blocks. At the target error probability of 0.8%, all 128 blocks in the three-herald study failed with every decoder.

## Samples and controls

Each shot prepares a physical X or Z memory, performs four rounds of the same ten-layer private two-flag extraction, and measures every data qubit. Each CNOT is followed by two-qubit depolarizing noise, every modeled idle by one-qubit depolarizing noise, and preparations and measurements have their respective independent bit-flip errors. The probability is per location. A shot fails when the correction leaves at least one of the encoded bits wrong. Scoring uses all 279 or 334 logical bits and independently tests the residual against the stabilizer row space.

Every decoder in a row receives the same physical shot. The marginal decoder uses the matching syndrome history and the flags from spreading checks. The additional detector bits come from the complementary sector. Inputs include terminal stabilizer parities. Individual terminal data measurements and true logical labels enter only the scorer. The wrong-shot control supplies the entire complementary record from the next shot of the same fixed bank, with cyclic wraparound. It preserves each bank's complementary detector distribution and its within-shot correlations.

| Data qubits | Encoded qubits | Basis | Shots at 0.15% | Published marginal decoder | One additional detector | Up to three | Three from another shot | Improved / worsened vs. marginal | Holm-adjusted paired p |
|---:|---:|:---:|---:|---:|---:|---:|---:|:---:|---:|
| 1,375 | 279 | X | 320 | 107 | 88 | 58 | 130 | 69 / 20 | 7.11 × 10⁻⁷ |
| 1,375 | 279 | Z | 320 | 112 | 84 | 65 | 124 | 65 / 18 | 7.11 × 10⁻⁷ |
| 1,650 | 334 | X | 320 | 89 | 63 | 48 | 126 | 57 / 16 | 3.05 × 10⁻⁶ |
| 1,650 | 334 | Z | 320 | 108 | 86 | 60 | 135 | 77 / 29 | 3.45 × 10⁻⁶ |

The registered matrix checker found zero commutation violations and maximum generator weight six on both codes. Their encoding rates are 20.29% and 20.24%. Each four-round circuit previously had an independently checked gate calendar and detector calibration. This study uses the same physical circuits and the same marginal decoder, including the residual terminal correction. The circuits and code family came from the two prior finite studies. [Finite decoding](https://github.com/Okidoki9903/unsolved-science/pull/3916) · [Ten-layer circuit](https://github.com/Okidoki9903/unsolved-science/pull/3925)

The first pilot compared one additional detector per column to the marginal baseline on two independent banks per cell. At 0.15%, failures fell from 156 to 137 out of 512, and the wrong-shot control failed 198 times. None of the four pilot comparisons reached the Holm-adjusted 0.05 level. The three-herald design used two new banks per cell. Its four paired two-sided exact McNemar tests at 0.15% form one Holm family. The 0.8% experiment used 32 blocks per size and basis. Both the pilot and three-herald experiments failed every one of their separate 128 blocks at 0.8%. Exact per-arm binomial intervals, discordant pairs, raw p-values and per-bank outcomes are supplied in the JSON files. A combined count across codes and bases is descriptive.

## Independent replication

The replication started after observing the primary period-five result. It locked the decoder source hashes and both existing designs before sampling two fresh 128-shot banks per basis. The two replication tests form their own Holm family. Both bases and all registered banks are included.

| Basis | Shots at 0.15% | Marginal | One additional detector | Up to three | Three from another shot | Improved / worsened vs. marginal | Holm-adjusted paired p |
|:---:|---:|---:|---:|---:|---:|:---:|---:|
| X | 256 | 87 | 65 | 51 | 111 | 55 / 19 | 6.75 × 10⁻⁵ |
| Z | 256 | 85 | 67 | 50 | 109 | 56 / 21 | 8.22 × 10⁻⁵ |

## How the priors are calculated

The literal mixed-basis Stim detector model supplies independent parity-error directions. Each model direction toggles a set of detector bits with probability $q_e$. Projecting each direction to the original decoder's detector set assigns it to a marginal fault column $j$, or to the empty set. The studies explicitly check unique nonempty projected column signatures. The parity of all directions in class $j$ is a binary fault variable $F_j$. Direct projection reproduces every native marginal prior.

For each $F_j$, rank complementary detectors by the single-bit variance reduction $P(H=0)P(H=1)[P(F_j=1\mid H=1)-P(F_j=1\mid H=0)]^2$. Keep up to three with nonzero shared fault contributions. The circuit model selects them before the physical shots. For that group, each elementary direction toggles a four-bit mask comprising $F_j$ and its three observed herald bits. Directions with the same mask $v$ combine to a single Bernoulli parity toggle with probability $[1-\prod_{e: v_e=v}(1-2q_e)]/2$, where the product is over all directions with that mask. XOR-convolving the resulting 15 possible nonzero masks yields the full local joint law. Evaluating this table at the observed complementary pattern gives the input prior for column $j$. Columns with fewer relevant detectors use their smaller tables.

Local conditional probabilities are exact for the supplied Stim channel. The updated column priors can be statistically dependent. The decoder uses the original marginal belief-propagation graph as an approximation to the joint decoding problem. All arms use 15 parallel min-sum iterations at scale 0.75 and the same residual terminal fallback. Published correlated quantum-LDPC decoders also exploit cross-sector information. The finite result reported here is the opposite-sector conditional-prior comparison on these private-flag circuits. [Correlated circuit-level decoding](https://arxiv.org/abs/2510.14060) · [Stim](https://quantum-journal.org/papers/q-2021-07-06-497/)

On the 275-qubit implementation controls, a direct mixed-basis Stim calculation checked every logical action of 45,260 X-memory and 44,490 Z-memory directions. Independent direct conditioning evaluated 364 positive-probability herald patterns across 58 sampled columns in the two bases. The largest probability disagreement was below $6\times 10^{-16}$. A separate enumeration checks the two-variable formula against every outcome of six elementary parity flips. The native decoder independently reproduced the baseline's small-control logical error counts and sample hashes.

These are finite, four-round results. This fixed-voltage family has a separate full-register obstruction under independent terminal readout errors. An asymptotic threshold or square-root distance theorem requires additional evidence and a suitable family. [Fixed-voltage obstruction](https://github.com/Okidoki9903/unsolved-science/pull/3999)

## Reproduce

From the extracted directory, run the following command with Python 3.10 or later. It checks each manifest hash and recomputes all empirical block counts and paired tests for 2,560 distinct physical blocks across 36 physical seed banks. The two smoke banks are outside that total.

```sh
python3 replay.py
```

For fresh physical sampling, use an environment with Python 3.12 and the pinned versions. This regenerates all 18 cells in a temporary directory and repeats the independent controls. The archived environment used Python 3.12.16. Stim bit streams may differ on a different CPU or version, even with identical seeds and bank sizes.

```sh
python3.12 -m venv .venv
source .venv/bin/activate
python -m pip install -r source/requirements.txt
python replay.py --fresh --workers 2
```

With a checkout of the Unsolved Science project, the following command re-emits the original dense binary matrices, runs the registered parity-check verifier and the official CLI, and compares their results to the included record.

```sh
python3 replay.py --repo /path/to/unsolved-science
```

The three design files give the seed offsets, physical sampling sizes, hypotheses and test families. The eight files in `source/` that supply computation, calendar and dependency pins match the corresponding Git blobs on the original public PR commit `ea2bc86ae44a95e5687cf09da5a007182a7824fc`. The project verifier checkout used commit `35e2bd18ee96d18121ed6dbf0ebf54ab15b26f20`. The checksum of the actual verifier script is in `native_reports.json`. The source directory includes the upstream code and data licenses. [Pinned native source](https://github.com/SkyMason/unsolved-science/tree/ea2bc86ae44a95e5687cf09da5a007182a7824fc/submissions/solutions/PHYS-0001/artifacts/skymason-ten-layer-two-flag-extraction) · [Registered verifier](https://github.com/Okidoki9903/unsolved-science/blob/35e2bd18ee96d18121ed6dbf0ebf54ab15b26f20/verifiers/phys-0001-qldpc/verify.py)
