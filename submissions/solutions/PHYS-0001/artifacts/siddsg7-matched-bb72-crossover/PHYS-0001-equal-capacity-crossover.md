# Equal-capacity crossover against BB72

Three independent blocks of the weight-five `[[24,4,4]]` code beat a single `[[72,12,6]]` BB72 block in two fresh simulations at **0.9% circuit-level physical error**. Both configurations protect 12 logical qubits using 72 data qubits and 72 check ancillas. In the replication, three blocks reduced failure from **77.20% to 70.02%**, a difference of **7.18 percentage points** with an approximate 95% interval of **6.22–8.15 points**. BB72 had fewer failures at every tested point at or below 0.7%. The absolute failure rates around and above the crossover remain high. [BB72 paper](https://arxiv.org/abs/2308.07915)

## Matched decoding

Both sides used six syndrome rounds, the same per-location circuit-level depolarizing noise, ideal data initialization and readout, and minimum-sum BP+OSD-CS with 50 BP iterations and OSD order 7. Every code, basis, rate, and run used 12,000 shots. A trial fails when any logical observable of the measured basis is decoded incorrectly. For the smaller code, the probability of failure over three independent blocks is computed separately for each basis as `1 - (1-q)^3`, where `q` is the measured failure probability of a single block. Both sides average the X and Z results. Each reported interval uses the 2.5th and 97.5th percentiles of 50,000 binomial bootstrap draws for the difference. The intervals are pointwise. The three interior rates in the replication were chosen to explore the crossover after the first run. [Published BB72 syndrome circuit](https://github.com/sbravyi/BivariateBicycleCodes/blob/fa77e3333d3ec44c79d8f914dd24c040d1da471b/decoder_setup.py)

| Run | Physical error | BB72 failure | Three blocks failure | Three blocks minus BB72, pp [95% interval] |
|---|---:|---:|---:|---:|
| First | 0.30% | 1.99% | 8.74% | +6.76 [6.13, 7.40] |
| First | 0.60% | 30.46% | 37.41% | +6.95 [5.81, 8.07] |
| First | 0.90% | 77.17% | 69.55% | −7.63 [−8.60, −6.66] |
| Replication | 0.70% | 46.84% | 49.45% | +2.61 [1.43, 3.76] |
| Replication | 0.75% | 55.46% | 54.15% | −1.31 [−2.45, −0.19] |
| Replication | 0.80% | 63.99% | 58.86% | −5.13 [−6.24, −4.03] |
| Replication | 0.90% | 77.20% | 70.02% | −7.18 [−8.15, −6.22] |

## Circuit distance and schedule selection

The small code has a 16.67% encoding rate and maximum check weight five. It was previously shown distinct from two published weight-five `[[24,4,4]]` controls by invariants under qubit permutation and single-qubit Clifford transformations. The exhaustive schedule search checked all valid reorderings of its five CNOT layers and all valid single alternating-cycle swaps of those reorderings. Across the 148 schedules, 108 had circuit distance 3 and 40 had circuit distance 4 in both bases. Every retained schedule implements the same syndrome-extraction map without double-booking a qubit.

The best schedule under the frozen exact-distance and fault-signature criterion had **507** minimum-size undetected logical signature sets per basis. The original had **703**. These are sets of distinct detector/logical signatures at weight four, and repeats of the same signature across physical fault locations contribute once. The full unseparated detector model gives exact six-round circuit distance **4** in each basis for the original and optimized schedules, and **6** for BB72. The archived records include Stim witness replay and an independent weight-four search for the small circuit. [Tropidist exact distance method](https://arxiv.org/abs/2611.08247)

At 0.9% in the first run, the original schedule gave 70.81% three-block failure, compared with 69.55% after optimization. The crossover already occurs with the original schedule. This experiment measures a six-round memory at fixed block size with a specified decoder. A family-size threshold or a benefit in the low-failure regime remains unestablished.

## Reproduction

Install the pinned requirements with Python 3.12. The following commands replay the schedule enumeration, exact small-circuit audit, analysis of the archived decoder shots, and the two sets of simulations. Run from the extracted archive directory.

```sh
python schedule_search.py candidate_circuit.jsonl schedules_replay.json --selected selected_replay.jsonl
python fault_audit.py candidate_X.stim candidate_Z.stim selected_X.stim selected_Z.stim --output exact_replay.json
python comparisons.py confirmation.jsonl replication.jsonl --output comparisons_replay.json
python benchmark.py confirm_cases.jsonl --p .003 .006 .009 --shots 12000 --seed 27122931 --workers 5 > confirmation_replay.jsonl
python benchmark.py replicate_cases.jsonl --p .007 .0075 .008 .009 --shots 12000 --seed 28122971 --workers 5 > replication_replay.jsonl
```

For the exact BB72 distance, run `python -m cdist /path/to/bb72_X.stim --time-limit 55 --out bb72_X.json` from Tropidist commit `b03ec2d4077f287f89f97b5c2c16ce5ce17c2c58` and repeat for the Z basis. The supplied circuit files specify one noise value at which the possible fault signatures are representative of the positive-rate scan. [Pinned Tropidist source](https://github.com/Fanerst/tropidist/tree/b03ec2d4077f287f89f97b5c2c16ce5ce17c2c58)
