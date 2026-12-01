# Mirror36 distance, syndrome schedule, and BB72 comparison

The published mixed-Pauli Mirror36 code encodes six logical qubits in 36 data qubits, with weight-six checks and **exact code distance six**. It meets the 15% rate and weight-six limits. The shortest schedule for the tested check decomposition uses seven entangling layers and has **exact circuit distance four**. BB72 has circuit distance six under the matched encoded-boundary protocol. The small decoder trial favored BB72 in both measurement bases, with wide intervals. [Mirror-code paper](https://arxiv.org/abs/2610.17612) · [Challenge entry](https://github.com/unitaryfoundation/qldpc-challenge/blob/7e5e4f6019bdcd7effbbdc308878964eb8819371/notes/36-6-6-m.md) · [BB72](https://arxiv.org/abs/2308.07915)

## Code distance and equivalence

The challenge presents the code on a \(6\times6\) torus with flattened indices \(A=[0,1,20]\) and \(B=[1,11,12]\). The paper uses \(A=[8,27,28]\) and \(B=[16,19,25]\). The site permutation \((x,y)\mapsto(x,5x+y)\) takes every challenge check to the corresponding paper check at \((x+2,5x+y+3)\), modulo six. Both representations have stabilizer rank 30. An exact Pauli meet-in-the-middle test finds no logical operator of weight at most five, and the challenge presentation has the weight-six logical `+XXXX_______________X___X____________`. The search includes X, Y and Z faults and removes the stabilizer row space. This is a verification of the published construction.

## Schedule depth and circuit distance

The compiler uses one ancilla per check and one controlled-X or controlled-Z interaction for each Pauli factor. A layer can touch each ancilla and data qubit at most once. Each differently ordered pair of anticommuting Pauli factors on a common data qubit adds a controlled phase between the two corresponding ancillas. A correct schedule needs an even number of those inversions for each ancilla pair. The compiler fixes any single-ancilla phase introduced by ordering X and Z on the same data qubit.

An exhaustive test rules out all 720 uniform six-layer orderings. A constraint solver and a separate Boolean/XOR encoding also rule out six layers when individual sites can use different orders. Both find seven-layer schedules, and Stim verifies deterministic noiseless syndrome and logical readouts for the archived schedule. These depth claims concern the fixed gate decomposition and ancilla assignment.

For six syndrome rounds using seven layers per round, the exact full detector-model search gives distance four in both memory bases. The four-fault witnesses replay in Stim. The same distance was found for eight further schedules, including schedules of depths eight, nine and ten. A separate depth-seven search timed out before finding a schedule. The results establish the distances of the tested schedules. An improved schedule or different check circuit remains possible. [Exact distance solver](https://github.com/Fanerst/tropidist/tree/b03ec2d4077f89f97b5c2c16ce5ce17c2c58)

The same full search certifies the BB72 lower bound of six in each basis. The 150-second runs timed out before finding upper witnesses. The bundle supplies different exact upper witnesses using six individual data faults immediately before final readout. The faults are a weight-six logical Pauli, trigger no detector, and flip at least one measured logical observable in Stim. Together these give exact BB72 circuit distance six for each basis in this protocol.

## Matched decoder trial

Two independent Mirror36 blocks supply 12 logical qubits in the same 72 data and 72 ancilla qubits as one BB72 block. Both use six rounds, the same seven-layer clock, the same circuit-level Pauli noise rates, and BP+OSD with parallel minimum-sum BP, 50 iterations and order-seven combination sweep. The encoded initial state and the final ideal Pauli measurements are noiseless in both cases. These boundaries support both mixed-Pauli and CSS checks. They differ from the product-state memory boundaries in the earlier crossover experiment. [Earlier crossover](PHYS-0001-equal-capacity-crossover.md)

At physical error probability 0.6%, the 100-shot trial per block and basis gave the following. The Mirror36 equal-capacity estimate is \(1-(1-\widehat q)^2\), where \(\widehat q\) is its measured single-block failure rate. The intervals propagate simultaneous exact binomial bounds for each pair of rates and have at least 95% coverage per basis.

| Memory basis | BB72 failures | Mirror36 failures per block | Equal-capacity Mirror36 estimate | Mirror36 minus BB72, 95% interval |
| --- | ---: | ---: | ---: | ---: |
| X | 64/100 | 55/100 | 79.75% | +15.75 points [−6.65, +36.25] |
| Z | 68/100 | 52/100 | 76.96% | +8.96 points [−13.61, +30.12] |

This trial tests one noise level and leaves the rate difference unresolved. The exact distances distinguish the tested circuits even at this small sample size.

## Reproduction

Use Python 3.12 and install `requirements.txt`. Run the following from the extracted archive. The simulation takes several minutes on a desktop CPU and seeded shot output can depend on the local Stim build.

```sh
python exact_mirror.py published.json exact-replay.json
cmp exact-results.json exact-replay.json
python find_schedule.py uniform-replay.json
python solve_schedule.py 6 7 --seconds 60 --output compiler-replay.json
python crosscheck_schedule.py 6 7 --seconds 60 --compiled compiled-layers.json
python benchmark_encoded.py compiled-layers.json --output-directory . --shots 0
python bb72_upper_bound.py . > bb72-upper-replay.json
cmp bb72-upper-bound.json bb72-upper-replay.json
python benchmark_encoded.py compiled-layers.json --output-directory . \
  --p .006 --shots 100 --seed 703992 --workers 4 > smoke-replay.jsonl
```

For the full circuit-distance check, clone Tropidist and check out `b03ec2d4077f89f97b5c2c16ce5ce17c2c58`. Add that checkout to `PYTHONPATH` and run `python -m cdist Mirror36-X-encoded.stim --time-limit 55 --out mirror-x-replay.json`. Repeat for `Mirror36-Z-encoded.stim`, `BB72-X-encoded.stim`, and `BB72-Z-encoded.stim`. The archived BB72 lower-bound runs used `--threads 2 --time-limit 150`. Independently rerun the six-fault BB72 witness script above. The recorded results include solver timings and can vary in those fields.
