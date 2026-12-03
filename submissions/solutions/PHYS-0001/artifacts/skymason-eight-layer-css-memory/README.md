# PHYS-0001: 8- versus 10-layer finite-circuit simulation

Four rounds at per-location physical noise p=0.0015, using the circuits and noise bookkeeping of the published ten-layer baseline (PR #4033, pinned in fetch_baseline.sh). The candidate keeps the exact order of all data gates and uses one private flag per check meter. Conditions use separately calibrated decoder models, the same belief-propagation and three-complementary-detector conditioning schemes, and a circuit-specific terminal fallback based on the same flag-local heuristic. Terminal data enters only scoring. Failure means at least one wrong encoded bit. Seeds are distinct between designs, so comparisons are independent, not paired by shot. Each cell uses two fresh independent 160-shot banks; results are stratified by code size and memory basis.

Primary result with three-detector conditioning: 67/1280 at eight layers versus 201/1280 at ten layers. Stratified parametric bootstrap interval for eight-minus-ten: -12.8125 to -8.125 percentage points (95%). The marginal decoder yielded 140/1280 and 414/1280.

Control on the 1,375-qubit code: the compact and artificially padded one-flag schedules differ only by two global idle-only ticks in each round. Compact 48/640, padded 105/640, original two-flag 127/640. Compact minus padded: -8.91 points (95% interval -12.50 to -5.47). Padded minus original: -3.44 points (95% interval -7.66 to +0.78). Numeric code 12 means padded one-flag, not 12 CNOT layers; it has 8 CNOT layers, 2 idle-only layers, and prep/readout. This comparison is finite and simulation-only; it does not claim a threshold, a result at 0.8%, or universality across decoders or devices.

## Reproduce

Use Python 3.12 and either a compatible fresh environment or requirements-replay.txt.

    bash fetch_baseline.sh
    python prepare_short.py
    python setup_pad.py
    python compare.py --shots 4 --smoke
    python compare.py --shots 160 --banks 2 --workers 4
    python compare_padded.py --shots 160 --banks 2 --workers 2
    python summarize_compare.py

The archive contains the original reported per-shot logical weights, resource counts, seeds, hashes and version records for the 20 noisy simulation banks. Only pinned public inputs are fetched by the helper. None of the outputs are sent anywhere by these commands.

## Registered matrix checks

The attached T5/T6 verifier reports confirm exact GF(2) commutation, check weight six and ranks (548,548) and (658,658). The respective encoding rates are 279/1375 (20.29%) and 334/1650 (20.24%). Distance is reported as upper-bound-only by the machine verifier for these sizes; no exact distance or scaling claim is made here. The registered matrix checker does not make this a threshold milestone.

## Higher-noise direction-finding sweep

This follow-up holds the two code sizes, each circuit, four rounds, score, and decoder policy fixed. It uses independent fresh samples at 0.25%, 0.30%, 0.35%, 0.40%, 0.60%, and 0.80%; 96 shots per size, basis, circuit and noise point. The 0.30% and 0.35% points were added after inspecting the first grid and are exploratory. There are 384 shots per circuit at each noise point. The 0.15% experiment above is separate.

| Physical noise | Eight-layer full-register failures | Ten-layer full-register failures |
|---|---:|---:|
| 0.25% | 151/384 | 339/384 |
| 0.30% | 273/384 | 379/384 |
| 0.35% | 358/384 | 384/384 |
| 0.40% | 382/384 | 384/384 |
| 0.60% | 384/384 | 384/384 |
| 0.80% | 384/384 | 384/384 |

At 0.80% the two mean wrong-bit fractions are 49.901% and 49.944% in the selected encoded basis, respectively. These are finite results for the two circuits and the tested decoder, not an information-theoretic ceiling or an estimate of asymptotic threshold. In particular, the two code sizes are drawn from the same fixed-voltage route and this sweep does not establish growing distance.

After preparing the pinned inputs and candidate as above, a reviewer can run a frozen-data audit without simulation, or simulate into new per-cell files and summarize:

    python audit_sweep.py
    python sweep.py --p .0025 .003 .0035 .004 .006 .008 --shots 96 --workers 4
    python audit_sweep.py --collect

The archive retains every trial's full-register error weight as well as size-, basis- and circuit-specific configuration and calibration details.
