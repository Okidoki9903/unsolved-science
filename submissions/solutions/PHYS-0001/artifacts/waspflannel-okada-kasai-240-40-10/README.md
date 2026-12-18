# Exact [[240, 40, 10]] weight-6 CSS code (PHYS-0001 reduction)

## Statement

This write-up records a single finite CSS quantum LDPC code with parameters `[[240, 40, 10]]`. Every X and Z check has weight 6, every qubit has combined X+Z degree 5, and the encoding rate is `k/n = 40/240 = 1/6`, which meets the PHYS-0001 machine targets of check weight `<= 6` and rate `>= 0.15`. The claim is only about this one code and its exact distance. It is not a solution of PHYS-0001, not a PHYS-0001.M1 bivariate-bicycle milestone, not a beat of the pinned Bravyi et al. `[[144, 12, 12]]` finite-size frontier, and it does not prove a circuit-level threshold or distance scaling `d = Omega(sqrt(n))`.

## Method / construction

The matrices come from an overlap re-pairing search on an Okada–Kasai pair-partition (circulant permutation) base matrix at lift 20, saved as Qualia artifact `repair-20-repair-488`. In a pair-partition code, each occupied base position is replaced by a circulant permutation matrix, and paired exponent-difference equations on overlapping X/Z supports enforce `H_X H_Z^T = 0` over GF(2). The construction family is described by Okada and Kasai, [arXiv:2607.14091](https://arxiv.org/abs/2607.14091). This particular exponent/pairing combination is a sampled search result, not a general theorem about re-pairing.

Direct GF(2) arithmetic on `phys0001_payload.json` gives commuting checks, `rank(H_X) = rank(H_Z) = 100`, and therefore `k = 240 - 100 - 100 = 40`. The registered verifier `verifiers/phys-0001-qldpc/verify.py` accepts the payload (`verified: true`, `meets_spec_targets: true`) and reports a sampled distance upper bound of 10. At `n = 240` its built-in exact and meet-in-the-middle checkers do not run, so `claimed_distance_unverified` is expected.

The lower bound is certified by the attached C++20 full-root enumerator `full_root_distance.cpp`, which searches for a minimum-weight vector of zero syndrome that lies outside the opposing stabilizer row space and does not assume cyclic symmetry. The wrapper `certify_distance.py` compiles that enumerator, checks a tiny self-test, and verifies every SAT support in Python. UNSAT at cap 9 in both sectors plus verified weight-10 X and Z logicals at cap 10 establish exact `d = 10`. The same enumerator finds a weight-9 X logical on the pinned public Unitary Foundation `[[240, 40, 9]]` comparator, so the new code is not equivalent to that matrix under weight-preserving maps.

## Limitations / scope

- Official `verify.py` itself only supplies an upper bound at this length; the exact `d = 10` claim depends on the attached external certificate, which a maintainer can replay.
- This is one finite code, not a family, and not a bivariate bicycle code.
- It does not beat `[[144, 12, 12]]`, and it does not prove a Stim threshold or square-root distance scaling.
- No exhaustive equivalence check against every published weight-6 rate-1/6 code was performed.

## Reproduction command

From this directory, with a C++20 compiler (`g++`):

```bash
python3 certify_distance.py phys0001_payload.json --cpp full_root_distance.cpp
```

From the repository root, run the registered verifier (algebraic checks and sampled upper bound only):

```bash
python tools/unsolved.py verify PHYS-0001 submissions/solutions/PHYS-0001/artifacts/waspflannel-okada-kasai-240-40-10/phys0001_payload.json
python tools/unsolved.py check submissions/solutions/PHYS-0001/waspflannel-okada-kasai-240-40-10.json
```

`certificates.json` records a prior full-root run, including visit counts and the cap-10 witnesses. The payload SHA-256 is `e39be0c5aac737ff6524f2920279650f64917f8dfbcf9cdfee7e270ffafc87bb`. The original NumPy matrix archive `repair-20-repair-488.npz` (SHA-256 `89d23528da485b975386692f6976f380954923fc7b685e781d437d09f72b844e`) is included for provenance and is not required by the replay script.

## References

- Okada and Kasai, *Pair-Partition Constructions for CPM-Based Quantum LDPC Codes*, [arXiv:2607.14091](https://arxiv.org/abs/2607.14091)
- Unitary Foundation qLDPC challenge, public `[[240, 40, 9]]` comparator, commit `f54d4345ed28268a3c8a2a0bc3f5c555fa783c76`: https://github.com/unitaryfoundation/qldpc-challenge
- Bravyi, Cross, Liu, et al., *High-threshold and low-overhead fault-tolerant quantum memory*, [arXiv:2308.07915](https://arxiv.org/abs/2308.07915) (the official finite-size frontier this submission does not claim to beat)
- PHYS-0001 problem page: https://unsolvedscience.org/problems/#PHYS-0001
