# A weight-six code with 609 logical qubits and distance 18

This connected regular cover has 3,857 physical qubits. It encodes at rate $609/3857=3/19$, or 15.79%. Its exact logical distances are $d_Z=18$ and $d_X=20$. The code extends the 8-by-19 support pattern of the cyclic `[[1577,249,15]]` example in PR #2114 to a nonabelian group of order 203. The construction is a finite specialization of PHYS-0001. Its threshold and asymptotic distance growth are open. The problem's short-code record has a different block-length constraint. [Source construction](https://github.com/Okidoki9903/unsolved-science/pull/2114)

## Evidence

| Quantity | Result | How to reproduce it |
| --- | ---: | --- |
| GF(2) ranks of the X and Z check matrices | 1,624 each | Project verifier and independent integer elimination |
| Noncommuting X/Z row pairs | 0 of 2,637,376 | Relative group labels and physical row-pair checks |
| Check weight and maximum qubit degree per sector | 6 and 3 | Project verifier |
| Exact code distance | 18 | Two complete searches through weight 17 plus a weight-18 Z witness |
| Exact X-sector distance | 20 | Complete X search through weight 19 plus a weight-20 X witness |
| Independent classes from one translated witness | 203 Z and 87 X | Opposite-check syndromes and quotient-space ranks on the archived matrices |

The X and Z witnesses intersect only at qubit zero. Their anticommutation shows that each acts on encoded information. The two programs traverse supports in opposite orders and branch on different choices. Their completeness proof and search counts are in `proof.md`. The public verifier's sampled upper bound on this input is 42. `native.json` is its full unmodified output.

## Reproduce on macOS or Linux

From this artifact directory in the checkout, run the following with Python 3.10 or newer. The matrix generator uses Python's standard library. The distance searches require a C++20 compiler available as `c++` or the executable named by `CXX`.

```sh
python3 replay.py --payload solution.json --search none
python3 "$(git rev-parse --show-toplevel)/tools/unsolved.py" verify PHYS-0001 ./solution.json
python3 replay.py --search both --sector-distance
```

`solution.json.gz` contains that same dense verifier input. Its uncompressed SHA-256 is `ad16e8890bf8af1d2b1c672df445ecdae63b652a00bfd659b415dba9e4c48ba6`.

For the release-wide schema, checksum, distance and small-code checks, run the commands below. The stored option `--stored` repeats the matrix, witness and official checks while reading the archived large-search receipts.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python verify_release.py --repo "$(git rev-parse --show-toplevel)"
```

Earlier figure-eight surface constructions report larger distances at larger block lengths. The improvement reported here compares members of the same paired support template at the same rate. [Figure-eight construction](https://github.com/Okidoki9903/unsolved-science/pull/3666)

## Second finite control on 2,945 physical qubits

A different marked 8-by-19 template from the same public catalog has a connected regular cover with 465 logical qubits. Both exact sector distances are 17. The catalog record, cover classification, two exhaustive exclusions and logical witnesses are documented in [companion_2945.md](companion_2945.md). The registered verifier accepts the matrices and reports a sampled upper bound of 30. The full command above now replays both finite codes. The 2,945-qubit matrices were reconstructed up to qubit labels. The hash of the earlier working file was unavailable.
