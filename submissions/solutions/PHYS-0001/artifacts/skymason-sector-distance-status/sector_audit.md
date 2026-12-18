# An exact code distance can accompany an incorrect sector distance

The PHYS-0001 adapter returns the correct overall distance of two for the connected CSS code in `solution.json`. The same report lists `d_X = 4`. A weight-three X logical proves this number exceeds the true X distance. A weight-two Z logical and the absence of weight-one Z logicals give the exact Z distance. The stabilizers have ranks ten and seven, the largest check has weight six, and the encoding rate is $4/21$.

| Input | Exact `(d_X, d_Z)` | CLI `(d_X, d_Z)` | CLI overall distance and status |
| --- | --- | --- | --- |
| Supplied fixture | (3, 2) | (4, 2) | 2, exact |
| X and Z matrices exchanged | (2, 3) | (2, 4) | 2, exact |
| Same fixture with the X witness coordinates first | (3, 2) | (3, 2) | 2, exact |

## Construction

Take a triangle on vertices 0, 1, 2 and a complete bipartite graph on parts {3,4,5} and {6,7}. Join the two graphs by edges 03, 14 and 25. Give each edge two physical qubits, except 01, 12 and 03, which get one each. At each vertex make a Z check on all incident edge copies. For each doubled edge make an X check on its two copies. Add one X check on a single copy of each edge in the cycle 0,1,2,5,6,3,0. Its overlap with every vertex check is even. The fixture gives the full binary matrices in the specific column ordering tested.

## Finite certificates

Use zero-based indices. The X support `{7,9,14}` has zero syndrome against every Z check. The Z support `{14,18}` has zero syndrome against every X check. Their single common coordinate proves that each is outside its own stabilizer span. The standalone replay checks all 21 singletons and all 210 pairs against the opposite checks and full X stabilizer span. It also checks all 21 singletons in the Z sector. These finite tests give $d_X=3$ and $d_Z=2$.

## Why the fields disagree

For more than 20 qubits the adapter samples upper bounds $u_X,u_Z$. Its meet-in-the-middle test then excludes logicals of weight below $u=\min(u_X,u_Z)$ in both sectors. When successful, this certifies the overall distance. The report publishes the original sampled values as `d_X` and `d_Z` alongside the single `exact` status. In the fixture the search certifies absence below two, so a weight-three X logical is fully consistent with the global certificate. Through 20 qubits the adapter enumerates each sector exactly. This makes 21 qubits the smallest possible length for this discrepancy. [Inspected verifier](https://github.com/Okidoki9903/unsolved-science/blob/3924a870f2e90afc335a10e943d37cfaca94fcdc/verifiers/phys-0001-qldpc/verify.py)

Preserve the global distance certificate. Label sampled sector results `d_X_upper_bound` and `d_Z_upper_bound`, reserving the exact sector fields for values independently certified in that sector. An exact global distance $d$ already certifies each sector whose upper bound equals $d$. For a larger upper bound, a separate meet-in-the-middle call can certify it within the existing budget. The earlier audit in PR #1962 concerns the code-level sampler and changes of global certification under coordinate permutations. Here the overall distance and status stay fixed in all three controls. [Earlier audit](https://github.com/Okidoki9903/unsolved-science/pull/1962)

## Reproduction

From this artifact directory, run the following with Python 3.10 or later and an unmodified project checkout.

```sh
python3 replay_sector_audit.py --repo /path/to/unsolved-science
```

The script enumerates the witnesses and lower bounds independently, then invokes `tools/unsolved.py verify PHYS-0001` for each control. The inspected verifier has Git blob ID `17f7059a6f5ebc3a5f4d903da25c293453b615a1`.
