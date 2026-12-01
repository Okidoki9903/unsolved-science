# An executable 276-addition circuit for the existing integral repair49 scheme

This supporting artifact evaluates **the existing 49-term integer decomposition
without changing any U, V, or W coefficient**. It reduces the cost of a specified
direct evaluation of that decomposition from **775 to 276 binary additions or
subtractions**, while retaining exactly **49 bilinear multiplications**. The
result is an executable circuit, an exact checker, and a reproducible bounded
search, not a new multiplication-rank result or a claim of global optimality.

## Source and attribution

The input is `../aghilliotti-integral-rank48-residual-reduction/integral-repair49.json`,
from [aghilliotti's existing integral rank-48 residual reduction and rank-49
repair](https://github.com/Okidoki9903/unsolved-science/blob/1329a5fc0e36bd828e7ee8f4aa6d400d65dddcfa/submissions/solutions/CS-0001/aghilliotti-integral-rank48-residual-reduction.json).
That contribution supplies the decomposition and its mathematical provenance.
This artifact contributes its arithmetic circuit and addition-count comparison;
it does not claim the underlying decomposition as new work.

The input's SHA-256 is:

```text
81258788e039f1693161bc58b91539b8d03b9dbcdd572381180315ab81e87f86
```

Both scripts refuse different source bytes. The existing input stays in its
original folder; no second copy is needed here. `provenance.json` records the
source path, repository revision, hash, and attribution.

## What is counted

Every binary scalar `+`, `-`, or `*` in the delivered circuit costs one operation.
Input reads, copies, output aliases, and the ring constant zero are free. A
negation, when needed, is an explicit `0 - x` subtraction and **is counted**.
Doubling and other integer scaling are explicit additions, not free constants or
hidden scalar multiplications. All 49 counted multiplications multiply an
A-linear form by its corresponding B-linear form.

| Stage | Direct evaluation | Shared circuit | Saved |
| --- | ---: | ---: | ---: |
| 49 left factors U | 272 | 81 | 191 |
| 49 right factors V | 257 | 85 | 172 |
| 16 output forms from W | 246 | 110 | 136 |
| **Binary additions/subtractions** | **775** | **276** | **499** |
| Bilinear multiplications | 49 | 49 | 0 |

The optimized total includes four explicit zero-minus negations. W is stored
term-major in the source payload; the circuit correctly uses its transpose to
form the **16 outputs from 49 products**.

### Direct baseline

The direct circuit evaluates each target linear form independently, with no
sharing between different forms. It computes magnitudes 2, 3, and 4 by `x+x`,
`(x+x)+x`, and `(x+x)+(x+x)` with the doubled value reused within that coefficient.
These use one, two, and two additions respectively. Each form then combines its
nonzero scaled terms using addition or subtraction, starting with a positive
term. Every source form has a positive term, so this baseline needs no initial
zero-minus negation.

The unscaled nonzero-minus-one sums are U=229, V=234, W=243, totalling 706.
Scaling adds 43, 23, and 3 operations respectively, giving **272+257+246=775**.
`direct-circuit.json` and `direct_circuit.py` make this precise baseline executable
and subject it to the same exact checks as the optimized circuit.

This baseline deliberately measures direct independent evaluation of this fixed
decomposition; it is not claimed to be the best alternative implementation.

## Bounded search

`optimize_circuit.py` represents each target linear form as a sparse integer
combination of available variables. It repeatedly extracts a signed pair
`x+y`, `x-y`, or `x+x` that occurs at least twice, creating a shared temporary.
Signs are handled exactly, and remaining combinations are expanded to explicit
binary instructions. The output stage is also searched by optimizing the
transposed linear map and then transposing the resulting circuit through exact
reverse accumulation.

The recorded search uses seeds 0–255 and two greedy selection rules: select a
pair with maximum occurrence count, or allow counts one below the maximum
(always at least two). Ties are resolved by a seeded pseudorandom choice from
sorted candidates. There are 512 candidates each for U and V, and 1024 for W
(direct and transposed searches). Including the three direct baselines, the
generator performs 2051 exact dense linear replays. It selects:

| Stage | Method | Seed | Allowed difference from best pair count | Add/sub count |
| --- | --- | ---: | ---: | ---: |
| U | Direct CSE | 9 | 0 | 81 |
| V | Direct CSE | 113 | 1 | 85 |
| W | Transposed CSE | 2 | 0 | 110 |

`search-results.json` contains the selected parameters and the complete count
histograms. Search timing is not part of the deterministic result files.
This is a bounded heuristic search, not an exhaustive search of arithmetic
circuits and not a proof that 276 is minimal.

## Exact verification and use

From this folder, with Python 3.12 and the standard library:

```sh
python verify_circuit.py
```

The checker does not import the optimizer. It independently:

1. checks SSA names and dependencies, allowed operations, and actual counts;
2. recovers all 49 U and V factors and all 16 W output forms from the circuit and
   compares them exactly with the pinned input;
3. propagates integer polynomials in the 32 matrix-entry variables through the
   full graph and checks all 4096 output/A-entry/B-entry tensor coefficients;
4. runs each delivered Python function in an instrumented integer polynomial
   ring, proving the full product identity and measuring the executed counts;
5. confirms that renaming product nodes preserves stage accounting, and rejects
   four deliberately broken variants: an incorrect count, a flipped output
   operation, a redefined SSA destination, and forged stage counts after
   product-node renaming.

`verification-results.json` records these checks for both circuits. No floating
point or random numerical identity test is used. The polynomial identity over
the integers establishes the computation over every commutative ring, with no
division or characteristic restriction.

The generated function is directly usable:

```python
from circuit import multiply4x4

A = [[1, 2, 3, 4], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16]]
B = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
assert multiply4x4(A, B) == A
```

### Reproduce the bounded search without overwriting the published artifacts

From this folder:

```sh
python optimize_circuit.py --seeds 256 --output-dir /tmp/repair49-rebuilt
python verify_circuit.py --directory /tmp/repair49-rebuilt --write-report
```

The first command writes both JSON graphs, both executable Python functions,
and `search-results.json`. Their bytes are deterministic for the recorded search.
The second verifies them and writes the verification report and a tensor
recovered from the executed graph, `tensor-from-circuit.json`. The recovered
tensor can also be passed to the repository's unchanged registered CS-0001
verifier:

```sh
python ../../../../../verifiers/cs-0001-matmul-rank/verify.py /tmp/repair49-rebuilt/tensor-from-circuit.json
```

That verifier should report rank 49, an exact identity, and `baseline_valid`
relative to its rational rank 48 benchmark. It does not count circuit additions.

## Limits and comparison with known algorithms

This is **not a globally competitive addition-count record**. Composing the
existing [Strassen–Winograd 2×2 circuit](../0jz-winograd-slp.py) twice gives a
different 4×4 algorithm with 49 multiplications and 165 additions/subtractions:
the outer 15 additions operate on 2×2 blocks and cost 60 scalar additions, and the
seven inner products cost 7×15=105 more. The present 276-addition circuit is
useful as a checked implementation and cost reduction for the specific
integral-repair49 decomposition.

No wall-clock speedup, floating-point numerical stability, optimal register
allocation, or minimal addition count is claimed. The result is not submitted
as a new solution, milestone, or leaderboard claim.
