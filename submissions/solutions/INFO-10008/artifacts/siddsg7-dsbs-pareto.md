# Exact separate-distortion frontiers for short distributed binary codes

Two encoders see `X` and `Y` separately. The `n` bits of `X` are independent and fair. Each bit of `Y` is the corresponding bit of `X` flipped independently with probability `p`. Each encoder sends one fixed-size message to a joint decoder, which estimates both words. Let `(D_X,D_Y)` be the two expected Hamming error fractions per source bit. This contribution computes the full nondominated set for two block and budget choices at six rational values of `p`. It follows the earlier finite-block computation of minimum *combined* distortion and evaluates the separate per-source constraints. [Finite combined-distortion submission](https://github.com/Okidoki9903/unsolved-science/pull/1919), [catalogue scope audit](https://github.com/Okidoki9903/unsolved-science/pull/356).

## Results

With four bits at each source, one message bit from each and `p=1/10`, the exact deterministic frontier is

```text
(17/80, 9/40), (9/40, 17/80).
```

Thus the smallest possible maximum of the two errors for a single deterministic block is `9/40`. Sharing the two codes equally across blocks gives `(7/32,7/32)`, attaining the minimum combined distortion with the two individual errors equal. The same kind of gap occurs at `p=1/4`, where the deterministic minimum maximum is `9/32`, and time-sharing gives both errors `17/64`.

The asymmetric point at each of these two crossover probabilities has a simple witness. The `X` encoder sends the majority of three coordinates and the `Y` encoder sends the fourth coordinate. In the first three coordinates the expected error fraction of the majority prediction for `X` is `1/4`, and that of the same prediction for `Y` is `1/4+p/2`. In the fourth coordinate, the `X` estimate has error `p` and `Y` is observed directly. The resulting pair is `((3+4p)/16,(3+6p)/16)`. Exchanging source roles gives the other point.

| Crossover `p` | Four-bit deterministic frontier size | Four-bit time-sharing frontier vertices | Minimum maximum error, deterministic | Equal error under time-sharing |
| ---: | ---: | ---: | ---: | ---: |
| `0` | 1 | 1 | `3/16` | `3/16` |
| `1/10` | 2 | 2 | `9/40` | `7/32` |
| `1/4` | 2 | 2 | `9/32` | `17/64` |
| `1/3` | 5 | 2 | `7/24` | `7/24` |
| `2/5` | 7 | 5 | `3/10` | `3/10` |
| `1/2` | 1 | 1 | `5/16` | `5/16` |

At `p=1/3` all five nondominated points have the same combined error. At `p=2/5` two of the seven deterministic frontier points lie strictly above the lower convex boundary and can be improved by time-sharing. In the second budget, three bits at each source with two message bits from `X` and one from `Y`, the frontier at `p=2/5` consists of `(2/15,4/15)` and `(3/20,1/4)`. The shared combined average is `1/5`. The two message budgets and all six crossovers are in the attached files.

## Exact search and the decoder

For `p=a/b`, give each pair of words integer weight `a^d (b−a)^(n−d)` where `d` is their Hamming distance. The sum of weights is `2^n b^n`. For a pair of encoder maps, split these weights among their message cells. In each cell and for each reconstructed bit, either predicted value is possible. Choosing the majority minimizes that bit's expected error. This minimizes the two source losses simultaneously and leaves a single potentially nondominated point per pair of encoder maps. The output's denominator includes the extra factor `n` to normalize each source's Hamming error.

Message labels may be permuted independently, as the decoder can undo the permutations. At three bits, the program enumerates all 2,795 partitions of the input alphabet into at most four labelled-in-order message cells for `X`. At four bits the program enumerates 222 representatives for `X`, reducing binary truth tables by input bit permutations, simultaneous input translations and output complement. The input transformation applies to both source words, preserving their joint law and both Hamming losses. For each representative `X` function, the program checks every `Y` truth table with the first output fixed at zero by its own output complement. These reductions cover every pair up to transformations preserving the error pair.

The C++ program retains the least `Y` loss for each attained `X` loss and removes dominated points. The Python program independently reconstructs every reported witness by comparing every possible decoder word in each message cell. It counts the 222 binary orbit classes using Burnside's lemma on permutation cycles, and the 2,795 input partitions using a Stirling recurrence. Time-sharing, when allowed, averages the source error pairs, so the conditional frontier is the lower convex boundary. Equal-rate source symmetry makes half-and-half time-sharing of an optimum combined-error pair with its swapped pair attain the least possible equal distortion. Averages for the symmetric four-bit cases match the formulas in the earlier submission at every tested crossover. The new conclusions apply to the specified finite block lengths, rational crossovers and message budgets.

## Reproduction

Run these commands next to the files. Truth tables are indexed by the integer values of the words, from zero upward. A `0` on the probability boundaries is handled by the usual convention that a zero exponent gives a factor of one.

```bash
c++ -std=c++20 -O3 -Wall -Wextra -Werror siddsg7-dsbs-pareto.cpp -o frontier
./frontier > replay.csv
cmp replay.csv siddsg7-dsbs-pareto-frontiers.csv
python3.10 siddsg7-dsbs-pareto-check.py > replay.json
cmp replay.json siddsg7-dsbs-pareto-results.json
```
