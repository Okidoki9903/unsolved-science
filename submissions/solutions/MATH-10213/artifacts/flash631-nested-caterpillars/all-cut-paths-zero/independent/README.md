# Independent checks at the finite and analytic boundaries

The main Python proof uses filtered finite lists at orders $4m$ through $m=11$ and an analytic construction from $m=12$. This additional check rebuilds the early, middle and late coordinates from the pairing formulas. It marks each new endpoint, each private label and both new marks of each donated triangle.

For $m=4,5,6,7$, take every move word with a non-isolated L at the center, oriented with its longer central arm first and at least one L immediately before the center. Both readings are included when the arms tie. For each word, [the independent constructor](Audit.cs) tests both Table 12 unit choices and, if necessary, Davies with the last rows donated. The final column counts the words that need a different labeling. The checker compares the actual set of word pairs to the main finite generator in both directions, then the main proof scores the alternative labelings.

| $m$ | Words in this orientation | Literal residual |
|---:|---:|---:|
| 4 | 6,827 | 34 |
| 5 | 109,227 | 120 |
| 6 | 1,747,627 | 1,008 |
| 7 | 27,962,027 | 8,960 |

At $m=12$ the [second constructor](IsolatedAudit.cs) generates every one of the 50,688 half words satisfying the isolated critical equations. It encodes L by a set bit, with the first position least significant. For the opposite half it tests the least and greatest encodings for each pair consisting of the number of L moves before the critical row and the letter two places before the center. All 1,419,264 tested combinations give legal labels. The turned frame occurs 1,005,312 times. The fixed donor occurs 413,952 times and needs the additional early switch 225,792 times. This is a test of the first analytic order with selected opposite halves. The uniform proof for every pair lies in the [main argument](../README.md).

Run `python -I -B -O check.py` here. The command builds its two C# programs in a temporary directory with .NET Framework on Windows or Mono on Linux.
