# Cut paths at hooked order \(4s-1\)

Let \(n\) count the triangles in a triangular cactus whose cut vertices induce a path. We give an almost-graceful labeling with vertex labels in \(\{0,\ldots,3n+1\}\setminus\{3n\}\) and edge differences \(\{1,\ldots,3n-1,3n+1\}\) in each of the following cases.

| Scope | Proof |
|---|---|
| The two middle rail moves agree, every \(s\ge1\) | [Equal-center theorem](EQUAL.md) |
| Both middle patterns for \(1\le s\le17\), through 67 triangles | [Finite coverage](FINITE.md) and [supplement for orders 17 and 32–37](bridge/supplement/README.md) |
| Both middle patterns for \(n\ge127\), \(n\equiv3\pmod4\) | [Two-pivot construction and finite bridge](bridge/PIVOTS.md) and [supplement for the upper orders](bridge/supplement/README.md) |

The large-order proof handles opposite middle moves by a [four-piece reduction](FOUR-PIECES.md), exact integer checks of the [extreme half-count cases](EXTREME.md), and a [direct relocation of O’Keefe rows](DIRECT.md). The [adaptive count calculation](ADAPTIVE.md) first gives 539 triangles. The [two-pivot bridge](bridge/README.md) lowers the cutoff to 151. The supplementary finite checks lower it to 127. Opposite-center orders from 71 through 123 triangles, in steps of four, remain open here. There is no vertex-degree bound in any row of the table.

A cut path is encoded by a word of \(n-1\) letters telling which of two rails moves in each transition between consecutive triangles. Its run lengths give the number of triangles at each joint less one. Equal middle moves mean that the three middle triangles all meet at the same joint. For opposite moves the central triangle links consecutive different joints. [Pair layouts and edge spectrum](LAYOUTS.md)

## Replay

Run the following in this directory. Native replays use the standard-library Python wrapper and either .NET Framework C# on Windows or Mono on other systems. Each native replay runs a single process and uses small temporary files. Only the integer queries and the independent layout/control script require Python's z3-solver package.

~~~text
python -I -B -O native.py
python -I -B -O literal_controls.py
python -I -B -O symbolic.py equal
python -I -B -O symbolic.py extreme
python -I -B -O direct.py
python -I -B -O adaptive.py
~~~

The [two-pivot replay guide](bridge/README.md) covers the new cutoffs. The earlier whole-word and half-word enumerations have these commands.

~~~text
python -I -B -O native.py small
python -I -B -O native.py equal9
python -I -B -O native.py opposite
~~~

The small and opposite commands can take optional explicit values of \(s\), for example "native.py opposite 9 10 11". The [subtree receipt](receipt.json) and [bridge receipt](bridge/receipt.json) give the exact replay counts, runtime and source digests. The saved word repairs are finite certificates; the interval and direct donor arguments carry the unbounded parts.

[SkolemSpectrum.lean](SkolemSpectrum.lean) proves the edge-spectrum conversion from complete ordinary or hooked pair banks. It is checked by compiling and rechecking the exported Lean object via the repository's tools/lean_check.py. Run the checker with --require-compile and --require-kernel-recheck and the path to the Lean file. The rail geometry and case reductions have their separate proofs and exact replays.
