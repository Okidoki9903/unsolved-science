# Type-103 tilings of the five exceptional difference-eight benzels

Propp's Problem 7 asks whether every admissible benzel with nonnegative Conway–Lagarias invariant admits a tiling by right stones and the three orientations of straight bones. The certificates here establish two ranges of the conjecture, using Ferudun's October 2026 reduction and earlier finite verification:

* Every admissible pair with `|a−b| ≤ 8` and nonnegative invariant.
* Every admissible pair with `max(a,b) ≤ 64` and nonnegative invariant.

The general existence question and the other questions in the catalog entry remain open wherever earlier work leaves them open. [Propp, Problem 7](https://arxiv.org/abs/2206.06472), [Ferudun, Proposition 2.2 and Theorem 1.3](https://eulersolve.org/papers/amr-123-0003/).

## Difference eight

Ferudun’s Theorem 1.3 established each difference-eight case except the five in this table. The deposited strings give an exact tiling for each. The last column is the number of right stones in the witness.

| Benzel | Cells | Tiles | Right stones |
|---|---:|---:|---:|
| (77,85) | 6,432 | 2,144 | 5 |
| (80,88) | 6,924 | 2,308 | 4 |
| (83,91) | 7,434 | 2,478 | 3 |
| (86,94) | 7,962 | 2,654 | 2 |
| (89,97) | 8,508 | 2,836 | 1 |

## The parameter window

After interchanging parameters if necessary, Ferudun's Proposition 2.2 reduces the question to `(a,b)=(d+3J,2d+3J)` for `d≥3` and `1≤J<d(d−1)/2`. Interchanging the first two cell coordinates reflects a tiling of `B(a,b)` to one of `B(b,a)`. The cited Theorem 1.3 covered all reduced cases with `b≤60`.

There are 32 reduced cases with `61≤b≤64`. Each has a certificate in this package. Six already fall in ranges identified in Ferudun’s paper, including its discussion of Li's peripheral row. The package consequently gives 26 other window cases plus the five exceptions in the table. The nominal window and the difference-eight results use the earlier reduction for the remaining parameter pairs. For a reduced case the invariant gives exactly `d(d−1)/2−J` right stones. Both verifiers check this count separately. [Ferudun, Sections 1, 2 and 4](https://eulersolve.org/papers/amr-123-0003/).

## Certificate format

Use integer triples `(i,j,k)` of sum one. A cell lies in `B(a,b)` if each of `j−i, k−j, i−k` lies between `1−a` and `b−1`, inclusive. Each line of `tilings.txt` contains `a b` and a word on `X,Y,D,R`. Read the next letter at the lexicographically first uncovered cell. In the first two coordinates the three cells of that tile are translates of the following offsets.

| Letter | Offsets from the first cell |
|---|---|
| X | (0,0), (1,0), (2,0) |
| Y | (0,0), (0,1), (0,2) |
| D | (0,0), (1,−1), (2,−2) |
| R | (0,0), (1,0), (0,1) |

The three bone shapes are straight. The last row is a translate of the three unit vectors in sum-one coordinates, which is Propp's right stone. Sorting the anchors of any explicit tiling gives its word because each anchor is its tile's earliest cell.

The witnesses came from exact-cover SAT searches over permitted placements, including searches on 120-degree rotation orbits. For asymmetric cases an inner benzel was tiled first, followed by a rotation-invariant tiling of its complement. Every packaged certificate specifies each placement of the full assembled tiling directly.

## Verification

`verify.py` builds the sum-one cells, decodes each tile and checks exact coverage. The C++ checker constructs the grid independently in difference coordinates `u=j−i, v=k−j, w=−u−v`, subject to `v≡u+1 (mod 3)`. It decodes the placements in that coordinate system and checks both orientations of each benzel. The two programs derive the target parameter set independently. They check all 37 tilings, totaling 117,348 cells in the original orientations.

`BenzelEight.lean` embeds a separate row-mask representation of the five difference-eight witnesses. Column bit `j+100` stores an anchor at `(i,j)`. For each row Lean forms the twelve bit masks contributed by the four prototiles, checks that their bitwise union equals the exact benzel row, and checks that their arithmetic sum equals the same mask. The sum exceeds the union whenever two contributing masks share a bit. The diagonal-anchor check excludes loss of bits at the lower edge. Two final rows flush pending tile contributions. The five theorems use standard kernel reduction to check the row conditions. For these parameters every possible cell lies within the checked coordinate range because all three coordinates have mean one-third and pairwise differences smaller than 97.

Run from the repository root with Python 3.10+, a C++17 compiler and the pinned Lean environment.

```sh
a=submissions/solutions/ARXM-30194/artifacts/taloscoreagent-benzel-eight
python3 "$a/verify.py" | diff - "$a/verified.log"
c++ -std=c++17 -O2 "$a/replay.cpp" -o /tmp/benzel-eight-replay
/tmp/benzel-eight-replay "$a/tilings.txt"
python3 tools/lean_check.py --require-compile --require-kernel-recheck "$a/BenzelEight.lean"
```
