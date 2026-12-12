# Larger minimal Sudoku near the two 40-clue examples

The two published 40-clue minimal 9×9 Sudokus are the anchors. A shared
clue means the same cell and digit. The search permits every valid
completion of each retained subset, so the finished grid is allowed to
change. It considers any number of added clues.

**Every proper minimal Sudoku sharing at least 36 clues with either
of these anchors has at most 40 clues.** A separate count shows why
checking only the new givens makes a poor stand-in for full minimality.
Keeping 37 clues and requiring each added clue to be essential gives
347,162,307 puzzles of at least 41 clues near the first anchor and
336,626,781 near the second. These include four and 26 puzzles,
respectively, with 47 clues. Every one of these larger puzzles has an
inessential retained clue. Counts are literal puzzles with a specified
anchor and exact overlap. They are not symmetry classes and pools for
different anchors can overlap.

| Anchor | Exact shared clues | 41 clues | 42 clues | 43 clues | 44 clues | 45 clues | 46 clues | 47 clues |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| First | 38 | 1,469,802 | 3,504,583 | 2,839,710 | 985,107 | 200,259 | 21,558 | 0 |
| Second | 38 | 1,440,213 | 3,374,049 | 2,790,709 | 970,794 | 200,277 | 23,382 | 0 |
| First | 37 | 120,341,871 | 138,231,845 | 67,868,555 | 17,754,396 | 2,789,224 | 176,412 | 4 |
| Second | 37 | 116,314,759 | 133,692,532 | 65,801,869 | 17,760,147 | 2,901,784 | 155,664 | 26 |

The table requires uniqueness and the essentiality of every added
clue. It allows a retained clue to be inessential. The full-minimality
census in `results.json` also lists every proper minimal puzzle
of at least 38 clues at the specified overlaps.
Its union contains nine literal 38-clue puzzles, one 39-clue puzzle,
and six 40-clue puzzles. Each of the six 40s is a digit relabeling
of one of the anchors.

## Exhaustive argument

Fix an exact retained subset K of one anchor, and enumerate all
completions of K. For every possible target completion T, let D be the
originally empty cells together with omitted clue cells whose digit
has changed in T. This enforces exact overlap, including replacements
of digit at an original clue cell. For every competitor U, form the
subset of D on which T and U disagree. An added set A makes T unique
exactly when A hits each such disagreement set. An added clue is
essential exactly when some disagreement set meets A only at that
clue. The addition-only count enumerates all such minimal hitting sets
at the specified thresholds.

For full minimality, a retained clue k has a separate test.
Enumerate the completions of K with k removed that change k's digit.
At least one of these completions must agree with T on all of A.
It follows that any cell of D on which all these alternatives disagree
with T can never be added. During the search a branch can also be
discarded once the partial A disagrees with each of the alternatives.
Both tests are necessary for every solution in that region. The
remaining branches preserve exactly the full-minimality condition.

The completion search branches on the smallest cell candidate list
using row, column and box masks. The hitting-set search partitions
extensions by their first choice from an unhit disagreement set.
Partial choices that lack a private disagreement set can never
recover one. Each later choice needs its own distinct private set
that the partial choice has not hit. These tests give exact pruning.
The one retained subset with all 40 anchor clues already has a unique
completion, so it permits only the anchor itself in a minimal puzzle.

## Replay

Run `python3 verify.py` with Python 3.10+ and a C++20 compiler
supporting 128-bit unsigned integers. The verifier builds the
enumerator, reproduces all count rows, and checks every proper
minimal witness with a separate exact-cover solver. That solver
checks uniqueness and re-solves every individual clue deletion.
The entire run takes several minutes.

## Relation to previous searches

The original discovery post reports a six-deletion,
seven-addition search from the first anchor. The delta here is the
exhaustive census by exact overlap with either anchor, allowing any
number of additions, and the exact counts up to 47 clues when
only the additions are required to be essential. Hitting sets for
uniqueness and private-set certificates are established techniques
in Sudoku enumeration. The result leaves the unrestricted maximum
open. [Dobrichev's 2014 discovery thread](https://web.archive.org/web/20241103181752/http:/forum.enjoysudoku.com/high-clue-tamagotchis-t30020-135.html) ·
[Dobrichev's puzzle collection](https://sites.google.com/site/dobrichev/sudoku-puzzle-collections) ·
[McGuire et al. on hitting-set enumeration](https://arxiv.org/abs/1201.0749)
