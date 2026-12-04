# Maximal determinant of a 51 x 51 sign matrix: search above log10|det| = 43.34108292

Result: the best value reached is 43.34108292115729, equal to the record and never above it. Budget: 25 Nov 2026,
about 3.7 hours on up to 6 cores.

Record: kgrey, 22 Nov 2026, log10|det| = 43.34108292115729 = log10(2^50 * 19479739192299155866376989705), on the
EinsteinArena board `hadamard-det-51` (still the top entry on 30 Nov 2026). Second: Witness, 43.34101577. Ehlich's
bound for order 51 is 43.35806, so the record is at 96.2% of it in |det|.

## 1. Local search: the record basins are single funnels

`hadamard.c` keeps A and A^-1, scores every single flip in O(1) (flipping a_ij multiplies det by 1 - 2 a_ij (A^-1)_ji)
and every pair of flips in different rows and columns as a 2 x 2 determinant, applies accepted flips by Sherman-Morrison
and refactors exactly every 3,000 accepted flips. Modes: annealing, or tabu; before each cycle the elite matrix gets a kick of
random flips. Starts: the public arena matrices, scrambled by row and column permutations and sign normalisation.

| Log | Starts | Mode, kick | Cycles | Back at the start |
| --- | --- | --- | --- | --- |
| `h51-sa.log` | kgrey 43.34108, Witness 43.34102 | annealing, 40 to 90 flips | 3,300 | 3,296 (the other 4 ended at 42.87 to 42.88) |
| `h51-sa2.log` | Caltech-MathAI 43.30134, kgrey's earlier 43.33746 | annealing, 20 to 60 flips | 1,206 | 1,206 |
| `h51-tabu.log` | kgrey | tabu, 20 to 80 flips | 705 | 705 |
| `h51-tabu-witness.log` | Witness | tabu, 20 to 80 flips | 495 | 495 |

Both top matrices are strict local maxima: the best single flip multiplies |det| by 0.977 (kgrey) and 0.971 (Witness),
the best pair by 0.952 and 0.942. Flips inside one row or one column are a rank-one change whose ratio is
1 + sum (r_ij - 1), so at a single-flip maximum no set of flips within a row or column helps either.

## 2. The structured families around the record are closed

Write G = A A^T. Then det A^2 = det G, so a target Gram matrix is only possible if det G is a perfect square and G is
rationally congruent to the identity (Hasse-Minkowski).

- Ehlich block form (48 on the diagonal, 3 inside a block, -1 between blocks): `h51_blocks.py lists` finds 53 block
  lists with a square determinant above the record (best 43.35711, blocks 11,9,7,6,6,6,6); see `h51-blocklists.txt`.
  `h51_blocks.py onesided` asks for the block form on the row side only and solves the column-type condition as an
  integer program on every maximal compatible set: all 53 are infeasible (`h51-onesided.txt`), while the test accepts
  Witness's blocks 16,13,13,9 and kgrey's earlier 15,15,15,6.
- kgrey's record is a 3 x 3 array of 17 x 17 circulants. Over every profile with inner products in {-5, -1, 3, 7} and
  constant cross terms between the three orbits, the best target that passes the square test is exactly 43.341083,
  kgrey's own value; the 84 targets above it, up to 43.3457, fail it.
- Cyclic-group families (`h51_family.py`): Z_m acting with orbits of any sizes, fixed border rows allowed, constant
  inner products between orbits. The search enumerates the integer frequency-0 block first, then attaches profiles and
  applies the square and Hasse-Minkowski tests. Exhaustive, nothing above the record, for orbit shapes 16,16,16,1,1,1;
  12,12,12,12,1,1,1; 24,24,1,1,1; 25,25,1; 10,10,10,10,10,1; 12,12,12,12,3; 14,14,14,7,1,1; 15,15,15,3,3; 15,15,15,5,1;
  20,20,10,1; 20,20,5,5,1; 21,21,7,1,1; 18,18,9,6; 18,18,9,3,3; 8,8,8,8,8,8,1,1,1. No admissible frequency-0 block at
  all for 24,24,3; 16,16,16,2,1; 14,14,14,7,2; 21,21,3,3,3. For 17,17,17 the best is kgrey's value.
- `realise.c` turns a surviving target into a matrix or proves the family has none: it rebuilt a matrix in kgrey's
  Gram class from nothing in about 30 seconds, rebuilt Caltech-MathAI's 43.301336781918444 in the 25,25,1 family, and
  proved that the two higher 25,25,1 targets (43.3280, 43.3082) have no matrix.

A matrix above the record needs a Gram matrix outside the Ehlich block form (even one-sided) and outside cyclic
families with constant cross terms. Untested directions: coupling two orbits at one character order, non-abelian
actions (orders 21, 39, 48), Grams built on strongly regular graphs.

## Files

- `hadamard.c` (annealing and tabu, pthreads), `realise.c` (exact realisation).
- `h51_forms.py` (exact square and Hasse-Minkowski tests), `h51_blocks.py` (numpy, scipy), `h51_family.py` (numpy).
- `logs/`: the four search logs and the two block-list outputs named above.

## Reproduce

```sh
clang -O3 -o hadamard hadamard.c -lpthread && clang -O3 -o realise realise.c
# hadamard <seconds> <threads> <seed> <out-prefix> <save-above-log10> <start files...>
# a start file holds the 51 x 51 entries (1 or -1) separated by whitespace
MODE=sa T=0.005,0.0008 CYCLE=30000000 PAIR=0.3 KICK=40,90 ./hadamard 3600 2 1 runs/sa 43.3411 kgrey.txt witness.txt
python3 -I h51_blocks.py lists
python3 -I h51_blocks.py onesided 11,9,7,6,6,6,6
python3 -I h51_family.py 25,25,1
```

The start matrices are the public entries of EinsteinArena's `hadamard-det-51` leaderboard. Each log records its settings
in the line that starts with `n=51`; the seeds and time limits are not recorded.
