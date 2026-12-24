# Cap set in dimension 8: symmetry-restricted search for more than 512 points

Result: no cap above 512. Inside symmetry classes taken from the record itself, 512 is reached from the empty set
again and again and never exceeded; at the top of the subgroup lattice it is proven optimal. Run on 10 Dec 2026,
16 cores, about 75 minutes of wall time.

Record: 512 points in AG(8,3) (Romera-Paredes et al., Nature 625, 2024; `cap_set/n8_size512.txt` in
google-deepmind/funsearch). This complements the open dead end in PR #1928, which shows that unstructured local
search stalls at 378 from scratch and that any larger cap differs from the record in at least 9 points. Here every
move changes a whole orbit (8 to 64 points), so the search is not confined to that neighbourhood.

## Method

A cap invariant under a group H of affine maps is a union of H-orbits. `capsym.py` computes the orbits, maps each
of the 7,170,080 lines to its (unordered) orbit triple, and keeps the distinct triples as constraints: an orbit that
contains a line is unusable, and no constraint may have all of its orbits selected. The maximum invariant cap is a
maximum-weight independent set in that hypergraph. It is solved exactly with OR-Tools CP-SAT 9.15 (`solve`) or
searched with a tabu annealer on orbits (`orbtabu.cpp`: force an orbit in, remove one selected orbit from every
constraint it completes, Metropolis test, removed orbits tabu for 5 to 25 moves, then add every free orbit). Every
tabu output is expanded to points and re-checked with an independent line test (`is_cap`).

Groups used:

1. **The record's monomial symmetry group G.** The record is centrally symmetric about 0 and is preserved by 32 sign
   flips and 16 coordinate permutations, which generate a group of order 512 with 124 orbits on F_3^8
   (`symmetries.py`, `logs/symmetries.txt`). Subgroups of G of a given order are drawn at random and deduplicated by
   orbit partition.
2. **Singer subgroups.** Multiplication by the d-th roots of unity in F_6561 for every divisor d of 6560, with and
   without the Frobenius map (`singer.py`).

## Results (`logs/summary.txt`, produced by `summary.py`)

| Search | Classes | Outcome |
| --- | --- | --- |
| CP-SAT, subgroups of order 256, 300 s limit | 60 orbit partitions | 512 proven optimal in 59; 1 not closed (best 512) |
| CP-SAT, subgroups of order 128, 300 s limit | 60 orbit partitions (a sample) | 512 proven optimal in 48; 12 not closed (best 512, bounds 1030 to 1856) |
| Tabu from the empty set, order 64, 300 s | 22 | 512 in 21 runs, 464 in 1 |
| Tabu from the empty set, order 32, 300 s | 33 | 512 in 31 runs; 480, 484 |
| Tabu from the empty set, order 16, 300 s | 33 | 512 in 3 runs; the rest 432 to 496 |
| Tabu from the empty set, order 8, 300 s | 22 | 388 to 452 |
| Tabu from the record, orders 8, 16, 32, 300 s | 11 + 11 + 11 runs | 512 every time |
| Singer subgroups, CP-SAT, 120 s limit | 44 | 30 classes: every nonzero orbit contains a line. 7 proven optima: 328, 328, 410, 340, 410, 328, 328. 7 not closed: best 305 to 452 |

G itself (order 512, 124 orbits): 512 proven optimal in 0.2 s.

## What this does and does not show

- It shows that the record is the optimum among caps invariant under G and under most of its subgroups of index 2
  and 4, and that orbit-level search inside 99 further symmetry classes of order 16 to 64 (from the empty set and
  from the record) plateaus at exactly 512.
- It does not bound caps without these symmetries. The CP-SAT proof stops closing around order 128 (upper bounds
  stay above 1000), so orders 8 to 64 are covered heuristically only.
- G is the monomial part of the record's stabiliser. The full stabiliser in AGL(8,3) was not computed (a
  backtracking attempt did not finish), so non-monomial symmetries of the record were not used.
- The order-128 pass is a sample of 60 partitions, not all subgroups. The order-256 pass stopped after 300
  consecutive draws gave no new partition.

## Files

- `src/capsym.py`: orbits, line constraints, CP-SAT model, cap check.
- `src/symmetries.py`: monomial symmetries of the record.
- `src/campaign.py`: CP-SAT pass over random subgroups of G of a given order.
- `src/orbtabu.cpp`, `src/tabu_driver.py`: orbit-level tabu search and its driver.
- `src/singer.py`: Singer-subgroup pass.
- `src/summary.py`: table above from the logs.
- `logs/`: one JSON line per solved class (orbit count, constraint count, status, best, bound, seconds, partition hash).

## Reproduce

```sh
pip install numpy ortools==9.15.6755
mkdir -p data inst
curl -sL https://raw.githubusercontent.com/google-deepmind/funsearch/main/cap_set/n8_size512.txt -o data/n8_size512.txt
g++ -O2 -o orbtabu src/orbtabu.cpp
python3 src/symmetries.py data/n8_size512.txt
# campaign.py <seed> <order> <time limit s> <max partitions> <workers> <start from record 0/1>
python3 src/campaign.py 1 256 300 400 2 1
python3 src/campaign.py 2 128 300 60 2 1
# tabu_driver.py <seed> <order> <seconds> <runs> <start from record 0/1> <T high> <T low>
python3 src/tabu_driver.py 21 64 300 11 0 0.6 0.2     # seeds 21-22: order 64; 23-25: 32; 26-28: 16; 29-30: 8 (all from empty)
python3 src/tabu_driver.py 31 16 300 11 1 0.6 0.2     # seeds 31, 32, 33: orders 16, 32, 8 from the record
python3 src/singer.py 120 1
python3 src/summary.py
```

CP-SAT with several workers is not deterministic, so solve times and the set of classes that close within the limit
can differ between runs; the proven optima do not.
