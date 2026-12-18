# Cap set in dimension 8: local search for more than 512 points

Result: 378 points from the empty set, 512 from FunSearch's cap and never above. Budget: two runs of 70 minutes on
one core each, 25 Nov 2026 (6.3e9 and 1.27e11 proposed moves).

Record: 512 points in AG(8,3) (Romera-Paredes et al., "Mathematical discoveries from program search with large
language models", Nature 625, 2024; file `cap_set/n8_size512.txt` in google-deepmind/funsearch). Previous record 496.

## Method

`cap.c` keeps a cap at every step. For each point p outside the cap it counts the pairs of cap points on a line
through p. Those pairs are disjoint, so forcing p in costs one point from each pair, a change of 1 - count. A move
forces in an outside point with count 1 to 8 under a Metropolis test (temperature cycling between two bounds), makes
the removed points tabu for 5 to 25 moves, then adds every free point that is not tabu.

| Run | Start | Settings | Moves proposed | Best |
| --- | --- | --- | --- | --- |
| a | empty set | T from 1.0 to 0.3, cycle of 2e6 moves, 4,200 s | 6.3e9 | 378, reached in the first minute |
| b | FunSearch's 512 cap | T from 0.6 to 0.25; every 1e6 moves back to the 512 cap minus 2 to 12 random points; 4,200 s | 1.27e11 | 512 |

## Why exchanges around the record cannot reach 513

`blocking.py` reads a cap and counts, for each outside point, the disjoint cap pairs that block it. On FunSearch's
512 cap (`blocking-n8-size512.txt`): all 6,049 outside points are blocked by at least 4 pairs, 16 by exactly 4,
16 by exactly 8, the rest by 10 or more. A cap C' that contains an outside point must therefore miss at least 4 points
of the record cap C, and |C'| >= 513 then needs at least 5 new points: any larger cap differs from the record in at
least 9 points. Run b explores exactly the neighbourhood that this rules out.

## Files

- `cap.c`: the search engine.
- `cap8-a.log`, `cap8-b.log`: the two runs (size at every improvement, then every 600 s).
- `blocking.py`, `blocking-n8-size512.txt`: the blocking count and its output on the record cap.

## Reproduce

```sh
clang -O2 -o cap cap.c
# usage: cap <seconds> <seed> <out-prefix> <T-high> <T-low> <cycle, millions of moves> [start-file [restart, millions]]
./cap 4200 1 runs/a 1.0 0.3 2                        # run a, from the empty set
./cap 4200 2 runs/b 0.6 0.25 2 n8_size512.txt 1      # run b, from the record, back to it every 1e6 moves
python3 -I blocking.py n8_size512.txt
```

`n8_size512.txt` is FunSearch's file; both programs read it as published. The logs do not record the seeds or run b's
cycle length, so those two values above are examples; the temperatures, time limits and restart interval are the ones
used.
