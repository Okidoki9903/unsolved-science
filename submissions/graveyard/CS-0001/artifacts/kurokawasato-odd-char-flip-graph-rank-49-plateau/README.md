# 4x4 matrix multiplication, rank 47 in characteristic 0: flip-graph search in odd characteristic

Result: no scheme below rank 49 over GF(3), GF(5) or GF(7). The two known rank-48 schemes, taken mod 5, never reduced
and never led to a third rank-48 scheme. Budget: 11 single-core walkers, 26 to 27 Nov 2026, 18.5 core-hours,
5.29e10 flips. Nothing reached rank 47, so nothing was lifted.

## Why odd characteristic

A rank-47 scheme over Q (or a number field) reduces to a rank-47 scheme mod almost every prime, so it must show up
in odd characteristic. GF(2) cannot see schemes that need 1/2, which both known rank-48 schemes do, and the GF(2)
rank-47 schemes do not lift: with `lift.c`, the published scheme `4x4x4_47_mod_2_166` (gsidebottom/mat_mul) fails at
the first Hensel step, mod 4, so it is not the image of any 2-adic scheme.

## Walkers

| Walker | p | Start rank | Best rank | Reached at (s) | Run time (s) | Flips | Plus transitions | Pool sizes at the end |
|---|---|---|---|---|---|---|---|---|
| p2-std | 2 | 64 | 49 | 235 | 9788 | 6.92e+09 | 1.6e+08 | 49:4000 50:1 51:1 52:1 53:2560 |
| p3-s49 | 3 | 49 | 49 | - | 11169 | 7.37e+09 | 6.4e+07 | 49:4000 50:0 51:0 52:0 53:0 |
| p3-std-noplus | 3 | 64 | 58 | 993 | 1441 | 1.69e+09 | 0.0e+00 | 58:3 59:2 60:50 61:4 62:5 |
| p3-std-x2 | 3 | 64 | 55 | 3208 | 3301 | 4.13e+09 | 1.7e+05 | 55:4000 56:4000 57:510 58:4000 59:579 |
| p3-std | 3 | 64 | 54 | 5306 | 11165 | 1.34e+10 | 1.3e+05 | 54:4000 55:4000 56:205 57:1704 58:4000 |
| p3-std30k | 3 | 64 | 56 | 2263 | 3421 | 3.93e+09 | 1.3e+05 | 56:4000 57:4000 58:3155 59:245 60:54 |
| p3-z2l49 | 3 | 49 | 49 | - | 7686 | 5.22e+09 | 4.6e+07 | 49:4000 50:0 51:0 52:0 53:0 |
| p5-48 | 5 | 48 | 48 | - | 1322 | 5.87e+08 | 1.4e+07 | 48:2 49:0 50:0 51:0 52:0 |
| p5-s49 | 5 | 49 | 49 | - | 3423 | 1.94e+09 | 2.7e+06 | 49:4000 50:0 51:0 52:0 53:0 |
| p5-z2l49 | 5 | 49 | 49 | - | 2703 | 1.61e+09 | 2.2e+06 | 49:4000 50:0 51:0 52:0 53:0 |
| p7-s49 | 7 | 49 | 49 | - | 11151 | 6.12e+09 | 2.2e+06 | 49:4000 50:0 51:0 52:0 53:0 |

`std` starts from the standard algorithm (rank 64), `s49` from Strassen's algorithm on 2x2 blocks, `z2l49` from
rank-49 schemes found by a GF(2) walk and lifted exactly to Q (36 usable mod 3, 39 mod 5), `48` from AlphaEvolve's
rank-48 scheme (over Z[1/2, i]) and the rational Dumas-Pernet-Sedoglavic scheme, both mod 5. Pools hold up to 4,000
distinct schemes per rank. `p2-std` is a GF(2) calibration walker.

## Files

- `flip.c`: flip-graph walk over GF(p), p prime below 16: Kauers-Moosbauer flips with a look-ahead on the multiplier,
  reductions (terms sharing a factor whose other factors are dependent), plus transitions when a walk stalls, and
  restarts from per-rank pools. Every scheme is checked against all 4,096 Brent equations mod p when it is loaded,
  saved or reported. Uses NEON, so it builds on Apple silicon or other arm64.
- `lift.c`: Hensel lifting from GF(p) to Z/p^K by Gauss-Jordan elimination of the Jacobian mod p.
- `rat.py`: rational reconstruction of a lifted scheme and an exact check of every Brent equation over Q.
- `schemes.py`: exact arithmetic over Q and Q(i), the standard and Strassen schemes, readers for PLinOpt `.sms` files
  and AlphaEvolve's notebook, and the exact Brent check.
- `mkstarts.py`: writes the starting schemes and their images mod p.
- `starts/`: the standard and Strassen starts mod 3, 5 and 7, and the lifted rank-49 schemes (exact, and mod 3 and 5).
  The rank-48 starts are not included; `mkstarts.py` builds them from the public PLinOpt and AlphaEvolve files.
- `logs/<walker>/log-<seed>.txt`: one log per walker. The first line holds the walk settings, then a line every 60
  seconds (flips, walks, plus transitions, reductions, best rank, pool sizes).
- `summary.py`, `summary.md`: the table above; `python3 -I summary.py logs` rebuilds it from the logs.

## Reproduce

```sh
clang -O3 -mcpu=native -o flip flip.c && clang -O3 -mcpu=native -o lift lift.c
mkdir -p runs
./flip -o runs/p3-std    -T 11160 -M 3000 -p 3 -i starts/standard64.p3.txt -s 101 -l 100000 -x 1 -L 50000 -S 50
./flip -o runs/p3-std30k -T 3420  -M 3000 -p 3 -i starts/standard64.p3.txt -s 102 -l 30000 -x 1 -L 20000 -S 50 -k 200
./flip -o runs/p3-s49    -T 11160 -M 3000 -p 3 -i starts/strassen49.p3.txt -s 201 -l 2000000 -x 2 -L 20000 -S 48
./flip -o runs/p5-s49    -T 3420  -M 3000 -p 5 -i starts/strassen49.p5.txt -s 301 -l 2000000 -x 2 -L 50000 -S 48
./flip -o runs/p7-s49    -T 11160 -M 3000 -p 7 -i starts/strassen49.p7.txt -s 501 -l 2000000 -x 2 -L 50000 -S 48
python3 -I summary.py runs
```

The other walkers use the same binary with the settings in the first line of their logs: `p3-z2l49` and `p5-z2l49`
start from `starts/z2lift49.p3.txt` and `.p5.txt`, `p5-48` from both rank-48 schemes mod 5, `p2-std` from the
standard algorithm mod 2. `-T` is the wall-clock limit in seconds, set here to each walker's run time in the table.
A hit would be written as `rank-le-<r>-<seed>.txt`, lifted with `./lift <file> 0 > lifted.txt`, reconstructed
and checked exactly over Q with `python3 -I rat.py lifted.txt scheme.json`, then with the CS-0001 verifier.
