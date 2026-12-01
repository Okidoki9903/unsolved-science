#!/usr/bin/env python3
"""Exhaustive exact check: all 2-connected graphs of maximum degree <= 3 on n vertices (nauty: geng -C -D3 n).
For each: exact chromatic polynomial (deletion-contraction, integers) and exact Schur-Cohn tests
   all zeros in |q| < 3        (expected to fail only for K4, whose zeros are 0, 1, 2, 3)
   all zeros in |q| < 29/10.
Usage: geng -C -D3 -q n | python3 exhaustive.py n [workers]   (graph6 on stdin)"""
import pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from multiprocessing import Pool
from g6 import parse_g6
from chrompoly import chromatic, _P
from schur import roots_in_disc

def job(s):
    n, E = parse_g6(s)
    p = chromatic(n, E); _P.cache_clear()
    return s, len(E), roots_in_disc(p, 3), roots_in_disc(p, "29/10"), p

if __name__ == "__main__":
    n = int(sys.argv[1]); W = int(sys.argv[2]) if len(sys.argv) > 2 else 9
    gs = sys.stdin.read().split()
    fail3, fail29 = [], []
    with Pool(W) as pool:
        for s, m, ok3, ok29, p in pool.imap_unordered(job, gs, chunksize=64):
            if not ok3: fail3.append((s, p))
            if not ok29: fail29.append((s, p))
    print(f"n={n}: {len(gs)} graphs; not in |q|<3: {len(fail3)} {[s for s,_ in fail3]}; "
          f"not in |q|<29/10: {len(fail29)} {[s for s,_ in fail29][:10]}", flush=True)
    for s, p in fail29[:10]:
        print("   ", s, p)
