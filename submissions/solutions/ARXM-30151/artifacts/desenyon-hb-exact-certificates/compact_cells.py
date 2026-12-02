#!/usr/bin/env python3
"""Shrink a run_cells/refine_cells output: compact exact repair of every Lyapunov certificate (re-verified exactly),
open cells dropped (they are the complement of the certified tiling). Usage: compact_cells.py IN.json.gz OUT.json.gz"""
import gzip, json, pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from fractions import Fraction as Fr
from multiprocessing import Pool
import hb_cells as HC
D = json.load(gzip.open(sys.argv[1], "rt")); MU = Fr(D["mu"]); L = Fr(D["L"])

def job(c):
    if c["class"] != "lyap":
        return c
    r = tuple(Fr(v) for v in c["rect"])
    for den in (10**5, 10**6, 10**8):
        n = HC.compact_cert(c["cert"], r, MU, L, den)
        if n is not None and HC.verify_lyap_cell(n, r, MU, L)[0]:
            return {**c, "cert": n}
    return c

if __name__ == "__main__":
    todo = [c for c in D["cells"] if c["class"] != "open"]
    with Pool(9) as p:
        cells = p.map(job, todo, chunksize=64)
    json.dump({**D, "cells": cells, "open_cells": "omitted: complement of the certified cells in the covered square"},
              gzip.open(sys.argv[2], "wt", compresslevel=9), separators=(",", ":"))
