#!/usr/bin/env python3
"""Refine the 'open' cells of a run_cells.py output by EXTRA more quadtree levels. Usage: refine_cells.py IN.json.gz EXTRA OUT.json.gz"""
import gzip, json, sys, warnings
from fractions import Fraction as Fr
from multiprocessing import Pool
import hb_cells as HC
import run_cells as RC   # reuses try_rect (MU is read from argv there, so set argv before import)

def job(c):
    out, stack = [], [(tuple(Fr(v) for v in c["rect"]), 0)]
    while stack:
        rect, dep = stack.pop()
        r = RC.try_rect(rect, "lyap", None)
        if r:
            out.append({"rect": [str(v) for v in rect], **r})
        elif dep < EXTRA:
            stack += [(s, dep + 1) for s in HC.split(rect)]
        else:
            out.append({"rect": [str(v) for v in rect], "class": "open"})
    return out

IN, EXTRA, OUT = sys.argv[1], int(sys.argv[2]), sys.argv[3]
if __name__ == "__main__":
    D = json.load(gzip.open(IN, "rt"))
    keep = [c for c in D["cells"] if c["class"] != "open"]
    todo = [c for c in D["cells"] if c["class"] == "open"]
    with Pool(9) as p:
        res = p.map(job, todo, chunksize=2)
    cells = keep + [c for r in res for c in r]
    A = {k: sum((HC.area(c["rect"]) for c in cells if c["class"] == k), Fr(0)) for k in ("lyap", "cycle", "open")}
    json.dump({**D, "cells": cells}, gzip.open(OUT, "wt"))
    print({k: len([c for c in cells if c["class"] == k]) for k in A}, {k: float(v / 3) for k, v in A.items()})
