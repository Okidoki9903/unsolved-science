#!/usr/bin/env python3
"""Exact REGION classification of the HB stability triangle (adaptive quadtree over a grid map).
Usage: run_cells.py MAP.json[.gz] MU NG DEPTH OUT.json
Each grid cell is tried as a convergence cell (history h = 1, then 2) or a cycle cell (1D cycle, seeded by the grid point's
cycle if any); unresolved cells are split into 4 up to DEPTH times."""
import gzip, json, sys, warnings
from fractions import Fraction as Fr
from multiprocessing import Pool
import hb_cells as HC
if __name__ == "__main__":
    MAP, MU, NG, DEPTH, OUT = sys.argv[1], Fr(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
elif len(sys.argv) > 5:  # multiprocessing worker of run_cells.py itself (spawn re-imports this module)
    MU = Fr(sys.argv[2])
else:  # imported by refine_cells.py: MU from its input file
    MU = Fr(json.load(gzip.open(sys.argv[1], "rt"))["mu"])

def try_rect(rect, hint, X0):
    warnings.filterwarnings("ignore")
    order = ("cyc", "lyap") if hint == "cycle" else ("lyap", "cyc")
    for kind in order:
        if kind == "lyap":
            for h in (1, 2):
                try:
                    r = HC.certify_lyap_cell(rect, MU, Fr(1), h=h)
                except Exception:
                    r = None
                if r:
                    return {"class": "lyap", **r}
        else:
            r = HC.certify_cycle_cell(rect, MU, Fr(1), X0=X0, Kmax=24)
            if r:
                return {"class": "cycle", **r}
    return None

def job(d):
    b = Fr(d["beta"]); g = Fr(d["gamma"]); i = int(b * NG); j = int(g / (2 * (1 + b)) * NG)
    hint = d["class"]; X0 = d.get("X")
    out, stack = [], [(HC.grid_rect(i, j, NG), 0)]
    while stack:
        rect, dep = stack.pop()
        r = try_rect(rect, hint, X0)
        if r:
            out.append({"rect": [str(v) for v in rect], **r})
        elif dep < DEPTH:
            stack += [(s, dep + 1) for s in HC.split(rect)]
        else:
            out.append({"rect": [str(v) for v in rect], "class": "open"})
    return out

if __name__ == "__main__":
    m = json.load(gzip.open(MAP) if MAP.endswith(".gz") else open(MAP))
    with Pool(9) as p:
        res = p.map(job, m, chunksize=4)
    cells = [c for r in res for c in r]
    A = {k: sum((HC.area(c["rect"]) for c in cells if c["class"] == k), Fr(0)) for k in ("lyap", "cycle", "open")}
    json.dump({"mu": str(MU), "NG": NG, "L": "1", "cells": cells}, gzip.open(OUT, "wt"))
    print({k: len([c for c in cells if c["class"] == k]) for k in A}, {k: float(v / 3) for k, v in A.items()})
