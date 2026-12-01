#!/usr/bin/env python3
"""Exact (pure Python, fractions) re-check of a region classification produced by run_cells.py.
Usage: python3 verify_cells.py cells.json.gz
Checks every cell certificate (cycle: 1D cycle valid at the 4 trapezoid vertices; convergence: history-h Lyapunov
certificate valid on the trapezoid), checks that the cells tile the square [1/(2NG), 1 - 1/(2NG)]^2 in (t, beta)
without overlap (if open cells are omitted: certified cells are disjoint and inside it, and the open set is the
complement), and reports exact (gamma, beta)-areas as fractions of the stability triangle (area 3)."""
import gzip, json, pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from fractions import Fraction as Fr
import hb_cells as HC

D = json.load(gzip.open(sys.argv[1], "rt"))
mu, L, NG = Fr(D["mu"]), Fr(D["L"]), int(D["NG"])
bad, A, n = 0, {"lyap": Fr(0), "cycle": Fr(0), "open": Fr(0)}, {"lyap": 0, "cycle": 0, "open": 0}
tarea = Fr(0)
for k, c in enumerate(D["cells"]):
    rect = tuple(Fr(v) for v in c["rect"])
    if c["class"] == "cycle":
        ok, msg = HC.verify_cycle_cell(c["X"], rect, mu, L)
    elif c["class"] == "lyap":
        ok, msg = HC.verify_lyap_cell(c["cert"], rect, mu, L)
    else:
        ok = HC.valid_rect(rect)
    if not ok:
        bad += 1
        print("FAILED", c["class"], c["rect"], file=sys.stderr)
    A[c["class"]] += HC.area(rect); n[c["class"]] += 1
    tarea += (rect[1] - rect[0]) * (rect[3] - rect[2])
# tiling: dyadic sub-rectangles of grid cells; same total (t,beta)-area as the covered square and pairwise disjoint
side = 1 - Fr(1, NG)
rects = sorted(tuple(Fr(v) for v in c["rect"]) for c in D["cells"])
disjoint = True
import bisect
byt = {}
for r in rects:
    byt.setdefault(r[0], []).append(r)
for r in rects:   # overlap test against rectangles with t0 in [r.t0 - 1/NG, r.t1)
    for t0 in byt:
        if t0 < r[1] and t0 > r[0] - Fr(1, NG):
            for s in byt[t0]:
                if s is not r and s[0] < r[1] and r[0] < s[1] and s[2] < r[3] and r[2] < s[3]:
                    disjoint = False
full = tarea == side * side
if "open_cells" in D:   # open cells omitted: they are the complement of the certified cells in the covered square
    hh = Fr(1, 2 * NG)
    A["open"] = HC.area((hh, 1 - hh, hh, 1 - hh)) - A["lyap"] - A["cycle"]
    full = tarea <= side * side
tiles = disjoint and full and all(r[1] - r[0] <= Fr(1, NG) and r[3] - r[2] <= Fr(1, NG) for r in rects) and all(Fr(1, 2 * NG) <= r[0] and r[1] <= 1 - Fr(1, 2 * NG)
                                                   and Fr(1, 2 * NG) <= r[2] and r[3] <= 1 - Fr(1, 2 * NG) for r in rects)
cov = sum(A.values(), Fr(0))
print(f"cells: {n}; exact re-verification failures: {bad}; disjoint tiling of the covered square: {tiles}")
print(f"(gamma,beta)-area / 3:  convergent {float(A['lyap']/3):.6f}   cycling {float(A['cycle']/3):.6f}   "
      f"open {float(A['open']/3):.6f}   (covered region = {float(cov/3):.6f} of the triangle)")
print("exact areas:", {k: str(v) for k, v in A.items()})
sys.exit(1 if bad or not tiles else 0)
