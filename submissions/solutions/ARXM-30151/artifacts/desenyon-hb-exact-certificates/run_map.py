#!/usr/bin/env python3
"""Full exact classification of a (gamma, beta) grid for HB on F_{mu,L} (L = 1).
Per point, in order: exact Lyapunov certificate (rho = 9999/10000) -> exact 1D rotation-type cycle (K <= K1)
-> exact 1D cycle, exhaustive orderings (K <= KEX) -> exact any-dimension cycle via Gram SDP (K <= KND).
Usage: python run_map.py MU NG out.json [K1 KEX KND]"""
import itertools
import json
import sys
import warnings
from collections import Counter
from fractions import Fraction as Fr
from multiprocessing import Pool

import hb_cycles as C
import hb_cycles_nd as ND
import hb_lyapunov as H

MU = Fr(sys.argv[1]); NG = int(sys.argv[2]); OUT = sys.argv[3]
K1, KEX, KND = (int(v) for v in (sys.argv[4:7] if len(sys.argv) > 6 else (40, 7, 16)))
RHO = Fr(9999, 10000)


def classify(gb):
    warnings.filterwarnings("ignore")
    g, b = gb
    base = {"gamma": str(g), "beta": str(b)}
    try:
        c = H.certify(g, b, MU, Fr(1), RHO)
    except Exception:
        c = None
    if c:
        return {**base, "class": "lyap", "cert": c}
    r = C.find_cycle(g, b, MU, Fr(1), Kmax=K1)
    if r:
        return {**base, "class": "cycle", "kind": "1d-rotation", "K": r[0], "X": [str(v) for v in r[2]]}
    for K in range(2, KEX + 1):
        for rest in itertools.permutations(range(1, K)):
            order = (0,) + rest
            Xf = C.lp_cycle(K, order, float(g), float(b), float(MU), 1.0)
            if Xf is not None:
                X = C.exact_from_float(Xf, K, order, g, b, MU, Fr(1))
                if X:
                    return {**base, "class": "cycle", "kind": "1d-exhaustive", "K": K, "X": [str(v) for v in X]}
    best = None
    for K in range(2, KND + 1):
        cert, m = ND.find_nd(K, g, b, MU, Fr(1))
        if m is not None:
            best = max(best, m) if best is not None else m
        if cert:
            return {**base, "class": "cycle", "kind": "nd-gram", "K": K, "W": cert["W"], "f": cert["f"]}
    return {**base, "class": "none", "nd_best_margin": best}


if __name__ == "__main__":
    warnings.filterwarnings("ignore")
    pts = [(Fr(j, NG) * 2 * (1 + Fr(i, NG)), Fr(i, NG)) for i in range(1, NG) for j in range(1, NG)]
    with Pool(9) as pool:
        res = pool.map(classify, pts, chunksize=2)
    json.dump(res, open(OUT, "w"))
    print(Counter(r["class"] for r in res), Counter(r.get("kind") for r in res if r["class"] == "cycle"))
