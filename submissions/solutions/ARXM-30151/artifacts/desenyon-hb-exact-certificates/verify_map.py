#!/usr/bin/env python3
"""Re-verify every certificate in a map file with exact rational arithmetic only (no numpy/scipy/cvxpy).
Lyapunov certificates, 1D cycles, and any-dimension Gram cycles. Usage: python3 verify_map.py map50.json MU"""
import gzip, json, pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from collections import Counter
from fractions import Fraction as Fr
import hb_cycles as C, hb_cycles_nd as ND, hb_lyapunov as H, hb_lyap_h as Hh
res = json.load((gzip.open if sys.argv[1].endswith(".gz") else open)(sys.argv[1], "rt")); mu = Fr(sys.argv[2]); bad = 0; cnt = Counter()
for x in res:
    g, b = Fr(x["gamma"]), Fr(x["beta"])
    if x["class"] == "lyap":
        ok, _ = H.verify_lyapunov(x["cert"], g, b, mu, Fr(1))
    elif x["class"] == "lyap_h":
        ok, _ = Hh.verify_h(x["cert"], g, b, mu, Fr(1), int(x["cert"]["h"]))
    elif x["class"] == "cycle" and "W" in x:
        ok, _ = ND.verify_nd(x["K"], g, b, mu, Fr(1), x["W"], x["f"])
    elif x["class"] == "cycle":
        ok, _ = C.verify_cycle([Fr(v) for v in x["X"]], g, b, mu, Fr(1))
    else:
        ok = True
    cnt[x["class"] + ("/" + x.get("kind", "") if x["class"] == "cycle" else ("/h=" + str(x["cert"]["h"]) if x["class"] == "lyap_h" else ""))] += 1; bad += (not ok)
print(dict(cnt), "failed exact re-verification:", bad)
sys.exit(1 if bad else 0)
