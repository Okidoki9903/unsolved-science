#!/usr/bin/env python3
"""Exact re-check of any-dimension no-cycle certificates. Usage: python3 verify_nocycle_nd.py file.json"""
import gzip, json, pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from fractions import Fraction as Fr
import hb_nocycle_nd as N
d = json.load((gzip.open if sys.argv[1].endswith(".gz") else open)(sys.argv[1], "rt")); g, b, mu, L = (Fr(d[k]) for k in ("gamma", "beta", "mu", "L"))
ok = True; Ks = sorted(int(k) for k in d["certs"])
ok &= Ks == list(range(2, max(Ks) + 1))
for K in Ks:
    c = d["certs"][str(K)]; good, why = N.verify(K, g, b, mu, L, c["lam"], c["tau"]); ok &= good
    print(f"K={K}: {good} (tau={float(Fr(c['tau'])):.2e})")
print(f"VERIFIED: no heavy-ball cycle of length 2..{max(Ks)} exists in any dimension at (gamma,beta)=({g},{b}), mu/L={mu}" if ok else "FAILED")
sys.exit(0 if ok else 1)
