#!/usr/bin/env python3
"""Exact re-check of a history-h Lyapunov certificate (pure Python). Usage: python3 verify_lyap_h.py file.json"""
import json, pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from fractions import Fraction as Fr
import hb_lyap_h as Hh
d = json.load(open(sys.argv[1])); c = d["cert"]
ok, checks = Hh.verify_h(c, Fr(d["gamma"]), Fr(d["beta"]), Fr(d["mu"]), Fr(d["L"]), int(c["h"]))
print(json.dumps(checks, indent=1))
print(f"VERIFIED: history-{c['h']} Lyapunov certificate, rho = {c['rho']}: heavy-ball converges linearly on F_mu,L at (gamma,beta)=({d['gamma']},{d['beta']}), mu/L={d['mu']}" if ok else "FAILED")
sys.exit(0 if ok else 1)
