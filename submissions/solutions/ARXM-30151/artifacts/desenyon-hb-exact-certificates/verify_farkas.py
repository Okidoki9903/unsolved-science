#!/usr/bin/env python3
"""Exact re-check of a Lyapunov non-existence (Farkas) certificate. Usage: python3 verify_farkas.py farkas_last.json"""
import json, pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from fractions import Fraction as Fr
import hb_farkas as F
d = json.load(open(sys.argv[1]))
ok, checks = F.verify_farkas(d["farkas"], Fr(d["gamma"]), Fr(d["beta"]), Fr(d["mu"]), Fr(d["L"]))
print(json.dumps(checks, indent=1)); print("VERIFIED: no Lyapunov certificate of the arXiv:2502.19916 form (rho <= 1) exists" if ok else "FAILED")
sys.exit(0 if ok else 1)
