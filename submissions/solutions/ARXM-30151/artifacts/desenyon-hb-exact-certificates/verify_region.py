#!/usr/bin/env python3
"""Exact re-check of a BOX certificate: one history-h Lyapunov certificate valid for every (gamma, beta) in the box.
Pure Python (fractions). Usage: python3 verify_region.py box.json"""
import json, pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from fractions import Fraction as Fr
import hb_region as R
d = json.load(open(sys.argv[1]))
ok, ch = R.verify_box_corners(d["cert"], Fr(d["gamma_c"]), Fr(d["beta_c"]), Fr(d["w"]), Fr(d["w"]), Fr(d["mu"]), Fr(d["L"]), int(d["cert"]["h"]))
print(json.dumps(ch, indent=1))
print(f"VERIFIED: heavy-ball converges linearly (V_(t+1) <= {d['cert']['rho']} V_t) for EVERY (gamma,beta) in [{d['gamma_c']} +- {d['w']}] x [{d['beta_c']} +- {d['w']}], mu/L = {d['mu']}" if ok else "FAILED")
sys.exit(0 if ok else 1)
