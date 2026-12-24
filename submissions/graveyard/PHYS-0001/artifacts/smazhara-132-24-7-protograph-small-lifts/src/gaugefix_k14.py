#!/usr/bin/env python3
"""Gauge-fixing test for the [[72,14,6]] payloads: is there a CSS code T with weight-<=6 generators,
stabiliser spaces containing those of the payload, k >= 12 and no logical of weight <= 6?
Prints the number of weight-<=6 logical words and classes per sector, then the decision of indep.decide
(hits = number of closed pairs with dim A_X + dim A_Z <= K - 12)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep
from jlib import load, classes
for p in sys.argv[1:]:
    HX, HZ, n = load(p)
    K, CZ, CX = classes(HX, HZ, n)
    tag = p.split("/")[-1]
    print(tag, "K", K, "Zwords", sum(map(len, CZ.values())), "Zclasses", len(CZ), "Xwords", sum(map(len, CX.values())),
          "Xclasses", len(CX), "minwZ", min(bin(w).count("1") for ws in CZ.values() for w in ws),
          "minwX", min(bin(w).count("1") for ws in CX.values() for w in ws), flush=True)
    indep.decide(HX, HZ, n, 12, tag)
