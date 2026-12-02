#!/usr/bin/env python3
"""Exact re-check of a list of box certificates. Usage: python3 verify_boxes.py boxes.json"""
import json, pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from fractions import Fraction as Fr
import hb_region as R
boxes = json.load(open(sys.argv[1])); bad = 0; area = Fr(0)
for d in boxes:
    ok, _ = R.verify_box_corners(d["cert"], Fr(d["gamma_c"]), Fr(d["beta_c"]), Fr(d["w"]), Fr(d["w"]), Fr(d["mu"]), Fr(d["L"]), int(d["cert"]["h"]))
    bad += not ok; area += (2 * Fr(d["w"])) ** 2
print(f"{len(boxes)} boxes, failed exact re-verification: {bad}; total certified area (boxes may overlap): {float(area):.3e}")
sys.exit(1 if bad else 0)
