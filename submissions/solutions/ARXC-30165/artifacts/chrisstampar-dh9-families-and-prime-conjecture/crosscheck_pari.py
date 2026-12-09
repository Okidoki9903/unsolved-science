#!/usr/bin/env python3
"""Compare classify.py (FLINT) with classify_pari.py (PARI) family by family: the multiset of bad
factors (equation, character pattern, degree), identically-zero patterns, and GF(3) roots."""
import collections
import glob
import json

def load(pattern):
    out = {}
    for path in glob.glob(pattern):
        for line in open(path):
            if line.startswith("{"):
                r = json.loads(line)
                out[(r["problem"], r["family"], r["param"])] = r
    return out

def key(r):
    return (collections.Counter(json.dumps(b) for b in r["bad"]), sorted(map(json.dumps, r["identically_zero"])),
            sorted(map(json.dumps, r["f3_bad"])))

flint, pari = load("out/class_dh*_*.jsonl"), load("out/pari/class_*.jsonl")
same = [k for k in pari if k in flint and key(pari[k]) == key(flint[k])]
diff = [k for k in pari if k in flint and key(pari[k]) != key(flint[k])]
print(json.dumps({"compared": len(same) + len(diff), "agree": len(same), "disagree": diff,
                  "not_yet_in_pari": len(set(flint) - set(pari)), "pari_only": sorted(set(pari) - set(flint))}, indent=1))
