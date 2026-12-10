#!/usr/bin/env python3
"""Compare brute-force Q2/Q3 results (out/dh*_m*.txt) with family predictions (out/class_*.jsonl)."""
import glob, json, collections
fam = {}
for f in glob.glob("out/class_*.jsonl"):
    for line in open(f):
        d = json.loads(line); fam[(d["problem"], d["family"], d["param"])] = d

def predict(d, m):
    if d["identically_zero"] or d["f3_bad"]:
        return False
    return not any(x % 2 == 1 and m % x == 0 for x in d["bad_degrees"])

stat = collections.Counter(); bad = []
for f in sorted(glob.glob("out/dh*_m*.txt")):
    prob = f.split("/")[-1].split("_")[0]
    for line in open(f):
        m, h, e, even, notc1, cs, q2, q3, opt = map(int, line.split())
        truth = (q2 == 0 and q3 == 0)
        for key in ((prob, "low", h), (prob, "high", m - h)):
            if key in fam:
                p = predict(fam[key], m)
                stat[(prob, key[1], p == truth)] += 1
                if p != truth: bad.append((prob, m, h, key[1], q2, q3, p))
print(dict(stat)); print("mismatches:", bad[:20])
