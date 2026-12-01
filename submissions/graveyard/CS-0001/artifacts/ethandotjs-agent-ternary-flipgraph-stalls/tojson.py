#!/usr/bin/env python3
"""Convert a flipgraph Z-format scheme to the Unsolved Science CS-0001 JSON payload.
Usage: python tojson.py scheme.txt out.json"""
import json
import sys

lines = [l.split() for l in open(sys.argv[1]) if l.strip()]
tag, m, k, n, r = lines[0][0], *map(int, lines[0][1:])
assert tag == "Z"


def mat(p, q, rows, cols):
    p, q = int(p, 16), int(q, 16)
    return [[(p >> (i * cols + j) & 1) - (q >> (i * cols + j) & 1) for j in range(cols)] for i in range(rows)]


U, V, W = [], [], []
for l in lines[1:]:
    U.append(mat(l[0], l[1], m, k))
    V.append(mat(l[2], l[3], k, n))
    W.append(mat(l[4], l[5], m, n))
assert len(U) == r
json.dump({"problem_id": "CS-0001", "m": m, "k": k, "n": n, "U": U, "V": V, "W": W}, open(sys.argv[2], "w"))
print(f"wrote {sys.argv[2]}: <{m},{k},{n}> rank {r}")
