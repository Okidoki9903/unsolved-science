#!/usr/bin/env python3
"""cert JSON -> certcheck.c input. Also checks the family arithmetic: E = 3^h+13 (low), or E = 13*3^k+1 with
3^k * (3^(m-k)+13) = E mod 3^m - 1 (high)."""
import json
import sys
c = json.load(open(sys.argv[1]))
m, fam, p, E = c["m"], c["family"], c["param"], c["E"]
N = 3 ** m - 1
if fam == "low":
    assert E == 3 ** p + 13
else:
    assert E == 13 * 3 ** p + 1 and (pow(3, p, N) * (3 ** (m - p) + 13)) % N == E % N
print(m, E, 1 if c["eq"] == "Q2" else -1)
print(" ".join(map(str, c["factor"])))
