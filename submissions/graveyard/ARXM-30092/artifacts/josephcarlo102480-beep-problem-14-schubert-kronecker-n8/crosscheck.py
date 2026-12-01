"""Recompute every Upsilon in a kron result file with the independent Macdonald-identity code
(macdonald.py) and compare with the C++ transition-formula values. usage: crosscheck.py FILE k"""
import sys
from macdonald import ups
f, k = sys.argv[1], int(sys.argv[2])
bad = 0; n_rows = 0
for line in open(f):
    ws, uw, uk, p = line.split()[:4]
    w = [int(x) for x in ws.strip(',').split(',')] if ',' in ws else [int(c) for c in ws]
    K = [k*(w[i]-1)+a for i in range(len(w)) for a in range(1, k+1)]
    a, b = ups(w), ups(K)
    n_rows += 1
    if a != int(uw) or b != int(uk) or int(p) != a**(k*k): bad += 1; print("MISMATCH", line.strip(), a, b)
print(f"{f}: {n_rows} rows re-derived independently, mismatches={bad}")
