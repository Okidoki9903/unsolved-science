#!/usr/bin/env python3
"""Write a DH8 certificate with PARI (no FLINT): certify_pari.py <low|high> <param> <m> -> out/cert_dh8_<fam><param>_m<m>_pari.json"""
import json
import sys
import cypari2
pari = cypari2.Pari(); pari.allocatemem(8 * 10**9)
fam, p, m = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
E = 3 ** p + 13 if fam == "low" else 13 * 3 ** p + 1
for eq, s in (("Q2", "+"), ("Q3", "-")):
    M = pari.factormod(pari(f"Mod(1,3)*((x+1)^{E} {s} (x^{E}+1))"))
    for i in range(int(pari.matsize(M)[0])):
        f = M[i, 0]
        if int(pari.poldegree(f)) == m:
            coeffs = [int(pari.lift(pari.polcoef(f, j))) for j in range(m + 1)]
            out = f"out/cert_dh8_{fam}{p}_m{m}_pari.json"
            json.dump({"problem": "dh8", "family": fam, "param": p, "m": m, "E": E, "eq": eq, "factor": coeffs,
                       "source": "PARI factormod"}, open(out, "w"))
            print(out); sys.exit(0)
print("no factor of degree", m); sys.exit(1)
