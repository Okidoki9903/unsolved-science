#!/usr/bin/env python3
"""Second-library re-run of classify.py: same reduction, but factoring and character tests in PARI/GP
(cypari2), not FLINT. Usage and output fields match classify.py; only "bad", "bad_degrees",
"identically_zero" and "f3_bad" are compared by crosscheck_pari.py.
"""
import json
import sys
import time

import cypari2

pari = cypari2.Pari()
pari.allocatemem(16 * 10**9)


def poly(expr):
    return pari(f"Mod(1,3)*({expr})")


def charpair(f, d):
    q = (3 ** d - 1) // 2
    fx = pari("Mod")(pari("Mod(1,3)*x"), f) ** q
    fx1 = pari("Mod")(pari("Mod(1,3)*(x+1)"), f) ** q
    def to(v):
        v = pari.lift(pari.lift(v))
        if pari.poldegree(v) > 0 or v == 0:
            return 0
        return 1 if int(v) == 1 else -1
    return to(fx), to(fx1)


def factors(P):
    M = pari.factormod(P)  # P has Mod(1,3) coefficients; rows are [factor, multiplicity]
    return [M[i, 0] for i in range(int(pari.matsize(M)[0]))]


def root_of_linear(f):
    c0 = int(pari.lift(pari.polcoef(f, 0)))
    c1 = int(pari.lift(pari.polcoef(f, 1)))
    return (-c0 * pow(c1, -1, 3)) % 3


def analyse(problem, fam, p):
    res = {"problem": problem, "family": fam, "param": p, "bad": [], "identically_zero": [], "f3_bad": []}
    t0 = time.time()
    if problem == "dh8":
        E = 3 ** p + 13 if fam == "low" else 13 * 3 ** p + 1
        res["E"] = E
        for eq, s in (("Q2", "+"), ("Q3", "-")):
            P = poly(f"(x+1)^{E} {s} (x^{E}+1)")
            if P == 0:
                res["identically_zero"].append(eq); continue
            for f in factors(P):
                d = int(pari.poldegree(f))
                if d == 1:
                    r = root_of_linear(f)
                    if (eq == "Q2" and r == 1) or (eq == "Q3" and r == 0):
                        continue
                    res["f3_bad"].append([eq, r]); continue
                res["bad"].append([eq, None, d])
    else:
        if fam == "low":
            T = 3 ** (p + 1)
            mk = lambda s0, s1, sg: f"{s1}*(x+1)^2*(x^{T}+1) + {sg}*({s0}*x^2*x^{T}+1)"  # noqa: E731
        else:
            t = 2 * 3 ** (p - 1) + 1
            mk = lambda s0, s1, sg: f"{s1}*(x+1)^{t} + {sg}*({s0}*x^{t}+1)"  # noqa: E731
        for eq, sg in (("Q2", 1), ("Q3", -1)):
            for s0 in (1, -1):
                for s1 in (1, -1):
                    P = poly(mk(s0, s1, sg))
                    if P == 0:
                        res["identically_zero"].append([eq, s0, s1]); continue
                    for f in factors(P):
                        d = int(pari.poldegree(f))
                        if d == 1:
                            r = root_of_linear(f)
                            if r in (0, 2):
                                continue
                            if (s0, s1) == (1, -1) and eq == "Q3":
                                res["f3_bad"].append([eq, r])
                            continue
                        if charpair(f, d) == (s0, s1):
                            res["bad"].append([eq, [s0, s1], d])
    res["bad_degrees"] = sorted({b[2] for b in res["bad"]})
    res["seconds"] = round(time.time() - t0, 2)
    return res


if __name__ == "__main__":
    problem, fam = sys.argv[1], sys.argv[2]
    for p in map(int, sys.argv[3:]):
        print(json.dumps(analyse(problem, fam, p)), flush=True)
