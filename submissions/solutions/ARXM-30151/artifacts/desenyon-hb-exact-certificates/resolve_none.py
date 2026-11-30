import json, sys, warnings
from fractions import Fraction as Fr
from multiprocessing import Pool
import hb_cycles_nd as ND, hb_lyapunov as H
MU = Fr(1, 100); KND = int(sys.argv[1])
def rank_exact(W):
    A = [r[:] for r in W]; n = len(A); rk = 0; cols = list(range(n)); rows = list(range(n))
    for c in range(n):
        p = next((i for i in range(rk, n) if A[i][c] != 0), None)
        if p is None: continue
        A[rk], A[p] = A[p], A[rk]
        for i in range(n):
            if i != rk and A[i][c] != 0:
                f = A[i][c] / A[rk][c]; A[i] = [a - f * b for a, b in zip(A[i], A[rk])]
        rk += 1
    return rk
def go(x):
    warnings.filterwarnings("ignore")
    if x["class"] != "none": return x
    g, b = Fr(x["gamma"]), Fr(x["beta"]); best = None
    for K in range(2, KND + 1):
        c, m = ND.find_nd(K, g, b, MU, Fr(1))
        if m is not None: best = m if best is None else max(best, m)
        if c:
            W = [[Fr(v) for v in r] for r in c["W"]]
            return {"gamma": x["gamma"], "beta": x["beta"], "class": "cycle", "kind": "nd-gram", "K": K,
                    "rank": rank_exact(W), "W": c["W"], "f": c["f"]}
    return {**x, "nd_best_margin": best, "nd_Kmax": KND}
if __name__ == "__main__":
    warnings.filterwarnings("ignore")
    m = json.load(open("map50.json"))
    with Pool(9) as p: m2 = p.map(go, m, chunksize=16)
    json.dump(m2, open("map50.json", "w"))
    for x in m2:
        if x.get("kind") == "nd-gram": print("nd cycle", x["gamma"], x["beta"], "K", x["K"], "rank", x["rank"])
    print("still none:", [(x["gamma"], x["beta"], round(x["nd_best_margin"], 6)) for x in m2 if x["class"] == "none"])
