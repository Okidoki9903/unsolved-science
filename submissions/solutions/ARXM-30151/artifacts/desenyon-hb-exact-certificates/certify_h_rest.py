import gzip
import json, sys, warnings
from fractions import Fraction as Fr
from multiprocessing import Pool
import hb_lyap_h as Hh
MU = Fr(sys.argv[1]); MAPF = sys.argv[2]
def go(x):
    warnings.filterwarnings("ignore")
    g, b = Fr(x["gamma"]), Fr(x["beta"])
    for h in (4, 5, 6):
        for rho in (Fr(9999, 10000), Fr(99999, 100000)):
            try: c = Hh.certify_h(g, b, MU, Fr(1), h, rho)
            except Exception: c = None
            if c: return {"gamma": x["gamma"], "beta": x["beta"], "class": "lyap_h", "h": h, "cert": c}
    st = {h: Hh.search_h(g, b, MU, Fr(1), h, Fr(99999, 100000))[1] for h in (4, 6)}
    return {**x, "h_margins": st}
if __name__ == "__main__":
    m = json.load((gzip.open if MAPF.endswith(".gz") else open)(MAPF, "rt")); idx = [i for i, x in enumerate(m) if x["class"] == "none"]
    with Pool(5) as p: res = p.map(go, [m[i] for i in idx], chunksize=1)
    for i, r in zip(idx, res): m[i] = r
    json.dump(m, (gzip.open if MAPF.endswith(".gz") else open)(MAPF, "wt"))
    for r in res: print(r["gamma"], r["beta"], r["class"], r.get("h"), r.get("h_margins"))
