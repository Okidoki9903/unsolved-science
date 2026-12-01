"""For each history-h cell of a map (cells the one-step family missed), certify the largest robust box around it
(half-width up to 1/64) with a single history-h certificate. Writes boxes_<tag>.json (each box exactly verified)."""
import json, sys, warnings, gzip
from fractions import Fraction as Fr
from multiprocessing import Pool
import hb_region as R
MU = Fr(sys.argv[1]); MAPF = sys.argv[2]; OUT = sys.argv[3]
def go(x):
    warnings.filterwarnings("ignore")
    gc, bc = Fr(x["gamma"]), Fr(x["beta"]); h = int(x["cert"]["h"])
    best = None
    for hh in sorted({h, h + 1}):
        w = Fr(1, 2 ** 12)
        while w <= Fr(1, 64):
            c, ch = R.certify_box_robust(gc, bc, w, MU, Fr(1), hh, Fr(9999, 10000))
            if c is None: break
            if best is None or w > Fr(best["w"]):
                best = {"gamma_c": str(gc), "beta_c": str(bc), "w": str(w), "mu": str(MU), "L": "1", "cert": c}
            w *= 2
    return best
if __name__ == "__main__":
    m = json.load((gzip.open if MAPF.endswith(".gz") else open)(MAPF, "rt"))
    cells = [x for x in m if x["class"] == "lyap_h"]
    with Pool(9) as p: res = p.map(go, cells, chunksize=1)
    boxes = [r for r in res if r]
    json.dump(boxes, open(OUT, "w"))
    print(f"{len(boxes)}/{len(cells)} history-h cells covered by exactly certified boxes; half-widths:",
          sorted(set(b["w"] for b in boxes)))
