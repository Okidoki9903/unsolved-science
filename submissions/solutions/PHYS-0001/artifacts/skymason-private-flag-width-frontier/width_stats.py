"""Reaggregate independently seeded physical blocks from the width experiment."""
import argparse
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import re
from statistics import NormalDist

HERE=Path(__file__).resolve().parent
Z95=NormalDist().inv_cdf(.975)


def wilson(k, n):
    """Two-sided Wilson score interval without continuity correction."""
    p = k/n
    z2 = Z95**2
    divisor = 1+z2/n
    center = (p+z2/(2*n))/divisor
    radius = Z95*math.sqrt(p*(1-p)/n+z2/(4*n*n))/divisor
    return [0.0 if k == 0 else center-radius, 1.0 if k == n else center+radius]


def newcombe(k1, n1, k2, n2):
    """Newcombe method 10 for independent p1-p2, with Wilson component limits."""
    p1, p2 = k1/n1, k2/n2
    l1, u1 = wilson(k1, n1)
    l2, u2 = wilson(k2, n2)
    return [max(-1.0, p1-p2-math.hypot(p1-l1, u2-p2)),
            min(1.0, p1-p2+math.hypot(u1-p1, p2-l2))]


def fisher(k1, n1, k2, n2):
    """Exact probability-ordered Fisher test, including equal-probability ties."""
    failures = k1+k2
    successes = n1+n2-failures

    def mass(x):
        return math.comb(failures, x)*math.comb(successes, n1-x)

    observed = mass(k1)
    weights = (mass(x) for x in range(max(0, n1-successes), min(n1, failures)+1))
    return Fraction(sum(w for w in weights if w <= observed), math.comb(n1+n2, n1))


def adjust_holm(rows):
    largest = Fraction(0)
    for index, row in enumerate(sorted(rows, key=lambda r: r["_fisher"])):
        p = row.pop("_fisher")
        largest = max(largest, min(Fraction(1), (len(rows)-index)*p))
        row["fisher_two_sided_p"] = float(p)
        row["holm_adjusted_p"] = float(largest)
        row["holm_reject_0_05"] = largest <= Fraction(1, 20)


def checks(cells,design):
    lookup={}
    used=set()
    seen_hashes={k:set() for k in ("detector_sha256","logical_sha256","terminal_sha256")}
    for row in cells:
        lag,b,p=(row[k] for k in ("lag","basis","p"))
        i=design["probabilities"].index(p)
        key=lag,b,p
        assert lag in design["lags"] and b in design["bases"] and key not in lookup
        assert (row["rounds"],row["n"],row["k"])==(design["rounds"],1650,334)
        assert len(row["banks"])==len(design["bank_starts"])
        res=row["resources"]
        assert res["physical_wires"]=={6:15,8:13,10:11}[lag]*330
        assert res["round_clocks"]==lag+12 and res["cnots_per_round"]==13200
        assert res["data_idle_clocks_per_round"]==330*(5*(lag+12)-24)
        f=total=0
        for bank,start in zip(row["banks"],design["bank_starts"]):
            expected=start+1000*lag+100*int(b=="Z")+i
            assert bank["seed"]==expected and expected not in used
            used.add(expected)
            x=bank["wrong_logical_counts"]
            assert len(x)==bank["shots"]==design["shots_per_bank"][i]
            assert all(type(v) is int and 0<=v<=row["k"] for v in x)
            for k,names in seen_hashes.items():
                value=bank[k]
                assert re.fullmatch("[0-9a-f]{64}",value) and value not in names
                names.add(value)
            total+=len(x)
            f+=sum(v>0 for v in x)
        lookup[key]={"failures":f,"shots":total,"risk":f/total,"wilson_95":wilson(f,total)}
    assert len(lookup)==len(design["lags"])*len(design["bases"])*len(design["probabilities"])
    return lookup


def summarize(cells,design):
    lookup=checks(cells,design)
    rows=[]
    for p in design["probabilities"]:
        for b in design["bases"]:
            values={str(lag):lookup[lag,b,p] for lag in design["lags"]}
            short,long=values["6"],values["10"]
            stats=long["failures"],long["shots"],short["failures"],short["shots"]
            rows.append(dict(basis=b,p=p,by_lag=values,long_minus_short=long["risk"]-short["risk"],
                             newcombe_95=newcombe(*stats),_fisher=fisher(*stats)))
    adjust_holm(rows)
    count=sum(x["shots"] for x in lookup.values())
    return {"physical_blocks":count,"seed_banks":len(cells)*len(design["bank_starts"]),
            "contrast":"Lag ten minus lag six, two-sided Fisher, Holm across all six contrast cells.",
            "rows":rows}


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    src=ap.add_mutually_exclusive_group(required=True)
    src.add_argument("--cells",type=Path)
    src.add_argument("--raw",type=Path)
    ap.add_argument("--save-raw",type=Path)
    ap.add_argument("--out",type=Path,required=True)
    args=ap.parse_args()
    design=json.loads((HERE/"noise_design.json").read_text())
    if args.cells:
        cells=[json.loads(p.read_text()) for p in sorted(args.cells.glob("*.json"))]
    else:
        raw=json.loads(args.raw.read_text())
        assert design==raw["design"]
        cells=raw["cells"]
    cells=sorted(cells,key=lambda r:(r["p"],r["basis"],r["lag"]))
    summary=summarize(cells,design)
    if args.save_raw:
        args.save_raw.write_text(json.dumps({"design":design,"cells":cells},separators=(",",":"))+"\n")
    args.out.write_text(json.dumps(summary,indent=2)+"\n")


if __name__=="__main__":
    main()
