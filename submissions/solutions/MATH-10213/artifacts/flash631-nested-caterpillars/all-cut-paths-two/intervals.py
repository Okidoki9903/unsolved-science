"""Exact unbounded donor-interval and repeated-center margin checks."""
from itertools import product
from pathlib import Path
from runpy import run_path
import json
from z3 import Int, Not, Or, SolverFor

CUTOFF=72

def interval_checks():
    bounds = run_path(str(Path(__file__).resolve().with_name("transport_bounds.py")))
    for family,d,right in product("HO",(1,2),(False,True)):
        if family=="H" and right:
            continue
        if (family,d,right)==("O",1,False):
            m, scope, ready, _ = bounds["projection"](family,d,right)
            solve = SolverFor("QF_LIA")
            solve.set(timeout=10000,threads=1)
            solve.add(*scope,m>=CUTOFF,Not(ready),Or(Int("old_left")==1,Int("head_delta")<=2))
            row={"family":family,"d":d,"joint":"left","cutoff":CUTOFF,
                 "scope":"old_left==1 or head_delta<=2","result":str(solve.check())}
        else:
            row=bounds["run"](family,d,right,CUTOFF,10000)
        if row["result"]!="unsat":
            raise ValueError("a retained interval failed admission",row)
        yield row


def repeated_checks():
    donors=[m//2-2-(m-2)//3-2 for m in range(CUTOFF,CUTOFF+6)]
    if min(donors)<9:
        raise ValueError("donor margin in one period",donors)
    for m in range(CUTOFF,CUTOFF+6):
        max_early=8*m+4+3*m//2
        touches=[q for q in range(13) if 10*m+2-3*q<=max_early]
        if any(q!=12 for q in touches) or 10*m-34<=max(9*m+6,7*m+2,6*m+5+m//2):
            raise ValueError("K-low reserve margin",m,touches)
    return {"repeated cutoff":CUTOFF,"six initial donor margins":donors,
            "extra reserve":"u+10m-34","max excluded donor count":1}


if __name__ == "__main__":
    print(json.dumps(repeated_checks()),flush=True)
    for row in interval_checks():
        print(json.dumps(row),flush=True)
