"""Literal independent replay of the final hooked residue's chosen layouts."""

from collections import Counter
from pathlib import Path
from random import Random
from runpy import run_path
import json

HERE=Path(__file__).resolve().parent
L=run_path(str(HERE/"generic_literal.py"))
Z=run_path(str(HERE/"zero_literal.py"))
P=L["P"]


def solve(s,a,b,allow_hlow=True):
    for rev in (0,1):
        for turn in (0,1):
            for name in ("shifted O","shifted Bang"):
                graph=L["literal"](s,a,b,(name,rev,turn,name=="shifted Bang",0))
                if graph:
                    return name,graph
    word=P["word"](4*s-1,a,b)
    for hlow in (False,True) if allow_hlow else (False,):
        for w in (word,word[::-1]):
            for flow in (False,True):
                graph=Z["original_layout"](s,w,flow,hooked=True,hlow=hlow)
                if graph:
                    return "direct O with H low" if hlow else "direct O with H high",graph
    return None,None


def main():
    rng=Random(7619)
    counts=Counter()
    repaired=[]
    for s in (*range(16,23),39,102,151,260):
        n=4*s-1
        if s<=22:
            cases=[(a,b) for a in range(2,(n-1)//2+1) for b in range(a,n-a)]
        else:
            cases=[]
            for _ in range(120):
                a=rng.randrange(2,(n-1)//2+1)
                cases.append((a,rng.randrange(a,n-a)))
            cases.extend((2,2*s+d) for d in (-3,-2,-1,0,1))
        for a,b in cases:
            how,graph=solve(s,a,b)
            if graph is None:
                raise ValueError("missing symbolic-proof recipe",s,a,b)
            counts[how]+=1
            if how=="direct O with H low":
                repaired.append([s,a,b,graph])
    if not repaired:
        raise ValueError("at least one control must require the H-low switch")
    if json.loads(json.dumps(repaired[0])) != json.loads((HERE/"hlow-witness.json").read_bytes()):
        raise ValueError("the regenerated low-H example differs from the saved witness")
    print(sum(counts.values()),dict(counts),"first repaired",repaired[0][:3],flush=True)


if __name__=="__main__":
    main()
