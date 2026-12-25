"""Construct actual graphs on the four quarter-count condition."""
from collections import Counter
from itertools import groupby
from pathlib import Path
from random import Random
from runpy import run_path


HERE=Path(__file__).resolve().parent
tail=run_path(str(HERE/"tail.py"))["tail"]
GEOM=run_path(str(HERE.parent.parent/"two-end"/"arbitrary_three_literal.py"))
P=GEOM["P"]


def parts(s,w):
    return w[:s],w[s:2*s-1],w[2*s-1:3*s-2],w[3*s-2:]


def solve(s,w):
    c=2*s-1
    if len(w)!=4*s-2 or any(min(v.count("L"),v.count("R"))<12 for v in parts(s,w)):
        raise ValueError("word outside quarter-count theorem")
    for rev in (0,1):
        oriented=w[::-1] if rev else w
        phys=P["PATH"]["orient"](oriented,c,"R")
        U=phys.count("L")+sum(phys[i]=="L" for i in (0,s,c-1))
        if U<2*s-1+2*(phys[0]=="L"):
            proof=GEOM["check_one"](s,w,(rev,"O",0,0,0))
            if not proof:
                raise ValueError("low-K construction failed")
            return proof,"shifted O"
        # Score the original terminal choices on their actual triangle labels.
        # The unturned verifier also allows the terminal-gap choices.
        graph=GEOM["check_one"](s,w,(rev,"Bang",0,0,0))
        if graph:
            return graph,"shifted Bang"
    if w[c]!=w[c-1]:
        raise ValueError("contradicted opposite-center theorem")
    v=P["PATH"]["orient"](w,c,"L")
    a=len(v[:c])-len(v[:c].rstrip("L"))
    d=len(v[c:])-len(v[c:].lstrip("L"))
    if a<d:
        v=v[::-1]
    graph=tail(s,v,True)
    P["audit"](graph,w)
    return graph,"central donation"


def sample(rng,k,p,cluster):
    count=max(12,min(k-12,round(k*p)))
    if cluster:
        return "L"*count+"R"*(k-count) if rng.getrandbits(1) else "R"*(k-count)+"L"*count
    loc=set(rng.sample(range(k),count))
    return "".join("L" if i in loc else "R" for i in range(k))


if __name__=="__main__":
    rng=Random(66133)
    totals=Counter()
    max_run=0
    for s in (25,31,49,82,180,400):
        sizes=[s,s-1,s-1,s]
        for j in range(160):
            p=rng.choice((0.12,0.2,0.3,0.5,0.75,0.9))
            w="".join(sample(rng,k,p,j%5==0) for k in sizes)
            graph,method=solve(s,w)
            max_run=max(max_run,max(len(list(group)) for _,group in groupby(w)))
            totals[method]+=1
        if s>=26:
            w="L"*(s-12)+"R"*12+"L"*12+"R"*(2*s-26)+"L"*12+"R"*12+"L"*(s-12)
            graph,method=solve(s,w)
            totals[method]+=1
            max_run=max(max_run,2*s-26)
    if totals["central donation"]==0:
        raise ValueError("controls did not require the new construction")
    print(dict(totals),"maximum observed run",max_run)
