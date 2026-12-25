"""Reattach the last shifted O'Keefe rows to the original central joint."""
from collections import Counter
from itertools import groupby
from pathlib import Path
from random import Random
from runpy import run_path


ROOT=Path(__file__).resolve().parent
G=run_path(str(ROOT.parent.parent/"two-end"/"generic_literal.py"))
P=G["P"]


def tail(s,w,require_bounds=False):
    n=4*s-1
    c=2*s-1
    a=len(w[:c])-len(w[:c].rstrip("L"))
    d=len(w[c:])-len(w[c:].lstrip("L"))
    if not a>=d>=1 or c+d>=len(w):
        raise ValueError("wrong central orientation")
    _,_,_,table=G["source_shape"]("shifted O",s)
    moves=w[:c]+w[c+d:]
    visits=P["PATH"]["frame"](table[:-d],moves)
    u,H,_,_=visits[c]
    U=visits[-1][0]
    K=visits[1][0]+visits[1][2]
    J=visits[c+1][1]
    if U>=K or u<d+3 or H-2*d<=J:
        if require_bounds:
            raise ValueError("tail assumption failed",s,a,d,u,U,K)
        return None
    grafts=[(H,H-width,H-gap) for width,gap,role in table[-d:]]
    tips={x for _,a0,a1 in grafts for x in (a0,a1)}
    if len(tips)!=2*d:
        raise ValueError("tail grafts coincide")
    answer=[]
    for i,(l,r,gap,role) in enumerate(visits):
        if role=="early":
            low=l+gap
            if low>U and low!=K:
                tip=low
            else:
                tip=r-gap
                if tip<=J:
                    if require_bounds:
                        raise ValueError("core rail",s,i)
                    return None
        elif role=="unit":
            tip=l+1 if moves[i]=="L" else r-1
        elif role=="late":
            tip=r-gap
        else:
            tip=l+gap
        if tip in tips:
            if require_bounds:
                raise ValueError("core-graft collision",s,a,d,i,role)
            return None
        answer.append((l,r,tip))
    answer[c:c]=grafts
    if w[0]=="L":
        answer=[tuple(3*n+1-x for x in block) for block in answer]
    P["audit"](answer,w)
    return answer


def prefix(length,D,rng):
    # End R so the deliberately set middle L run does not merge with a neighbor.
    rev=""
    while len(rev)<length:
        rev+="R"*rng.randint(max(1,D-2),D)+"L"
    return rev[:length][::-1]


if __name__=="__main__":
    rng=Random(61103)
    counts=Counter()
    for D in (2,3,4,5,7,12,25,44):
        for extra in (0,3,42):
            s=12*(D+1)+1+extra
            c=2*s-1
            for sample in range(8):
                d=1 if D<=3 else rng.randint(1,D//2)
                a=rng.randint(d,D-d)
                left=prefix(c-a,D,rng)+"L"*a
                right=("L"*d+prefix(c-d,D,rng)[::-1])
                w=left+right
                run=max(len(list(g)) for _,g in groupby(w))
                if run>D:
                    raise ValueError("run cap",D,run)
                # Test the actual simple core whenever its exact low K and
                # upper-rail comparisons are available, even on nonresiduals.
                graph=tail(s,w,False)
                if graph:
                    counts["verified graphs"]+=1
                    counts["triangles donated"]+=d
                    counts["maximum donation"]=max(counts["maximum donation"],d)
    if counts["verified graphs"]<100 or counts["maximum donation"]<15:
        raise ValueError("controls missed large donations",counts)
    print(dict(counts))
