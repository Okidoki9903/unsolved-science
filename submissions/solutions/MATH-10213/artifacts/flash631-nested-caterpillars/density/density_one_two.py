"""Complementary low/high collisions for the unrestricted hooked cut-path family."""
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
from runpy import run_path

base=run_path(str(Path(__file__).resolve().with_name("path_density.py")))
original=run_path(str(Path(__file__).with_name("okee2.py")))


def raw(m):
    rows=[(12*m+7,2,"A")]
    rows.extend((12*m+5-i,4*m-1-2*i,"early") for i in range(1,m-2))
    rows.append((11*m+7,1,"C"))
    rows.extend((12*m+4-i,4*m-1-2*i,"early") for i in range(m-1,2*m-1))
    rows.extend(((10*m+5,4*m+1,"B"),(10*m+4,4*m-1,"F"),(8*m+6,2*m+3,"K")))
    rows.extend((8*m+5-j,4*m+2-2*j,"late") for j in range(2*m))
    return rows


def candidates(m,w):
    c=2*m
    if w[c-1:c+2]!="LRL":
        raise ValueError("expected center R with L neighbors")
    v=w.translate(str.maketrans("LR","RL"))
    framed=base["frame"](raw(m),v)
    u=framed[c][0]
    reserved=u+8*m+1
    out=[]
    for i,(l,r,g,kind) in enumerate(framed):
        if kind=="A":
            p=2 if v[0]=="L" else 12*m+5
        elif kind=="early":
            p=l+g if l+g<=u+2*m-3 else r-g
            if p==reserved:
                return None,i
        elif kind=="C":
            p=l+1 if v[i]=="L" else r-1
        elif kind=="late":
            p=l+g
        else:
            p=r-g
        out.append((l,r,p))
    if v[0]=="L":
        out=[tuple(12*m+7-a for a in row) for row in out]
    return out,None


def old_hit(m,w):
    a=w[:2*m].count("R")
    x=0
    for h in range(1,(2*m-1)//3+1):
        x+=w[h-1]=="R"
        if 2*h-x==2*m-a-int(w[m]=="R"):
            return h


def check(m,w):
    rows,h=candidates(m,w)
    if h is None:
        try:
            base["audit"](rows,w)
        except ValueError:
            return "other"
        return "pass"
    if h>=m-2:
        return "late high"
    a=w[:2*m].count("R")
    x=w[:h].count("R")
    if h+x!=a+int(w[m-2]=="R")-5 or 3*h>2*m-4:
        raise ValueError("incorrect traded obstruction")
    i=old_hit(m,w)
    if i is not None:
        k=(2*m-1)//3
        if not (k-5 <= h <= k-1 and k-5 <= i <= k):
            raise ValueError("critical index outside the window")
        return "both hits"
    return "traded hit"


def regular(m,w):
    lower=upper=x=0
    for bit in w:
        x+=1 if bit=="R" else -1
        lower=min(lower,x)
        upper=max(upper,x)
    return 50*(upper-lower)<=m


def check_exchange(m, rows):
    # The original Hilton table in its gap-to-pair form.
    old_ends = [(8*m+5, 2*m+3)]
    old_ends += [(8*m+4-i, 4*m+1-2*i) for i in range(1, m-1)]
    old_ends += [(7*m+5, 1)]
    old_ends += [(8*m+3-i, 4*m+1-2*i) for i in range(m, 2*m)]
    old_ends += [(6*m+3, 4*m+1)]
    old_ends += [(4*m+3-i, 4*m+2-2*i) for i in range(2*m+1)]
    old = {gap: (end-gap, end) for end, gap in old_ends}
    new = {gap: (width-4*m-2-gap, width-4*m-2) for width, gap, _ in rows}
    expected = {
        2*m+3: ((6*m+2, 8*m+5), (2*m+1, 4*m+4)),
        4*m-1: ((4*m+4, 8*m+3), (2*m+3, 6*m+2)),
        2: ((2*m+1, 2*m+3), (8*m+3, 8*m+5)),
    }
    changes = {gap: (old[gap], new[gap]) for gap in old if old[gap] != new[gap]}
    if changes != expected:
        raise ValueError("incorrect three-pair exchange", m, changes)


if __name__=="__main__":
    for m in range(3,260):
        n=4*m+2
        rows=raw(m)
        check_exchange(m, rows)
        slots=sorted(v for w,g,_ in rows for v in (w-n,w-n-g))
        if slots!=list(range(1,2*n))+[2*n+1] or sorted(g for _,g,_ in rows)!=list(range(1,n+1)):
            raise ValueError(("incorrect pairing",m))
    small=Counter()
    for m in (3,4):
        for rest in product("LR",repeat=4*m-2):
            s="".join(rest[:2*m-1])+"LRL"+"".join(rest[2*m-1:])
            small[check(m,s)]+=1
    print("small",dict(small),flush=True)
    rng=Random(638)
    large=Counter()
    old_results=Counter()
    nregular=0
    for m in (30,85,400,650):
        for balanced in (False,True):
            for _ in range(48):
                w="".join(("LR" if rng.getrandbits(1) else "RL") for _ in range(2*m+1))[:-1] if balanced else "".join(rng.choices("LR",k=4*m+1))
                w=w[:2*m-1]+"LRL"+w[2*m+2:]
                result=check(m,w)
                large[result]+=1
                old=original["construct"](m,w)
                if old is not None:
                    base["audit"](old,w)
                old_results[(result,old is not None)]+=1
                if m>=400 and regular(m,w):
                    nregular+=1
                    if result in ("other","late high"):
                        raise ValueError("unexplained regular failure")
                    if (old_hit(m,w) is None)!=(old is not None):
                        raise ValueError("unexplained original-pairing failure")
    print("large",dict(large),"regular",nregular,"literal combinations",dict(old_results))
