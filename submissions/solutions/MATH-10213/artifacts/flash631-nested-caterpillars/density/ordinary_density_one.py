"""Two complementary ordinary Skolem pairings for general cut-path cacti."""
from collections import Counter
from itertools import product
from math import comb
from pathlib import Path
from random import Random
from runpy import run_path

root=Path(__file__).resolve().parent
davies=run_path(str(root.parent/"alternating"/"alternating_davies.py"))
base=davies["base"]
frame=base["support"]["frame"]
audit=base["support"]["audit"]
table=base["two"]["placed"]


def davies_high(m,w):
    visits=frame(davies["raw"](m),w)
    u=visits[2*m][0]
    out=[]
    for l,r,g,kind in visits:
        if kind=="unit":
            p=1 if w[0]=="L" else 12*m-1
        elif kind=="early":
            p=l+g if l+g<=u+2*m-2 else r-g
        elif kind=="late":
            p=l+g
        else:
            p=r-g
        out.append((l,r,p))
    return out


def critical(m,w):
    c=2*m-1
    bonus=int(w[m-1]=="R")
    return any(w[h:c].count("R")+bonus==h+1 for h in range((2*m-7+2)//3,(2*m-3)//3+1))


def typical(m,w):
    # Max pairwise difference of a prefix sum measures deviation on every interval.
    s=lo=hi=0
    for letter in w:
        s+=1 if letter=="R" else -1
        lo=min(lo,s)
        hi=max(hi,s)
    return 20*(hi-lo)<=m


def check(m,w):
    c=2*m-1
    if w[c]!="R" or w[c-1]!="L" or w[c+1]!="L":
        raise ValueError("expected an isolated normalized center")
    valid=[]
    for graph in (table(m,w,False),davies_high(m,w)):
        if graph is None:
            valid.append(False)
            continue
        try:
            audit(graph,w)
        except ValueError:
            valid.append(False)
        else:
            valid.append(True)
    if m>=400 and typical(m,w) and not any(valid) and not critical(m,w):
        raise ValueError("missed without a critical suffix count")
    return tuple(valid)


def count(m):
    # Fix the neighbors of the center L. The bonus is a bit in the counted suffix.
    results=[]
    for h in range((2*m-7+2)//3,(2*m-3)//3+1):
        free=2*m-1-h-2
        numerator=sum(comb(free,v) if 0<=v<=free else 0 for v in (h+1,h-1))
        results.append((h,numerator,2**(free+1)))
    return results


if __name__=="__main__":
    small=Counter()
    for m in (3,4):
        for side in product("LR",repeat=4*m-4):
            c=2*m-1
            w="".join(side[:c-1])+"LRL"+"".join(side[c-1:])
            small[check(m,w)]+=1
    rng=Random(449)
    large=Counter()
    regular=0
    for m in (12,31,53,105,400,663):
        for _ in range(64):
            w=list(rng.choices("LR",k=4*m-1))
            c=2*m-1
            w[c-1:c+2]="LRL"
            w="".join(w)
            large[check(m,w)]+=1
        if m>=400:
            for _ in range(64):
                pairs=["LR" if rng.getrandbits(1) else "RL" for _ in range(2*m)]
                w=list("".join(pairs)[:-1])
                w[c-1:c+2]="LRL"
                w="".join(w)
                if not typical(m,w):
                    raise ValueError("lost balanced control")
                large[check(m,w)]+=1
                regular+=1
    print("small",dict(small),"large",dict(large),"balanced controls",regular)
    for m in (8,9,10):
        for h,num,den in count(m):
            n=2*m-1-h
            direct=0
            for bits in product((0,1),repeat=n-1):
                if sum(bits)+bits[m-1-h]==h+1:
                    direct+=1
            if den!=2**(n-1) or num!=direct:
                raise ValueError("incorrect conditional binomial count")
    print("direct finite distributions agree")
