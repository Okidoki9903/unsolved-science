"""Literal rules used by the short order-4m checker."""

from collections import Counter
from pathlib import Path
from random import Random
from runpy import run_path

HERE=Path(__file__).resolve().parent
P=run_path(str(HERE/"portfolio.py"))
REPEAT=run_path(str(HERE.parent/"alternating"/"alternating_repeat.py"))


def reverse_layout(m, word, turn):
    n=4*m
    table=P["pair_tables"](n)["reverse Skolem"]
    w=P["PATH"]["orient"](word,2*m-1,"L")
    marked=[(width-int(turn and part=="unit"),gap,part) for width,gap,part in table]
    visits=P["PATH"]["frame"](marked,w)
    end=visits[-1][1]
    u=visits[2*m-1][0]
    prior_left=w[2*m-2]=="L"
    bound=u+2*m-2-prior_left
    middle=None if prior_left else u+8*m+2
    if middle is not None and middle>=end:
        return None
    answer=[]
    for i,(l,r,g,kind) in enumerate(visits):
        if kind=="early":
            v=l+g if l+g<=bound else r-g
            if v==r-g and (v==middle or v>=end):
                return None
        elif kind=="unit":
            v=(l-1 if w[i-1]=="L" else r+1) if turn else (l+1 if w[i]=="L" else r-1)
        elif kind=="large" or (kind=="middle" and middle is not None):
            v=r-g
        else:
            v=l+g
        answer.append((l,r,v))
    P["audit"](answer,w)
    return answer


def original_layout(m, word, flow, hooked=False, hlow=False):
    n=4*m-1 if hooked else 4*m
    if hooked:
        name,macro="direct O",2*m-1
    else:
        name,macro="Skolem",2*m
    w=P["PATH"]["orient"](word,macro,"L")
    table=P["pair_tables"](n)[name]
    visits=P["PATH"]["frame"](table,w)
    zleft,zright,_,_=visits[-1]
    rpre=visits[-2][1]
    u=visits[macro][0]
    ztip=zright-1 if w[-1]=="L" else zleft+1
    ftip=u+4*m-int(hooked) if flow else u+8*m+(1 if not hooked else -1)
    htip=u+(4*m-2 if hlow else 6*m+(0 if hooked else 1))
    atip=8*m-1 if hooked else None
    chosen={htip,ftip,ztip}
    if atip is not None:
        chosen.add(atip)
    if len(chosen)!=(4 if hooked else 3) or {zleft,zright} & chosen:
        return None
    answer=[]
    switches=set()
    for i,(l,r,g,kind) in enumerate(visits):
        if kind=="late" and ((w[-1]=="L" and l+g==zleft) or (flow and l+g==ftip) or (hlow and l+g==htip)):
            if r-g==zright or r-g in chosen:
                return None
            switches.add(r-g)
    for i,(l,r,g,kind) in enumerate(visits):
        if kind=="early":
            v=l+g if l+g<=u+2*m-int(hooked) else r-g
            if v==r-g and (v>=rpre or v==zright or v in chosen or v in switches):
                return None
        elif kind=="A":
            v=atip
        elif kind=="H":
            v=htip
        elif kind=="F":
            v=ftip
        elif kind=="late":
            v=r-g if r-g in switches else l+g
        else:
            v=ztip
        answer.append((l,r,v))
    if hooked and w[0]=="L":
        answer=[tuple(3*n+1-v for v in block) for block in answer]
    P["audit"](answer,w)
    return answer


def solve(m,a,b):
    word=P["word"](4*m,a,b)
    for w in (word,word[::-1]):
        for choice in (False,True):
            g=reverse_layout(m,w,choice)
            if g:
                return "reversed Skolem",g
            g=original_layout(m,w,choice)
            if g:
                return "original Skolem with switches",g
    if a%2 and b%2 and word[2*m-1]=="R":
        for w in (word,word[::-1]):
            for name,fun in (("terminal repeat",REPEAT["repeated"]),("Davies",P["DAVIES"]["solve"])):
                g,_=fun(m,w)
                if g:
                    P["audit"](g,w)
                    return name,g
    return "unresolved",None


def main():
    rng=Random(6873)
    totals=Counter()
    bad=[]
    for m in (*range(6,17),25,64,100,181,287):
        n=4*m
        if m<=16:
            cases=[(a,b) for a in range(2,(n-1)//2+1) for b in range(a,n-a)]
        else:
            cases=[]
            for _ in range(100):
                a=rng.randrange(2,(n-1)//2+1)
                cases.append((a,rng.randrange(a,n-a)))
        for a,b in cases:
            how,g=solve(m,a,b)
            totals[how]+=1
            if not g:
                bad.append((m,a,b))
    print(dict(totals),"unresolved first 20",bad[:20],flush=True)


if __name__=="__main__":
    main()
