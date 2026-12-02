'''Literal score of the large-order ordinary cut-path constructions.'''
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
from runpy import run_path
from time import perf_counter
import json

HERE=Path(__file__).resolve().parent
I=run_path(str(HERE/"isolated.py"))
PRIOR=I["PRIOR"]
OLD=I["OLD"]
TURNED=PRIOR["turned"]
AUDIT=I["AUDIT"]
FLIP=str.maketrans("LR","RL")


def isolated_repair(m,w,donor=None):
    c=2*m-1
    work=(w[:m-1]+w[m:]).translate(FLIP)
    if w[c-2:c+3]!="RLRLR" or w[m-2:m]!="LL" or work[c:c+2]!="RL":
        raise ValueError("lost the prescribed early joint or isolated macro")
    rows=PRIOR["davies"]["raw"](m)
    j=m-2 if donor is None else donor
    width,gap,_=rows.pop(2*m+1+j)
    visits=OLD["frame"](rows,work)
    H=visits[m-2][0]
    graft=(H,H+gap,H+width)
    u=visits[2*m][0]
    output=[]
    flipped=0
    for i,(left,right,g,kind) in enumerate(visits):
        low=left+g
        if kind=="unit":
            tip=1 if work[0]=="L" else 12*m-1
        elif kind=="early":
            forced=low>u+2*m-2
            switch=low==graft[1] and not forced
            flipped+=int(switch)
            tip=right-g if forced or switch else low
        elif kind=="late":
            tip=low
        else:
            tip=right-g
        output.append((left,right,tip))
    output.insert(m-1,graft)
    return output,flipped


def nonisolated_repair(m,w):
    c=2*m-1
    work=w if w[c]=="L" else w.translate(FLIP)
    a=c-len(work[:c].rstrip("L"))
    d=len(work[c+1:])-len(work[c+1:].lstrip("L"))
    if a<d:
        work=work[::-1]
        a,d=d,a
    if not a:
        raise ValueError("center is isolated")
    normal=OLD["table"](m,work,False)
    if I["accepts"](normal,w):
        return normal,"central neighbor Table 12",0
    shortened=(work[:c+1]+work[c+1+d:]).translate(FLIP)
    if shortened[c:c+2]!="RL":
        raise ValueError("unexpected shortened macro")
    rows=PRIOR["davies"]["raw"](m)
    if d:
        tail=rows[-d:]
        rows=rows[:-d]
    else:
        tail=[]
    frame=OLD["frame"](rows,shortened)
    u=frame[2*m][0]
    graph=[]
    for left,right,g,kind in frame:
        low=left+g
        if kind=="unit":
            tip=1 if shortened[0]=="L" else 12*m-1
        elif kind=="early":
            tip=low if low<=u+2*m-2 else right-g
        else:
            tip=low if kind=="late" else right-g
        graph.append((left,right,tip))
    method="central tail, Davies F-high"
    idx=2*m+1
    if any(row[2]==graph[idx][2] for row in graph[:idx]):
        left,right,g,_=frame[idx]
        low=left+g
        graph[idx]=(left,right,low)
        method="central tail, Davies F-low"
        for j in range(idx+1,len(graph)):
            if graph[j][2]==low:
                left,right,g,_=frame[j]
                graph[j]=(left,right,right-g)
                method="central tail, Davies late switch"
                break
    graph[2*m:2*m]=[(u,u+g,u+width) for width,g,_ in tail]
    if not I["accepts"](graph,w):
        return None,"unresolved",d
    return graph,method,d


def solve(m,word):
    c=2*m-1
    if word[c]==word[c-1] or word[c]==word[c+1]:
        return nonisolated_repair(m,word)[1]
    w=word if word[c]=="R" else word.translate(FLIP)
    name=I["solve"](m,w)
    if name:
        return name
    if m<8:
        return "unresolved"
    if not I["critical"](m,w) or m%3:
        raise ValueError("not at critical isolated residual",m,w)
    for reading in (w,w[::-1]):
        if reading[c-2]=="L":
            if not I["accepts"](TURNED["place"](m,reading),w):
                raise ValueError("turned middle proof failed",m,w)
            return "critical turn"
    for reading in (w,w[::-1]):
        for donor in (m-2,m-1,m,m+1):
            graph,nflip=isolated_repair(m,reading,donor)
            if I["accepts"](graph,w):
                return f"critical graft with {nflip} switches"
            if m>=12:
                raise ValueError("critical graft proof failed",m,w,donor)
    return "unresolved"


def stress(multiplier):
    start=perf_counter()
    rng=Random(642043)
    all_shapes=Counter()
    detail=Counter()
    max_donor=0
    for m in (12,13,14,17,24,30,48,70,129,365):
        c=2*m-1
        for a,d,rate in product(range(1,6),range(0,6),(.018,.18,.36,.6,.89,.97)):
            for _ in range(5*multiplier):
                left="".join(rng.choices("LR",weights=(rate,1-rate),k=c-a-1))
                right="".join(rng.choices("LR",weights=(rate,1-rate),k=c-d-1))
                w=left+"R"+"L"*(a+d+1)+"R"+right
                graph,method,n=nonisolated_repair(m,w)
                if not graph:
                    raise ValueError("nonisolated proof failed",m,w)
                detail[method]+=1
                max_donor=max(max_donor,n)
        for D in (m//5,m//4,m//3,(2*m)//5-1):
            for _ in range(8*multiplier):
                a=d=max(1,D)
                w="R"*(c-a)+"L"*(a+d+1)+"R"*(c-d)
                graph,method,n=nonisolated_repair(m,w)
                if not graph:raise ValueError("many tail donors failed",m,a,d)
                detail[method]+=1
                max_donor=max(max_donor,n)
        for side,rate in product((0,.5,1),(.02,.2,.45,.6,.87,.98)):
            for _ in range(12*multiplier):
                w=list(I["targeted"](m,rng,rate,side))
                if rng.random()<.5:
                    w[c-2]="R"
                else:
                    w[c-2]="L"
                if rng.random()<.5:
                    w[c+2]="R"
                else:
                    w[c+2]="L"
                # Only modify the five-letter pattern when keeping required half counts.
                word="".join(w)
                if not I["critical"](m,word):
                    continue
                key=solve(m,word)
                if key=="unresolved":
                    raise ValueError("unrepaired shape",m,w)
                all_shapes[key]+=1
    if not all_shapes["critical graft with 1 switches"] or not all_shapes["critical turn"] or max_donor<100:
        raise ValueError("missing deliberate controls")
    print(json.dumps({"isolated":dict(all_shapes),"nonisolated":dict(detail),
                      "maximum simultaneous grafts":max_donor,
                      "seconds":round(perf_counter()-start,3)},indent=2),flush=True)


if __name__=="__main__":
    parser=ArgumentParser()
    parser.add_argument("--multiplier",type=int,default=1)
    stress(parser.parse_args().multiplier)
