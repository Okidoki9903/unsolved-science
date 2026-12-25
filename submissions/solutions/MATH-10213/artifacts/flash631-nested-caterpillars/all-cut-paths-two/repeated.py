'''Repeated-center constructions in the hooked order 4m+2.'''
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
from runpy import run_path
from time import perf_counter
import json

HERE=Path(__file__).resolve().parent
S=HERE.parent/"density"
H=run_path(str(S/"density_one_two.py"))
AUDIT=H["base"]["audit"]
FRAME=H["base"]["frame"]
FLIP=str.maketrans("LR","RL")


def reflect(rows,m,w):
    if w[0]=="R":
        return rows
    top=12*m+7
    return [tuple(top-v for v in row) for row in rows]


def valid(rows,w):
    if rows is None:
        return False
    try:
        AUDIT(rows,w)
    except ValueError:
        return False
    return True


def okeefe_rows(m):
    rows=[(12*m+7,4*m+2,"A")]
    rows += [(12*m+6-i,4*m+1-2*i,"early") for i in range(1,m)]
    rows += [(11*m+6,1,"C")]
    rows += [(12*m+5-i,4*m+1-2*i,"early") for i in range(m+1,2*m)]
    rows += [(10*m+5,2*m+1,"E"),(10*m+4,4*m+1,"F")]
    return rows+[(8*m+4-i,4*m+2-2*i,"G") for i in range(1,2*m+1)]


def okeefe_same(m,w,majority):
    c=2*m
    if w[c:c+2]!="RR":
        raise ValueError("two central R moves are required")
    frame=FRAME(okeefe_rows(m),w)
    e=frame[c+1][0]
    U=frame[-1][0]
    rail=frame[c+2][1]
    F_high=e==1 and majority
    avoid=None
    for i,(left,right,g,part) in enumerate(frame):
        if part=="G" and F_high and right-g==e+6*m+3:
            avoid=left+g
            break
    graph=[]
    turn=0
    witnesses=[]
    for i,(left,right,g,part) in enumerate(frame):
        if part=="early":
            low,high=left+g,right-g
            tip=low if low>U and low!=avoid else high
            if tip==high and (high<=rail or high==rail+1):
                witnesses.append(i)
        elif part=="C":
            tip=left+1 if w[i]=="L" else right-1
        elif part=="G":
            if F_high and right-g==e+6*m+3:
                tip=left+g
                turn=1
            else:
                tip=right-g
        elif part=="E" or (part=="F" and F_high):
            tip=right-g
        else:
            tip=left+g
        graph.append((left,right,tip))
    result=reflect(graph,m,w)
    return (result if valid(result,w) else None),witnesses,e,turn


def okeeffe_turn_end(m,w):
    c=2*m
    if w[c-1:c+2]!="RRL":
        raise ValueError("center must end an old repeated run")
    rows=okeefe_rows(m)
    width,g,_=rows.pop(c)
    rows.insert(c+1,(width-g,g,"turned E"))
    frame=FRAME(rows,w)
    e=frame[c][0]
    U=frame[-1][0]
    rail=frame[c+2][1]
    graph=[]
    witnesses=[]
    for i,(left,right,g,part) in enumerate(frame):
        low,high=left+g,right-g
        if part=="early":
            tip=low if low>U else high
            if tip==high and high<=rail:
                witnesses.append(i)
        elif part=="C":
            tip=left+1 if w[i]=="L" else right-1
        elif part=="turned E":
            tip=right+g
        elif part=="G" or (part=="F" and e==1):
            tip=high
        else:
            tip=low
        graph.append((left,right,tip))
    graph=reflect(graph,m,w)
    return (graph if valid(graph,w) else None),witnesses,e


def run_lengths(w):
    c=len(w)//2
    return c-len(w[:c].rstrip("L")),c-len(w[c+1:].lstrip("L"))


def extra_donors(m,w,u,early,number):
    if not number:
        return ()
    base_highs={high for _,low,high in early if low>u+2*m-3}
    early_lows={low:high for _,low,high in early if low<=u+2*m-3}
    candidates={}
    for z in range(m+3,3*m//2+1):
        low=u+4*m+2-2*z
        high=u+8*m+5-z
        if high in base_highs:
            continue
        switch=early_lows.get(low)
        if switch is not None and (switch in (high,u+8*m+1) or (m>=72 and switch==u+10*m-34)):
            continue
        candidates[z]=(high,switch)
    by_high={hi:z for z,(hi,_) in candidates.items()}
    edges={z:set() for z in candidates}
    for z,(_,switch) in candidates.items():
        other=by_high.get(switch)
        if other is not None:
            edges[z].add(other)
            edges[other].add(z)
    if max(map(len,edges.values()),default=0)>2:
        raise ValueError("unexpected donor conflict degree",m)
    selected=[]
    while candidates and len(selected)<number:
        z=min(candidates)
        selected.append(z)
        for other in edges[z]|{z}:
            candidates.pop(other,None)
    if len(selected)!=number:
        raise ValueError("not enough extra donors",m,w,number)
    return tuple(selected)


def hilton_core(m,old,a,d):
    c=2*m
    w=(old[:c]+old[c+d:]).translate(FLIP)
    if w[c-1:c+1]!="RL":
        raise ValueError("lost the repeated joint or new macro",m)
    rows=H["raw"](m)
    first=FRAME(rows[:c+1],w[:c])
    u=first[c][0]
    early=[(i,l+g,r-g) for i,(l,r,g,kind) in enumerate(first) if kind=="early"]
    s=min(d,max(0,a-2))
    tail=tuple(range(2*m-s,2*m))
    extra=extra_donors(m,w,u,early,d-s)
    omit={c+2+z for z in (*extra,*tail)}
    kept=[row for i,row in enumerate(rows) if i not in omit]
    full=FRAME(kept,w)
    chosen=[(u,u+rows[i][1],u+rows[i][0]) for i in sorted(omit)]
    blocked={row[1] for row in chosen}
    graph=[]
    switched=0
    for i,(left,right,g,kind) in enumerate(full):
        low,high=left+g,right-g
        if kind=="A":
            tip=2 if w[0]=="L" else 12*m+5
        elif kind=="C":
            tip=left+1 if w[i]=="L" else right-1
        elif kind=="early":
            switched+=low in blocked and low<=u+2*m-3
            tip=high if low>u+2*m-3 or low in blocked else low
        elif kind=="late":
            tip=low
        else:
            tip=high
        graph.append((left,right,tip))
    K=c+1
    method="K high"
    if any(row[2]==graph[K][2] for row in graph[:K]):
        left,right,g,_=full[K]
        low=left+g
        graph[K]=(left,right,low)
        method="K low"
        for i in range(K+1,len(graph)):
            if graph[i][2]==low:
                left,right,g,_=full[i]
                graph[i]=(left,right,right-g)
                method="K low with late switch"
                break
    graph[c:c]=chosen
    graph=reflect(graph,m,w)
    AUDIT(graph,old)
    return graph,(method,len(extra),switched,d)


def solve(m,w):
    if w[2*m]=="R":
        w=w.translate(FLIP)
    a,d=run_lengths(w)
    if a+d==0:
        return None,("isolated",)
    if w.count("L")>=2*m+1:
        reading=w[::-1] if not d else w
        graph,_,e,turn=okeeffe_majority(m,reading)
        return graph,("O majority",e==1,turn)
    if a<d:
        a,d=d,a
        w=w[::-1]
    if d:
        graph,witness,e,_=okeeffe_minority(m,w)
        method="O minority"
    else:
        graph,witness,e=okeeffe_turn_end(m,w.translate(FLIP))
        method="O turned E"
    if graph is not None:
        return graph,(method,e==1,0)
    if not witness:
        raise ValueError("missing predicted O witness",m,w,e)
    return hilton_core(m,w,a,d+1)


def okeeffe_majority(m,w):
    return okeefe_same(m,w.translate(FLIP),True)


def okeeffe_minority(m,w):
    return okeefe_same(m,w.translate(FLIP),False)
