"""Literal controls for stronger half-catalogue guards."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from random import Random
from runpy import run_path
import json


HERE=Path(__file__).resolve().parent
G=run_path(str(HERE/"small_grafts.py"))
R=G["R"]
FRAME,AUDIT,FLIP=R["FRAME"],R["AUDIT"],R["FLIP"]


def make_rows(m,kind,turn):
    if kind=="H0":
        table,unit=G["P"]["raw"](m,"H0")
        rows=[(w,g,"A" if i==0 else "C" if i==unit else "F" if i==2*m
               else "early" if i<2*m else "late") for i,(w,g) in enumerate(table)]
    else:
        rows=R["H"]["raw"](m)
        unit=m-2
    if turn:
        width,gap,part=rows[unit]
        rows[unit]=(width-1,gap,part)
    return rows


def unit_tip(frame,moves,i,turn):
    l,r,_,_=frame[i]
    if turn:
        return l-1 if moves[i-1]=="L" else r+1
    return l+1 if moves[i]=="L" else r-1


def original_h(m,w,turn):
    c=2*m
    moves=w.translate(FLIP)
    f=FRAME(make_rows(m,"H0",turn),moves)
    U=f[-1][0]
    J=f[c+1][1]
    A=2*m+3 if U<2*m+3 else 10*m+4
    if A==10*m+4 and A<=J:
        return None
    graph=[]
    for i,(l,r,g,kind) in enumerate(f):
        if kind=="A":tip=A
        elif kind=="F":tip=l+g
        elif kind=="C":tip=unit_tip(f,moves,i,turn)
        elif kind=="late":tip=r-g
        elif l+g<=U or l+g==A:
            tip=r-g
            if tip<=J or tip==A:
                return None
        else:tip=l+g
        graph.append((l,r,tip))
    graph=R["reflect"](graph,m,moves)
    AUDIT(graph,w)
    return graph


def exchanged_low(m,w,turn):
    c=2*m
    frame=FRAME(make_rows(m,"H",turn),w)
    u=frame[c][0]
    finalR=frame[-1][1]
    U=frame[-1][0]
    l,r,g,_=frame[c+1]
    K=l+g
    if K<=U or u+6*m+5>=8*m+7+2*(w[0]=="L"):
        return None
    changed=[r-g for l,r,g,kind in frame if kind=="late" and l+g==K]
    if len(changed)>1:
        raise ValueError("late low is not strict",m,w,turn)
    graph=[]
    for i,(l,r,g,kind) in enumerate(frame):
        low,high=l+g,r-g
        if kind=="early":
            tip=high if low>u+2*m-3 else low
            if tip==high and (high>=finalR or high in changed):
                return None
        elif kind=="late":
            tip=high if low==K else low
        elif kind=="C": tip=unit_tip(frame,w,i,turn)
        elif kind=="K": tip=K
        elif kind=="A": tip=2 if w[0]=="L" else 12*m+5
        else:tip=high
        graph.append((l,r,tip))
    graph=R["reflect"](graph,m,w)
    AUDIT(graph,w)
    return graph


def central(m,w,turn):
    c=2*m
    if w[c-1]!="L":
        return None
    d=1+len(w[c+1:])-len(w[c+1:].lstrip("L"))
    if d>m-3:
        return None
    rows=make_rows(m,"H",turn)
    moves=(w[:c]+w[c+d:]).translate(FLIP)
    head=FRAME(rows[:c+1],moves[:c])
    u=head[-1][0]
    K=u+8*m+1
    baseR=8*m+3+w.count("R")+2*(moves[0]=="L")+(moves[m-2-turn]=="L")
    if K>=baseR or u+6*m+5>=8*m+7+2*(moves[0]=="L"):
        return None
    pool=range(m+3,c)
    for selection in combinations(pool,d):
        indices={c+2+i for i in selection}
        donors=[(u,u+g,u+W) for i,(W,g,_) in enumerate(rows) if i in indices]
        lower={a for _,a,_ in donors}
        upper={b for _,_,b in donors}
        if max(upper)>=baseR:
            continue
        high={r-g for l,r,g,kind in head if kind=="early" and
              (l+g>u+2*m-3 or l+g in lower)}
        if high & (upper|{K}) or max(high,default=0)>=baseR:
            continue
        graph=[]
        frame=FRAME([row for i,row in enumerate(rows) if i not in indices],moves)
        for i,(l,r,g,kind) in enumerate(frame):
            low,hi=l+g,r-g
            if kind=="early": tip=hi if low>u+2*m-3 or low in lower else low
            elif kind=="late": tip=low
            elif kind=="C": tip=unit_tip(frame,moves,i,turn)
            elif kind=="A": tip=2 if moves[0]=="L" else 12*m+5
            elif kind=="K": tip=K
            else:tip=hi
            graph.append((l,r,tip))
        graph[c:c]=donors
        graph=R["reflect"](graph,m,moves)
        AUDIT(graph,w)
        return graph,d
    return None


def controls():
    rng=Random(813211)
    tally=Counter()
    for m in (5,7,8,9,10,12,18):
        c=2*m
        for j in range(300):
            bias=(j%21)/20
            part=lambda n:"".join(rng.choices("LR",weights=(bias,1-bias),k=n))
            w=part(c-1)+"RLR"+part(c-1)
            for turn in (0,1):
                if original_h(m,w,turn) is not None:
                    tally["original Hilton"]+=1
                if exchanged_low(m,w,turn) is not None:
                    tally["K-low exchanged Hilton"]+=1
            d=1+j%min(m-3,4)
            w=part(c-d)+"L"*d+"L"*d+"R"+part(c-d)
            for turn in (0,1):
                v=central(m,w,turn)
                if v is not None:
                    tally[f"central {v[1]} donors"]+=1
    if not tally["central 1 donors"] or not tally["central 2 donors"] or not tally["original Hilton"]:
        raise ValueError("missing targeted route",tally)
    return tally


if __name__=="__main__":
    print(json.dumps(controls(),sort_keys=True))
