'''Score literal graft repairs for the few small unmatched frame profiles.'''
from collections import Counter
from itertools import combinations,product
from pathlib import Path
from runpy import run_path
from time import perf_counter
import argparse
import json

HERE=Path(__file__).resolve().parent
P=run_path(str(HERE.parent/"density"/"degree-six-two"/"pairings.py"))
P["choose"]=run_path(str(HERE.parent/"density"/"relocated_two.py"))["choose"]
R=run_path(str(HERE/"repeated.py"))
AUDIT=R["AUDIT"]
FRAME=R["FRAME"]


def placements(anchor,width,gap):
    if width<0 or not 0<gap<width:
        raise ValueError("positive regular donor required")
    for inside in (gap,width-gap):
        for side in (0,inside,width):
            yield tuple(anchor+x-side for x in (0,inside,width) if x!=side)


def try_grafts(m,word,d_max):
    c=2*m
    n=4*m+2
    top=12*m+7
    for d in range(1,d_max+1):
        for rev,direction in enumerate((word,word[::-1])):
            for p in range(len(word)-d):
                if len(set(direction[p:p+d+1]))!=1:
                    continue
                work=direction[:p]+direction[p+d:]
                for fam in ("O","H","H0","cycle-","cycle+"):
                    base,unit=P["raw"](m,fam)
                    for turn in (False,True):
                        rows=base[:]
                        if turn:
                            w,g=rows[unit]
                            rows[unit]=(w-1,-g)
                        selections=range(1,n)
                        for omit in combinations(selections,d):
                            cap=[rows[i] for i in omit]
                            if any(g<0 for _,g in cap):
                                continue
                            keep=[(*r,None) for i,r in enumerate(rows) if i not in omit]
                            visits=FRAME(keep,work)
                            anchor=visits[p][work[p]=="L"]
                            occupied={v for l,r,_,_ in visits for v in (l,r)}
                            occupied.add(1 if work[0]=="L" else top-1)
                            opts=[list(dict.fromkeys(x for x in (l+g,r-g)
                                                     if 0<=x<=top and x not in occupied))
                                  for l,r,g,_ in visits]
                            if any(not a for a in opts):
                                continue
                            def insert(j,used,add):
                                if j==d:
                                    args=[[x for x in a if x not in used] for a in opts]
                                    assigned,_=P["choose"](args)
                                    if assigned is None:
                                        return None
                                    graph=[(l,r,assigned[k]) for k,(l,r,_,_) in enumerate(visits)]
                                    graph[p+1:p+1]=add
                                    if work[0]=="L":
                                        graph=[tuple(top-v for v in row) for row in graph]
                                    AUDIT(graph,word)
                                    return graph
                                w,g=cap[j]
                                for x,y in placements(anchor,w,g):
                                    if (min(x,y)<0 or max(x,y)>top or x in occupied or y in occupied
                                            or x in used or y in used):
                                        continue
                                    graph=insert(j+1,used|{x,y},[*add,(anchor,x,y)])
                                    if graph is not None:
                                        return graph
                                return None
                            graph=insert(0,set(),[])
                            if graph is not None:
                                return graph,(d,rev,p,fam,turn,omit)
    return None,None
