"""Parity-restricted joint attachments at orders 4m."""
from pathlib import Path
from runpy import run_path
from random import Random
import json

root=Path(__file__).resolve().parent
support=run_path(str(root.parent/"density"/"path_density.py"))
short=run_path(str(root/"alternating_joints.py"))
two=run_path(str(root.parent/"joints"/"two_joint_zero.py"))


def at_center(m,word):
    # Choose the unit layout which puts its extra unit on L. With no RR
    # at least one of the step into and the step out of the unit row is L.
    return two["placed"](m,word,word[m-1]=="R")


def original(m,word):
    rows=[(12*m-i,4*m-2*i,"early") for i in range(2*m)]
    rows += [(10*m,4*m-1,"H"),(8*m-1,2*m-1,"F")]
    rows += [(8*m-1-j,4*m-1-2*j-2*(j>=m),"late") for j in range(1,2*m-2)]
    visits=support["frame"](rows,word[:-1])
    shift_connector = visits[2*m][0]==2*m-1
    if shift_connector:
        # The entire opening fan shares 12m. Use its penultimate row as
        # the connector to H and translate H and everything after it by -1.
        visits=visits[:2*m]+[(l-1,r-1,g,part) for l,r,g,part in visits[2*m:]]
    cut=visits[2*m+1][0]
    triangles=[(l,r,r-g if part in ("H","F") or (part=="early" and l+g>=cut) else l+g)
               for l,r,g,part in visits]
    if shift_connector:
        triangles[2*m-2],triangles[2*m-1]=triangles[2*m-1],triangles[2*m-2]
    v=triangles[-1][-1]
    return triangles+[(v,v-1,v+5*m)]


def construct(m,word):
    if len(word)!=4*m-1 or "RR" in word:raise ValueError("incorrect word class")
    if word[2*m-1]=="L":
        return at_center(m,word)
    if word[-1]!=word[-2]:
        return original(m,word)
    if word[0]!=word[1]:
        return original(m,word[::-1])
    return None


def small():
    filename=root/"alternating_zero_small.json"
    saved=json.loads(filename.read_bytes()) if filename.exists() else {}
    missing=[]
    used=set()
    for m in range(1,6):
        count=0
        for w in short["words"](4*m-1):
            if w>w[::-1]:continue
            if w[2*m-1]=="R" and w[0]==w[1] and w[-2]==w[-1]:continue
            for v in (w,w[::-1]):
                graph=construct(m,v) if m>=2 else None
                if graph:
                    try:support["audit"](graph,w)
                    except ValueError:continue
                    break
            else:
                if w not in saved:
                    missing.append(w)
                    continue
                support["audit"](saved[w],w)
                used.add(w)
            count+=1
        print(m,count,flush=True)
    if set(saved)!=used:raise ValueError("unused certificate")
    return missing


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled (omit -O).")
    missed=small()
    print("small outstanding",missed)
    if missed:raise SystemExit(1)
    rng=Random(4402)
    count=0
    for m in (6,7,30,66,101,202):
        for rate in (0,0.02,0.15,0.4,0.75,1):
            for _ in range(24):
                w=""
                while len(w)<4*m-1:
                    w+="R" if not w.endswith("R") and rng.random()<rate else "L"
                graph=construct(m,w)
                if graph:
                    support["audit"](graph,w)
                    count+=1
    print("large literal",count)
