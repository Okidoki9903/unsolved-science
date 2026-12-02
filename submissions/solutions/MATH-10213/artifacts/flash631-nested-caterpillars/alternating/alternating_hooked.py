"""Attach any number of triangles on one parity of joints at order 4m+2."""
from pathlib import Path
from random import Random
from runpy import run_path
import json


root=Path(__file__).resolve().parent
support=run_path(str(root.parent/"density"/"path_density.py"))
short=run_path(str(root/"alternating_joints.py"))


def pairs(m,hilton):
    if hilton:
        table=[(8*m+5,2*m+3,"A")]
        table += [(8*m+4-i,4*m+1-2*i,"B") for i in range(1,m-1)]
        table.append((7*m+5,1,"C"))
        table += [(8*m+3-i,4*m+1-2*i,"D") for i in range(m,2*m)]
        table.append((6*m+3,4*m+1,"F"))
        table += [(4*m+3-j,4*m+2-2*j,"G") for j in range(2*m+1)]
    else:
        table=[(8*m+5,4*m+2,"A")]
        table += [(8*m+4-i,4*m+1-2*i,"B") for i in range(1,m)]
        table.append((7*m+4,1,"C"))
        table += [(7*m+3-i,2*m+1-2*i,"D") for i in range(1,m)]
        table.extend([(6*m+3,2*m+1,"E"),(6*m+2,4*m+1,"F")])
        table += [(4*m+2-i,4*m+2-2*i,"G") for i in range(1,2*m+1)]
    return [(4*m+2+q,gap,part) for q,gap,part in table]


def construct(m,word):
    if "LL" in word or len(word)!=4*m+1:
        raise ValueError("the L joints must be unadorned")
    hilton=word[2*m]=="R"
    rows=pairs(m,hilton)
    unit=m-int(hilton)
    turn=word[unit]=="L"
    if turn:
        width,g,part=rows[unit]
        rows[unit]=(width-1,g,part)
    visits=support["frame"](rows,word)
    final_left=visits[-1][0]
    f=2*m+int(not hilton)
    e=visits[f][0]
    special=2*m+3 if hilton else visits[f-1][0]+2*m+1
    out=[]
    for l,r,g,part in visits:
        if part=="A":p=2*m+3 if hilton else (8*m+5 if e==1 else 4*m+2)
        elif part=="C":p=r+1 if turn else r-1
        elif part=="E":p=special
        elif part=="F":p=l+g
        elif part=="G":p=r-g
        else:p=l+g if l+g>final_left and l+g!=special else r-g
        out.append((l,r,p))
    if word[0]=="L":
        out=[tuple(12*m+7-x for x in row) for row in out]
    return out


def check_small():
    filename=root/"alternating_hooked_small.json"
    stored=json.loads(filename.read_bytes()) if filename.exists() else {}
    missing=[]
    used=set()
    for m in range(1,6):
        count=0
        for other in short["words"](4*m+1):
            w=other.translate(str.maketrans("LR","RL"))
            if w>w[::-1]:continue
            for v in (w,w[::-1]):
                if m==1:continue
                cert=construct(m,v)
                try:
                    support["audit"](cert,w)
                except ValueError:continue
                break
            else:
                if w not in stored:
                    missing.append(w)
                    continue
                support["audit"](stored[w],w)
                used.add(w)
            count+=1
        print(m,count,flush=True)
    if used!=set(stored):raise ValueError("unused small certificate")
    return missing


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled (omit -O).")
    missing=check_small()
    print("small unverified",missing,flush=True)
    if missing:raise SystemExit(1)
    rng=Random(4202)
    for m in (6,7,15,50,103,224):
        for rate in (0.0,0.005,0.08,0.3,0.7,1.0):
            for _ in range(22):
                word=""
                while len(word)<4*m+1:
                    word+="L" if not word.endswith("L") and rng.random()<rate else "R"
                support["audit"](construct(m,word),word)
    print("792 long unrestricted-multiplicity cases passed")
