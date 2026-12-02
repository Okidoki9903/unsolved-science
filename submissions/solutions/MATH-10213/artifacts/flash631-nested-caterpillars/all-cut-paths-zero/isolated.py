'''Literal replay of ordinary isolated-center repairs without regularity.'''
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
from runpy import run_path
import argparse
import json

BASE=run_path(str(Path(__file__).resolve().with_name("support.py")))
OLD={"audit":BASE["audit"],"frame":BASE["frame"],"table":BASE["placed"]}
PRIOR={"repair":BASE["repair"],"davies":{"raw":BASE["davies_rows"]},
       "turned":{"place":BASE["turn_middle"]}}
AUDIT=BASE["audit"]


def accepts(graph,w):
    if graph is None:
        return False
    try:
        AUDIT(graph,w)
    except ValueError:
        return False
    return True


def solve(m,w):
    c=2*m-1
    if w[c-1:c+2]!="LRL":
        raise ValueError("normalize the isolated center to LRL")
    for reading in (w,w[::-1]):
        for turn in (False,True):
            candidate=OLD["table"](m,reading,turn)
            if accepts(candidate,w):
                return "Table 12 unit turn" if turn else "Table 12"
        candidate,method=PRIOR["repair"](m,reading)
        if accepts(candidate,w):
            return "Davies "+method
    return None


def critical(m,w):
    c,h=2*m-1,(2*m-1)//3
    return all(v[i:j]==s for v in (w,w[::-1])
               for i,j,s in ((h-1,h+1,"LR"),(m-2,m,"LL"))) and all(
        v[h:c].count("R")==2*m-2-2*h for v in (w,w[::-1]))


def checked(m,w):
    status=solve(m,w)
    if status is not None:
        return status
    if m>=8 and (m%3 or not critical(m,w)):
        raise ValueError("input contradicts the claimed unrestricted condition",m,w)
    return "critical residual" if m>=8 else "small unresolved control"


def targeted(m,rng,front_rate,tail_rate):
    c,h=2*m-1,(2*m-1)//3
    def half():
        fixed={h-1:"L",h:"R",m-2:"L",m-1:"L",c-1:"L"}
        word=rng.choices("LR",weights=(front_rate,1-front_rate),k=c)
        open_positions=[i for i in range(h,c) if i not in fixed]
        target=2*m-2-2*h-sum(a=="R" and i>=h for i,a in fixed.items())
        if tail_rate==0:
            open_positions.sort()
        elif tail_rate==1:
            open_positions.sort(reverse=True)
        else:
            rng.shuffle(open_positions)
        for j,i in enumerate(open_positions):
            word[i]="R" if j<target else "L"
        for i,a in fixed.items():
            word[i]=a
        return "".join(word)
    return half()+"R"+half()[::-1]


def replay(big):
    rng=Random(504038)
    counts=Counter()
    majority=Counter()
    fixed=Counter()
    for m in (3,4):
        c=2*m-1
        for rest in product("LR",repeat=4*m-4):
            w="".join(rest[:c-1])+"LRL"+"".join(rest[c-1:])
            fixed[checked(m,w)]+=1
    for m in (8,9,10,11,16,17,22,23,51,70,116,405):
        c=2*m-1
        for ratio in (.02,.10,.25,.40,.50,.60,.75,.9,.98):
            for _ in range(24*big):
                w=rng.choices("LR",weights=(ratio,1-ratio),k=4*m-1)
                w[c-1:c+2]="LRL"
                w="".join(w)
                status=checked(m,w)
                counts[status]+=1
                majority["center" if w.count("R")>=2*m else "neighbor"]+=1
        for front,tail in product((.025,.25,.5,.75,.975),(0,.5,1)):
            for _ in range(8*big):
                w=targeted(m,rng,front,tail)
                status=checked(m,w)
                counts[status]+=1
                majority["center" if w.count("R")>=2*m else "neighbor"]+=1
    require_switch=counts["Davies late switch"]
    if not require_switch or not counts["critical residual"]:
        raise ValueError("missing deliberate hard controls")
    print(json.dumps({"small literal":dict(fixed),"large literal":dict(counts),
                      "majority distribution":dict(majority)},indent=2),flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--multiplier",type=int,default=1)
    replay(parser.parse_args().multiplier)
