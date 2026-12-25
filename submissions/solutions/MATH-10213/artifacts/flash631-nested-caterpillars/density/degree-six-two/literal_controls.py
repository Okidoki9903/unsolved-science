"""Literal donor-rule controls independent of the symbolic rail formulas."""
from collections import Counter
from pathlib import Path
from runpy import run_path
import json

HERE=Path(__file__).resolve().parent
R=run_path(str(HERE/"pairings.py"))
PATH=R["SINGLE"]["TABLE"]["base"]
S=R["SINGLE"]



def placement(m,word,p,turn):
    family="O"
    c=2*m
    short=word[:p]+word[p+1:]
    macro=c+1
    v=PATH["orient"](short,macro,"R")
    high=v[p]=="L"
    # The provisional donor affects neither the marked joint nor F.
    provisional,unit,_=R["table"](m,family,turn,m+1)
    front=PATH["frame"]([(*row,None) for row in provisional],v)
    u=front[macro][0]
    initial=v[0]=="L"
    bonus=v[unit-int(turn)]=="L"
    B=v.count("L")+initial+bonus-u
    h=front[p][int(high)]-u
    if high:
        E=8*m+4 if v[c]=="R" else 8*m+3
        if v[c]=="L":
            collision=next((r-g-u for l,r,g,_ in front[1:m] if l+g-u==2*m),None)
            if collision is not None:
                E=max(E,collision)
        least=max(4*m+2-u,2*m,B+1)
        z=max(1,(E+2-h+4*m)//2,least+8*m+4-h)
    else:
        least=max(4*m+2-u,2*m,B+1)
        G1=min(B+6*m+3,2*h+12*m+5-least)
        base=max(1,h+8*m+3-G1)
        z=base+int(h+4*m+3+base==4*m+1)
    original=S["source_rows"](m,family)
    omit=c+2+z
    width,gap,_=original[omit]
    choices=[(w-int(turn and role=="C"),g,role) for j,(w,g,role) in enumerate(original) if j!=omit]
    frame=PATH["frame"](choices,v)
    tip,blocked=S["core_choices"](m,v,family,frame)
    if blocked:
        return None
    if turn:
        l,r,_,_=frame[unit]
        tip[unit]=l-1 if v[unit-1]=="L" else r+1
    anchor=frame[p][int(high)]
    if anchor!=frame[p+1][int(high)] or not 1<=z<=2*m-2:
        raise ValueError("bad commanded donor or joint")
    if high:
        tips=(anchor-width,anchor-gap)
    else:
        tips=anchor+width-gap,anchor+width
    changes=set(tips)
    late_switch=early_switch=0
    if not high:
        for i,(l,r,g,role) in enumerate(frame):
            if role=="late" and tip[i] in tips:
                tip[i]=l+g
                changes.add(tip[i])
                late_switch+=1
    if not high:
        early=("B","D")
        for i,(l,r,g,role) in enumerate(frame):
            if role in early and tip[i]==l+g and tip[i] in changes:
                tip[i]=r-g
                early_switch+=1
    graph=[(l,r,x) for (l,r,g,role),x in zip(frame,tip,strict=True)]
    graph.insert(p+1,(anchor,*tips))
    if v[0]=="L":
        graph=[tuple(12*m+7-x for x in triple) for triple in graph]
    S["graph_check"](m,word,graph)
    PATH["audit"](graph,word)
    return family,"high" if high else "low",v[c]=="R",late_switch,early_switch


def adverse():
    checkpoint=run_path(str(HERE/"checkpoints.py"))
    trial=json.loads((HERE/"fixed-donor-adverse.json").read_bytes())
    m,p,z=(trial["frame"][i] for i in ("m","p","z"))
    w=checkpoint["metric_realize"](trial["checkpoints"],4*m+1)
    if w is None:
        raise ValueError("could not realize the fixed-donor adverse control")
    v=w[:p]+w[p+1:]
    if v[p]!="L" or v[2*m+1]!="R":
        raise ValueError("adverse control orientation")
    rows,unit,cap=R["table"](m,"O",trial["turned"],z+1)
    tags=S["source_rows"](m,"O")
    omit=2*m+2+z
    kept_tags=[a[2] for j,a in enumerate(tags) if j!=omit]
    visits=PATH["frame"]([(*pair,kind) for pair,kind in zip(rows,kept_tags,strict=True)],v)
    marks,blocked=S["core_choices"](m,v,"O",visits)
    if blocked or visits[p][1]-cap[1] not in marks:
        raise ValueError("missing prescribed fixed-donor collision")
    if placement(m,w,p,trial["turned"]) is None:
        raise ValueError("adaptive donor did not rescue the adverse control")
    return {"m":m,"p":p,"bad_donor":z,"word":w}


def run():
    total=Counter()
    switches=Counter()
    sample={}
    fixtures=json.loads((HERE/"transport-fixtures.json").read_bytes())
    for key,word in fixtures.items():
        m=int(key)
        if len(word)!=4*m+1 or set(word)-{"L","R"} or "LLL" in word or "RRR" in word:
            raise ValueError("invalid residual fixture",m)
        k=(2*m-1)//3
        for w in (word,word[::-1]):
            sites={*range(m-5,m+2),*range(k-7,k+6)}
            local=0
            for p in sorted(sites):
                if w[p]!=w[p+1]:
                    continue
                for turn in (False,True):
                    effect=placement(m,w,p,turn)
                    if effect:
                        total[effect[:3]]+=1
                        switches[effect[:2]+("late",)]+=effect[-2]
                        switches[effect[:2]+("early",)]+=effect[-1]
                        sample.setdefault(effect[:3],(m,p,turn,effect[-2:]))
                        local+=1
            if not local:
                raise ValueError("fixture had no allowed construction",m)
    if {k[:2] for k in total}!={("O","high"),("O","low")}:
        raise ValueError("incomplete branch control",total)
    text=lambda key:" / ".join(map(str,key))
    return {"graphs":sum(total.values()),"branches":{text(k):v for k,v in sorted(total.items())},
            "examples":{text(k):v for k,v in sorted(sample.items())},
            "switches":{text(k):v for k,v in sorted(switches.items())},
            "fixed_donor_adverse":adverse()}



if __name__=="__main__":
    print(json.dumps(run(),indent=2))
