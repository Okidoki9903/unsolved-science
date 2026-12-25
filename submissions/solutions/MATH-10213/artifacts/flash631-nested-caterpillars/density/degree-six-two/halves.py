"""Literal finite bridge after exact original-Hilton pruning."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import accumulate
from pathlib import Path
from runpy import run_path

HERE=Path(__file__).resolve().parent
O=run_path(str(HERE/"overlap.py"))
H=run_path(str(HERE/"hilton_counts.py"))
STEP=O["STEP"]


@lru_cache(None)
def tail_words(length,state,Rcount):
    if not 0<=Rcount<=length:
        return ()
    if not length:
        return ((),) if state%2==0 else ()
    return tuple((bit,*tail) for bit,s in enumerate(STEP[state]) if s>=0
                 for tail in tail_words(length-1,s,Rcount-bit))


@lru_cache(None)
def head_words(length,first,second):
    answer=[]
    for h in O["words"](length):
        joined=h[-2:]+(first,second)
        if all(0<sum(joined[i:i+3])<3 for i in range(len(joined)-2)):
            answer.append(h)
    return answer


def realized_profile(m,kind,half):
    c=2*m
    P=[0,*accumulate(half)]
    thresholds=[]
    for unit in (m-1,m-2):
        shift=2-half[0]-half[unit]
        hit=next((i for i in range(m,c) if 2*i-P[i]+shift==2*m),None)
        if hit is None:
            return None
        thresholds.append(max(2*m+3,6*m-3*hit+1)-shift)
    return kind,c-P[-1],max(thresholds)


def eligible(first,second):
    (X,a,p),(Y,b,q)=first,second
    return a+b>=max(p,q) and O["compatible"](X,Y)


def exact_halves(m,profiles):
    available={p for p in profiles if any(eligible(p,q) for q in profiles)}
    bar={t[0] for t in available}
    ways=defaultdict(list)
    for kind,_,_,lo,window,tail in O["half_states"](m,True):
        if kind not in bar:
            continue
        hi=lo+len(window)
        for head in head_words(lo,*window[:2]):
            for end in tail_words(2*m-hi,2*window[-2]+window[-1],tail):
                half=head+window+end
                profile=realized_profile(m,kind,half)
                if profile in available:
                    ways[profile].append("".join("LR"[b] for b in half))
    if {p:len(words) for p,words in ways.items()}!={p:profiles[p] for p in available}:
        raise ValueError("explicit and aggregated half multiplicities disagree",m)
    if any(len(seq)!=len(set(seq)) for seq in ways.values()):
        raise ValueError("duplicate half realization",m)
    return ways
