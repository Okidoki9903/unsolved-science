"""Exact overlapping-window signature bridge for the small hooked orders."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import accumulate
from pathlib import Path
from runpy import run_path

DP=run_path(str(Path(__file__).with_name("admission.py")))
STEP=DP["STEP"]


def words(n,seq=()):
    if not n:
        yield seq
        return
    for bit in (0,1):
        if len(seq)<2 or seq[-2:]!=(bit,bit):
            yield from words(n-1,seq+(bit,))


@lru_cache(None)
def possible_tail(length,state):
    if length==0:
        return {0:1} if state%2==0 else {}
    counts=Counter()
    for b,v in enumerate(STEP[state]):
        if v>=0:
            for r,count in possible_tail(length-1,v).items():
                counts[b+r]+=count
    return counts


@lru_cache(None)
def possible_head(length,first,second):
    seen={DP["EMPTY"]:1}
    for _ in range(length):
        updated=Counter()
        for state,count in seen.items():
            for v in STEP[state]:
                if v>=0:
                    updated[v]+=count
        seen=updated
    return sum(count for state,count in seen.items()
               if STEP[state][first]>=0 and STEP[STEP[state][first]][second]>=0)


def failures(m,A,bonus_o,bonus_h):
    k=(2*m-1)//3
    o = {2*m-2*j-A(j) for j in range(k-5,k+1)}
    h = {j+5-A(j) for j in range(k-5,k)}
    return set(bonus_o)<=o and set(bonus_h)<=h


def cross_type(m,A,bonus_h):
    k=(2*m-1)//3
    hit = next((j for j in range(k-6,k+1) if 2*j+A(j)==2*m-1),None)
    if hit is None:
        return None
    D = set.intersection(*[
        {i+5-A(i)-beta for i in range(k-6,k+3) if 2*i+A(i)+beta<=2*m+1}
        for beta in set(bonus_h)])
    return 2*m-2-3*hit,frozenset(x for x in D if -1<=x<=19)


def after(m,p,A,bit):
    def count(j):
        if j<=p:
            return 2*m-j-A(j)-(1-bit(p))
        return 2*m-j-1-A(j+1)
    bonus=lambda j:1-bit(j+(j>=p))
    return not failures(m,count,(bonus(m),bonus(m-1)),(bonus(m-2),bonus(m-3)))


def compatible(a,b):
    return a[0] in b[1] and b[0] in a[1]


def half_states(m,with_window=False):
    k,c=(2*m-1)//3,2*m
    lo,hi=k-7,max(k+7,m+3)
    if lo<0 or hi>=c:
        raise ValueError("window is outside the exact half")
    places = sorted({*range(m-5,m+2),*range(k-7,k+6)})
    possible = [possible_tail(c-hi,state) for state in range(4)]
    for window in words(hi-lo):
        bits=lambda j:window[j-lo]
        partial=[0,*accumulate(window)]
        B=(bits(m-2),bits(m-3))
        E=(bits(m),bits(m-1))
        tail=possible[2*window[-2]+window[-1]]
        candidates={j+5-B[0]-partial[-1]+partial[j-lo] for j in range(k-5,k)}
        for s in candidates&tail.keys():
            A=lambda j:s+partial[-1]-partial[j-lo]
            if not failures(m,A,E,B):
                continue
            kind=cross_type(m,A,B)
            if kind is None:
                continue
            locations=tuple(p for p in places if bits(p)==bits(p+1) and after(m,p,A,bits))
            item=(kind,locations,possible_head(lo,*window[:2])*tail[s])
            yield (*item,lo,window,s) if with_window else item


def check(m):
    inventory=defaultdict(Counter)
    counts=Counter()
    for kind,locs,completions in half_states(m):
        inventory[kind][bool(locs)]+=1
        counts[kind]+=completions
    live={a for a in inventory if any(compatible(a,b) for b in inventory)}
    blocked={a for a in live if inventory[a][False]}
    pairs=[(a,b) for a in blocked for b in blocked if compatible(a,b)]
    ordered=sum(counts[a]*counts[b] for a in live for b in live if compatible(a,b))
    palindromes=sum(counts[a] for a in live if compatible(a,a))
    return {"m":m,"residual_words":ordered,"residual_shapes":(ordered+palindromes)//2,"states":sum(sum(v.values()) for v in inventory.values()),
            "live_good":sum(inventory[k][True] for k in live),
            "live_bad":sum(inventory[k][False] for k in live),
            "compatible_unrepaired":len(pairs),
            "bad_types":[[t,sorted(S)] for t,S in sorted(blocked,key=repr)]}
