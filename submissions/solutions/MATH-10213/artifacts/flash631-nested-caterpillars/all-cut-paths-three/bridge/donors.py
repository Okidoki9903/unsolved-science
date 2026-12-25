from pathlib import Path
from runpy import run_path
from functools import lru_cache
from itertools import product

HERE=Path(__file__).resolve().parent
base=run_path(str(HERE.parent/'adaptive.py'))
INF=10000

@lru_cache(None)
def distances(z,L,num,rem):
    # Conditional only on these four integers. Two actual terminal labels;
    # each can exclude at most one donor as a direct hit, plus one switched tip.
    tip={-z,1-z}
    dpos=[-value for value in tip if value<0]
    excess=set()
    for d in dpos:
        for j in range((d-1+1)//2,d):
            e=1+2*j-d  # number of L's
            if 0<=e<=j and j-e<=rem:
                excess.add(j+e-1)
    if 0 in tip or 0 in excess or tip&excess:return None
    pos=max(0,*tip)
    if not num:
        return 0,0,max(1,z),max({0}|tip|excess),0
    best=None
    # For each permitted first t, get a conservative bound for the last.
    for first in range(max(1,L),max(L,num+5+3*rem)+5):
        forbidden={-value-L-2 for value in tip}|{value+L-1 for value in tip|excess}
        ds=[];t=first
        while len(ds)<num:
            if t not in forbidden:ds.append(t)
            t+=1
        begin,last=ds[0],ds[-1]
        if 2*(L+2+begin)-3-3*rem<=max(1+last-L,pos):continue
        D=max(1,z,L+2+last)
        upper=max({0,2*D-3,1+last-L}|tip|excess)
        cand=(last,begin,D,upper,len(forbidden))
        if best is None or cand<best:best=cand
        if best and first>best[0]:break
    return best


def oddgaps(qs):return sum((v-u)%2 for u,v in zip(qs,qs[1:]))

@lru_cache(None)
def excess(tip,rem):
    d=-tip
    # j = d-1-eR, where 0 <= eR <= min(rem,j).
    # Its high excess is j+(j-eR)-1.
    return frozenset(2*d-3-3*e for e in range(min(rem,(d-1)//2)+1)) if d>=2 else frozenset()


@lru_cache(None)
def selection(z,L,num,rem):
    base={-z,1-z}
    def options(tips):
        return frozenset().union(*(excess(u,rem) for u in tips))
    tips=set(base);swaps=set(options(tips))
    if 0 in tips or 0 in swaps or swaps & tips:return None
    picked=[]
    if num:
        for t in range(1,160):
            pair={-2-L-t,1-L+t};alt=options(pair)
            if 0 in pair or 0 in alt or pair&(tips|swaps) or alt&(tips|pair):continue
            picked.append(t);tips|=pair;swaps|=alt
            if len(picked)==num:break
        if len(picked)<num:return None
    return tuple(picked),max(1,-min(tips)),max(tips|swaps|{0})


def reference(z,L,num,rem):
    result=selection(z,L,num,rem)
    if result is None:return None
    ds,D,upper=result
    return (ds[-1] if ds else 0,0,D,upper,0)

@lru_cache(None)
def at(l,r,b,q,graph):
    j,x,y,f=l;h,X,Y,F=r;k=y-j-x;delta=k-(Y-h-X);R=q+Y-1
    if q<max(1,-delta):return INF
    v=k-1+q+f;z=k+q+b+2
    bound=max(12,R*(y+1)+y-j+2,j+2*x+2,2*j+x+k+q+2,4*b+4-k-q)
    for hR in range(Y+1):
        rr=q+hR-1;rem=Y-hR
        for free in range(y+1):
            result=(reference if graph else distances)(z,q+free,rr,rem)
            if result is None:return INF
            last,_,D,upper,_=result
            bound=max(bound,v+upper+2,D+1,rr+D-h+3,(D+last+4)//2,last+3,
                      rr+2,k+q-delta+3,(D+delta+rr-k-q-2)//3+1)
    return bound

@lru_cache(None)
def targets(l,r,b,B):
    j,x,y,f=l;k=y-j-x
    out={}
    for shift,base in ((1,b),(-1,B)):
        for q in range(1,18):
            level=q+shift
            # Entire active target window strictly between the first and last
            # removable positions, even when the same L run spans the window.
            lo=max(4*b+2-k-level,2*j+4*(x-B)+x+k+level+3)
            val=max(lo,min(at(l,r,base,q,True),at(l,r,base,q,False)))
            out[level]=min(out.get(level,INF),val)
    return out


@lru_cache(None)
def witness(l,r,b,B):
    t=targets(l,r,b,B)
    for s in sorted(set(t.values())-{INF}):
        levels=sorted(q for q,val in t.items() if val<=s)
        if oddgaps(levels)>B-b:return s,tuple(levels)
    return INF,()


@lru_cache(None)
def sufficient(l,r):
    return max(witness(l,r,b,B)[0] for b in range(1-l[-1],l[1]+1) for B in range(b,l[1]+1))

def cases():
    hs=list(product(range(1,5),range(7),range(10),range(2)))
    return sorted(((min(base['settings'](l,r)[0],base['settings'](r,l)[0]),l,r)
                   for l in hs for r in hs if l<=r and base['approved'](l,r)),reverse=True)
