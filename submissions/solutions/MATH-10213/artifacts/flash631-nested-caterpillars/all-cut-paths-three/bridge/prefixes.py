from pathlib import Path
from runpy import run_path
from functools import lru_cache
from itertools import product

HERE=Path(__file__).resolve().parent
from itertools import combinations_with_replacement
oddgaps=run_path(str(HERE/"donors.py"))["oddgaps"]

@lru_cache(None)
def excess(tip,rem,pat):
    d=-tip
    if d<2:return frozenset()
    out=set()
    for er in range(min(rem,(d-1)//2)+1):
        j=d-1-er;front=pat[:j];cnt=sum(front)
        if cnt<=er<=cnt+j-len(front):out.add(2*d-3-3*er)
    return frozenset(out)


@lru_cache(None)
def bank(z,L,num,rem,pat):
    fixed={-z,1-z};sw=set().union(*(excess(v,rem,pat) for v in fixed))
    if 0 in fixed|sw or fixed&sw:return None
    if not num:return 0,max(1,-min(fixed)),max(fixed|sw|{0}),()
    best=None
    # Start a short distance past the low-offset conflicts as an alternate alignment.
    for first in range(1,L+num+2):
        uses=[];tips=set(fixed);high=set(sw)
        for t in range(first,80):
            pair={-2-L-t,1-L+t};alt=set().union(*(excess(v,rem,pat) for v in pair))
            if 0 in pair|alt or pair&(tips|high) or alt&(tips|pair):continue
            uses.append(t);tips|=pair;high|=alt
            if len(uses)==num:break
        if len(uses)<num:continue
        row=(max(high|tips|{0}),max(1,-min(tips)),uses[-1],tuple(uses))
        if best is None or row<best:best=row
        if uses[0]>=best[2]:break
    if best is None:return None
    u,d,t,ds=best
    return t,d,u,ds


@lru_cache(None)
def at(l,r,b,q,hR,pat,shift):
    j,x,y,f=l;h,X,Y,F=r;k=y-j-x;delta=k-(Y-h-X);rr=q+hR-1;rem=Y-hR;v=k-1+q+f;z=k+q+b+2
    if q<max(1,-delta):return 10000
    a=max(12,rr*(y+1)+y-j+2,j+2*x+2,2*j+x+k+q+2)
    a=max(a,4*b+2-k-q-shift if shift==1 else 2*j+4*(x-b)+x+k+q+shift+3)
    for free in range(y+1):
        got=bank(z,q+free,rr,rem,pat)
        if got is None:return 10000
        last,depth,upper,_=got
        a=max(a,v+upper+2,depth+1,rr+depth-h+3,(depth+last+4)//2,last+3,
              rr+2,k+q-delta+3,(depth+delta+rr-k-q-2)//3+1)
    return a


def outcomes(l,r,s,up=10,K=2,parity=False):
    j,x,y,f=l;h,X,Y,F=r;k=y-j-x;cells={}
    # The third piece starts L. Each R slot is identified by its number of preceding L's.
    # up+K+2 identifies every later slot with one harmless overflow category.
    for places in combinations_with_replacement(range(1,up+K+3),Y):
        w=''.join('R'*places.count(i)+'L' for i in range(up+K+3));prefix=[]
        for q in range(1,up+1):
            pos=[i for i,v in enumerate(w) if v=='L'][q]
            prefix.append((q,pos-q,tuple(int(g=='R') for g in w[pos+1:pos+1+K])))
        for b in range(1-f,x+1):
            for B in range(b,x+1):
                levels=set()
                for q,hR,pat in prefix:
                    for side,base in ((1,b),(-1,B)):
                        if at(l,r,base,q,hR,pat,side)<=s:
                            lvl=q+side
                            if s>=max(4*b+2-k-lvl,2*j+4*(x-B)+x+k+lvl+3):levels.add(lvl)
                need=oddgaps(sorted(levels))
                if parity and levels:
                    need+=(s+k+min(levels)-b)%2+(B-s-k-max(levels))%2
                if need<=B-b:
                    cells.setdefault((b,B),[]).append(places)
    return cells
