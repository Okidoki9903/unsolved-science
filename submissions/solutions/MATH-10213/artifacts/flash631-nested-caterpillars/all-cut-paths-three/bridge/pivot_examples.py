from pathlib import Path
from runpy import run_path
from functools import lru_cache
from itertools import product

HERE=Path(__file__).resolve().parent
from collections import Counter
from itertools import groupby
from random import Random
D=run_path(str(HERE/"donors.py")); old=D["base"]; C=D; Dct=D
P=run_path(str(HERE.parent.parent/"two-end"/"portfolio.py"));flip=old["flip"]; req=old["require"];run=old["run"]

def getds(z,L,rr,rem,source):
    if source=='graph':return C['selection'](z,L,rr,rem)[0]
    last,first,D,upper,_=Dct['distances'](z,L,rr,rem)
    if not rr:return ()
    tips={-z,1-z}
    exc=set().union(*(C['excess'](v,rem) for v in tips))
    bad={-v-L-2 for v in tips}|{v+L-1 for v in tips|exc}
    out=tuple(t for t in range(first,last+1) if t not in bad)
    req(len(out)==rr,'interval donor reconstruction')
    return out


def build(s,w,l,r,counts):
    if D['sufficient'](r,l)<D['sufficient'](l,r):l,r=r,l;w=w[::-1].translate(flip)
    j,x,y,f=l;h,X,Y,F=r;k=y-j-x;c=2*s-1;n=4*s-1;p=s-j;top=3*n+1
    runs=[];pos=0
    for side,g in groupby(w[:p]):
        length=sum(1 for _ in g)
        if side=='L' and length>=2:runs.append(pos)
        pos+=length
    fst,sec=runs[0],runs[-1];b=w[:fst].count('R');B=w[:sec].count('R')
    req(s>=D['witness'](l,r,b,B)[0],'outside scope')
    rows=P['pair_tables'](n)['direct O']
    for label,lp,base in [('left',fst,b),('right',sec,B)]:
        for q in range(1,18):
            possible=[(D['at'](l,r,base,q,True),'graph'),(D['at'](l,r,base,q,False),'interval')]
            cutoff,src=min(possible)
            if cutoff>s:continue
            idx=[i for i in range(c,c+s+h-1) if w[i]=='L'][q]
            hR=idx-c-q;rr=idx-c-1;rp,_=run(w,p,c,'R',rr+1)
            moves=w[:lp]+w[lp+1:rp]+w[rp+rr:]
            u=s+k-1+q+f;H=u+6*s;Fhigh=u+8*s-1
            baseframe=P['PATH']['frame'](rows[:c+2],moves[:c+1])
            if any(bb-g==Fhigh for _,bb,g,kind in baseframe if kind=='early'):continue
            A=baseframe[rp-1][0];V=baseframe[lp][1];L=u-A;z=k+q+base+2
            Z=(V,V-5*s,V-5*s+1);req(H-Z[1]==z,'terminal offset')
            ds=getds(z,L,rr,Y-hR,src);omit={4*s-3-t for t in ds}
            frame=P['PATH']['frame']([row for i,row in enumerate(rows[:-1]) if i not in omit],moves)
            graft=[(A,A+6*s-2-t,A+6*s+1+t) for t in ds]
            new=set(Z[1:])|{u for _,v,vv in graft for u in (v,vv)}
            out=[]
            for ll,R,g,kind in frame:
                lo,hi=ll+g,R-g
                if kind=='A':tip=8*s-1
                elif kind=='H':tip=H
                elif kind=='F':tip=Fhigh
                elif kind=='early':tip=lo if lo<=u+2*s-1 else hi
                else:tip=hi if lo in new else lo
                out.append((ll,R,tip))
            out[rp:rp]=graft;out.insert(lp+1,Z)
            if f:out=[tuple(top-x for x in tri) for tri in out]
            P['audit'](out,w)
            counts[label,src]+=1;counts['zero regular',rr==0]+=1
            counts['terminal above',z<0]+=1
            return
    raise ValueError('two-pivot coverage',s,l,r,w)


def replay():
    rng=Random(17415);counts=Counter()
    for l,r in sorted((a,b) for _,l,r in D['cases']() for a,b in ([(l,r)] if l==r else [(l,r),(r,l)])):
        s=min(D['sufficient'](l,r),D['sufficient'](r,l))
        w=old['half'](s,l,rng)+old['half'](s,r,rng)[::-1].translate(flip)
        build(s,w,l,r,counts)
    if sum(v for (p,q),v in counts.items() if p in ("right","left"))!=1468:raise ValueError("missing ordered record")
    return dict((str(k),v) for k,v in counts.items())
