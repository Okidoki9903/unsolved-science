"""Exact rates for cyclic-by-cyclic extensions of the two remaining local orders."""
from collections import Counter
from math import gcd
from itertools import combinations
from pathlib import Path
import json
from commuting_support import kernel, reduce_vector, words


def motifs(h):
    reps=set()
    for i,j in combinations(range(1,h),2):
        if gcd(h,gcd(i,j))!=1:
            continue
        pts=(0,i,j)
        eq=min(tuple(sorted(((s-t)*v)%h for s in pts))
               for t in pts for v in range(1,h) if gcd(h,v)==1)
        reps.add(eq)
    for pts in sorted(reps):
        checks=[sum(1<<((i+x)%h) for x in pts) for i in range(h)]
        bas=kernel(checks)
        if 40*len(bas)>=9*h:
            yield pts,bas


def add(v,span):
    v=reduce_vector(v,span)
    if v:
        span[v.bit_length()]=v
    return bool(v)


def case(h,t,r,s,pts,basis):
    # u^h=1, v u v^-1=u^r, v^t=u^s. Coordinate i+h*j represents u^i v^j.
    size=h*t
    def mul(a,b):
        i,j=a%h,a//h
        k,l=b%h,b//h
        carry,m=divmod(j+l,t)
        return (i+pow(r,j,h)*k+carry*s)%h+h*m
    # Columns of right multiplication restricted to direct sum of local kernels.
    supports=[[i for i in range(h) if (w>>i)&1] for w in basis]
    tables=[[sum(1<<mul(j*h+i,y) for i in inds) for j in range(t) for inds in supports]
            for y in range(size)]
    local=t*len(basis)
    max_rank=local-(3*size+19)//20
    counts=Counter()
    survivors=[]
    for x,y in combinations(range(1,size),2):
        if gcd(t,gcd(x//h,y//h))!=1 or mul(x,y)==mul(y,x):
            continue
        counts['tested']+=1
        span={}
        for a,b,c in zip(tables[0],tables[x],tables[y]):
            add(a^b^c,span)
            if len(span)>max_rank:
                break
        if len(span)>max_rank:
            continue
        # A one-block cycle is nontrivial precisely when it is outside B ker A.
        logical_weight=min(w.bit_count() for w in words(basis)[1:]
                           if any(reduce_vector(w<<(h*j),span) for j in range(t)))
        counts['rate_qualified']+=1
        survivors.append(dict(x=x,y=y,k=2*(local-len(span)),pure_upper=logical_weight))
    return dict(h=h,index=t,action=r,twist=s,a=pts,counts=dict(counts),survivors=survivors)


def main():
    records=[]
    for h in (15,21):
        for t in range(2,7):
            for r in range(1,h):
                if pow(r,t,h)!=1 or r==1:
                    continue
                # Changing v to u^e v adds e*(1+r+...+r^(t-1)) to the twist.
                step=gcd(sum(r**i for i in range(t)),h)
                for s in range(step):
                    if (r-1)*s%h:
                        continue
                    for a,bas in motifs(h):
                        records.append(case(h,t,r,s,a,bas))
    counts=Counter()
    for row in records:
        counts.update(row['counts'])
    out=dict(counts=dict(counts),presentations_and_motifs=len(records),records=records)
    Path(__file__).with_name('extension-results.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(dict(counts),len(records))
    print(Counter((r['h'],r['index'],s['k'],s['pure_upper']) for r in records for s in r['survivors']))


if __name__=='__main__':
    main()
