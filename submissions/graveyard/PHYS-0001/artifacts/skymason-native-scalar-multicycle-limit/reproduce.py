#!/usr/bin/env python3
"""Exact GF(2) controls for native six-weight scalar multicycle codes."""
from itertools import combinations, combinations_with_replacement, product, permutations
from math import comb
from collections import Counter
import json, random

def echelon(rows):
    p={}
    for w in rows:
        z=red(w,p)
        if z:p[z.bit_length()-1]=z
    return p

def red(z,p):
    while z and z.bit_length()-1 in p:
        z^=p[z.bit_length()-1]
    return z

def combine(fn,w):
    remain=w
    z=0
    while remain:
        v=remain&-remain;remain^=v;z^=fn[v.bit_length()-1]
    return z

def gf_distance(cols,opp,maximum):
    for w in range(1,maximum+1):
        left=w//2;right=w-left
        table={}
        for js in combinations(range(len(cols)),left):
            s=v=0
            for j in js:s^=cols[j];v^=1<<j
            old=table.setdefault(s,v)
            if red(v^old,opp):return v^old
        for js in combinations(range(len(cols)),right):
            s=v=0
            for j in js:s^=cols[j];v^=1<<j
            if s in table and red(v^table[s],opp):return v^table[s]
    return 0

def group(lens):
    el=list(product(*(range(l) for l in lens)))
    idx={t:i for i,t in enumerate(el)}
    n=len(el)
    def mul(a,b):return idx[tuple((u+v)%l for u,v,l in zip(el[a],el[b],lens))]
    return n,mul

def matrix(lens,polys,i):
    t=len(polys)
    N,mul=group(lens)
    def boundary(deg):
        upper=list(combinations(range(t),deg))
        lower=list(combinations(range(t),deg-1))
        lookup={x:j for j,x in enumerate(lower)}
        out=[]
        for ss,g in product(upper,range(N)):
            v=0
            for a in ss:
                r=lookup[tuple(b for b in ss if a!=b)]
                for h in polys[a]:v^=1<<(r*N+mul(g,h))
            out.append(v)
        return out,len(lower)*N
    def transpose(cols,rows):
        out=[0]*rows
        for i,col in enumerate(cols):
            while col:
                w=col&-col;col^=w;out[w.bit_length()-1]^=1<<i
        return out
    XC,mx=boundary(i);Z,n=boundary(i+1)
    X=transpose(XC,mx);ZC=transpose(Z,n)
    assert len(XC)==n
    assert all(not combine(XC,z) for z in Z)
    assert max(map(int.bit_count,X+Z))<=6
    return (X,Z),(XC,ZC)

def verify_case(lens,polys,i,exact_limit=0):
    (X,Z),(XC,ZC)=matrix(lens,polys,i)
    n=len(XC)
    px,pz=map(echelon,(X,Z))
    k=n-len(px)-len(pz)
    w=None
    if exact_limit:
        cz=gf_distance(XC,pz,exact_limit)
        cx=gf_distance(ZC,px,exact_limit)
        witnesses=[]
        for v,c,b in ((cz,XC,pz),(cx,ZC,px)):
            if v:
                assert not combine(c,v) and red(v,b)
                witnesses.append(v)
        assert witnesses,(lens,polys,i,exact_limit)
        v=min(witnesses,key=int.bit_count)
        w=v.bit_count()
    return n,k,w

def binomials(lens,degree,i,active,threshold=True):
    N,mul=group(lens);hist=Counter();near=Counter()
    for h in combinations_with_replacement(range(1,N),active):
        seen={0};q=[0]
        for x in q:
            for y in h:
                z=mul(x,y)
                if z not in seen:seen.add(z);q.append(z)
        if len(seen)!=N:continue
        P=[(0,x) for x in h]+[()]* (degree-active)
        n,k,d=verify_case(lens,P,i,7)
        assert (n,k)==(comb(degree,i)*N,comb(degree,i))
        if threshold:assert 20*k>=3*n
        hist[d]+=1
    return dict(group=lens,t=degree,i=i,nonzero=active,histogram=dict(sorted(hist.items())))

def main():
    groups=[(2,),(3,),(4,),(2,2),(5,),(6,)]
    result=[binomials(G,t,i,s) for G in groups for t,i,s in ((3,1,3),(4,2,3),(4,2,4))]
    assert all(set(r["histogram"])<={2} for r in result if r["nonzero"]==3)
    outsider=[binomials((7,),3,1,3,False),binomials((7,),4,2,4,False)]
    assert 3 in outsider[0]["histogram"]
    rng=random.Random(43991)
    checks=[]
    for L,t,i,act in [((5,),3,1,3),((2,3),4,2,4),((3,3),3,2,3),((2,2,2),4,2,3),((8,),4,2,4),((3,4),4,2,4),((2,2,3),4,2,4)]:
        N,mul=group(L)
        for _ in range(4):
            h=[rng.randrange(1,N) for _ in range(act)]
            seen={0};Q=[0]
            for x in Q:
                for y in h:
                    z=mul(x,y)
                    if z not in seen:seen.add(z);Q.append(z)
            assert N%len(seen)==0
            n,k,_=verify_case(L,[(0,j) for j in h]+[()]*(t-act),i)
            assert k*N==comb(t,i)*N*(N//len(seen))
            checks.append(dict(group=L,shifts=h,i=i,t=t,n=n,k=k,components=N//len(seen)))
    degenerate=[]
    for L,t,i,polys,kpositive in [
        ((5,),3,1,[(0,),(0,1),(0,2)],False),
        ((4,),3,1,[(0,1,2),(0,2,3),()],False),
        ((4,),3,1,[(0,1),(0,2),()],True),
        ((4,),3,2,[(0,1),(0,2),()],True),
        ((6,),4,2,[(0,1,2,3),(0,3),(),()],True),
        ((6,),5,2,[(0,1),(0,2),(0,3),(),()],True),
        ((6,),5,3,[(0,1),(0,2),(0,3),(),()],True),
        ((6,),6,3,[(0,1),(0,2),(0,3),(),(),()],True),
        ((4,),6,5,[(),(),(),(),(),()],True)]:
        n,k,d=verify_case(L,polys,i,int(kpositive))
        assert bool(k)==kpositive and (not kpositive or d==1)
        degenerate.append(dict(group=L,t=t,i=i,n=n,k=k,d=d))
    examples=[]
    for q,h in ((5,(1,1,2,2)),(6,(1,1,2,3))):
        P=[(0,x) for x in h]
        n,k,d=verify_case((q,),P,2,4)
        assert (n,k,d)==(6*q,6,4)
        (X,Z),(XC,ZC)=matrix((q,),P,2)
        v=gf_distance(XC,echelon(Z),4)
        assert v and not combine(XC,v) and red(v,echelon(Z))
        examples.append(dict(group=q,shifts=h,n=n,k=k,d=d,Z_witness=[j for j in range(n) if v>>j&1]))
    print(json.dumps(dict(high_rate_exact=result,examples=examples,seven_element_controls=outsider,
                          component_checks=checks,degenerate_checks=degenerate),indent=2))
if __name__=='__main__':main()
