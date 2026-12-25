#!/usr/bin/env python3
from itertools import combinations, product
from math import gcd
from collections import Counter
import json,random

R7=[7,28,42,49,73,82,100]
R10=[7,25,42,52,193,322,388,584,656,800]

def petersen_double(R):
    pairs=list(combinations(range(5),2))
    P=[sum(1<<j for j,y in enumerate(pairs) if not set(x)&set(y)) for x in pairs]
    def overlap(A):
        return [[(r&s).bit_count() for s in A] for r in A]
    u,v=map(overlap,(R,P));p=[];used=set()
    lhs=[sum(1<<i for i in range(10) if R[i]>>j&1) for j in range(10)]
    rhs=sorted(sum(1<<i for i in range(10) if P[i]>>j&1) for j in range(10))
    def explore():
        i=len(p)
        if i==10:
            return sorted(sum(1<<p[k] for k in range(10) if m>>k&1) for m in lhs)==rhs
        for j in range(10):
            if j in used or any(u[i][k]!=v[j][l] for k,l in enumerate(p)):continue
            p.append(j);used.add(j)
            if explore():return True
            used.remove(j);p.pop()
        return False
    assert explore()
    return p

def tree(R):
    m=len(R); E=[(i,j) for i in range(m) for j in range(m) if R[i]>>j&1]
    p=list(range(2*m))
    def rt(i):
        while i!=p[i]:i=p[i]
        return i
    F=[]
    for i,j in E:
        a,b=rt(i),rt(m+j)
        if a!=b:p[a]=b
        else:F.append((i,j))
    assert len({rt(i) for i in range(2*m)})==1
    assert len(F)==m+1
    return E,F

def voltages(R,t):
    m=len(R);E,F=tree(R)
    ret=[[None]*m for _ in range(m)]
    for a,b in E:ret[a][b]=0
    assert len(t)==len(F)
    for (a,b),h in zip(F,t):ret[a][b]=h
    return ret

def determinants(R):
    m=len(R);rho={7:4,10:6}[m];E,F=tree(R)
    D={e:1<<i for i,e in enumerate(F)}
    def terms(rr,c):
        r=sorted(rr,key=lambda i:(R[i]&c).bit_count());got=[]
        def go(k,t,f):
            if k==len(rr):got.append(f);return
            z=R[r[k]]&t
            while z:
                x=z&-z;z^=x
                go(k+1,t^x,f^D.get((r[k],x.bit_length()-1),0))
        go(0,c,0)
        return got
    def minors(s):
        for r in combinations(range(m),s):
            for c in combinations(range(m),s):
                yield r,c,terms(r,sum(1<<j for j in c))
    u=next((r,c,t) for r,c,t in minors(rho) if len(t)==1)
    cert={}
    for r,c,t in minors(rho+1):
        if len(t)==2 and (t[0]^t[1]).bit_count()<=2:
            cert.setdefault(t[0]^t[1],(r,c,t))
    # Connect each selected alternate edge to ground through single or
    # two-voltage binomials; this implies integer lattice generation.
    seen=0; witness=[]
    while seen!=(1<<len(F))-1:
        k=next(k for k in sorted(cert) if (k&~seen).bit_count()==1)
        seen|=k;witness.append(cert[k])
    return dict(free_edges=F,unit_minor=u,binomial_minors=witness)

def red(w,p):
    while w and w.bit_length()-1 in p:
        w^=p[w.bit_length()-1]
    return w

def basis(rows):
    p={}
    for x in rows:
        v=red(x,p)
        if v:p[v.bit_length()-1]=v
    return p

def rank(A):return len(basis(A))

def factor(R,q,t):
    m=len(R);A=voltages(R,t)
    return [sum(1<<(u*q+(g+A[u][i])%q) for u in range(m) if A[u][i] is not None)
            for i,g in product(range(m),range(q))]

def product_code(S,T,q,as_,bs,dist=False):
    x,y=len(S),len(T);n=2*x*y*q
    A=voltages(S,as_);B=voltages(T,bs)
    U=[[0]*n for _ in range(2)];M=[[0]*(x*y*q) for _ in range(2)]
    def add(j,X,Z):
        for h,rr in enumerate((X,Z)):
            for r in rr:M[h][r]|=1<<j;U[h][j]|=1<<r
    for i,j,g in product(range(x),range(y),range(q)):
        add((y*i+j)*q+g,
            [(y*u+j)*q+(g+A[u][i])%q for u in range(x) if A[u][i] is not None],
            [(y*i+v)*q+(g-B[v][j])%q for v in range(y) if B[v][j] is not None])
    for u,v,g in product(range(x),range(y),range(q)):
        add((x*y+y*u+v)*q+g,
            [(y*u+j)*q+(g+B[v][j])%q for j in range(y) if B[v][j] is not None],
            [(y*i+v)*q+(g-A[u][i])%q for i in range(x) if A[u][i] is not None])
    assert set(map(int.bit_count,M[0]+M[1]))=={6}
    for z in M[0]:
        t=0
        while z:
            v=z&-z;z^=v;t^=U[1][v.bit_length()-1]
        assert not t
    B2=list(map(basis,M))
    D=dict(q=q,n=n,k=n-sum(map(len,B2)),A=as_,B=bs,components=gcd(q,*as_,*bs))
    if dist:
        assert all(set(map(int.bit_count,c))=={3} and len(set(c))==n for c in U)
        ws=[]
        for h,c in enumerate(U):
            seen={}
            for i,j in combinations(range(n),2):
                s=c[i]^c[j];w=(1<<i)^(1<<j)
                if s in seen and red(w^seen[s],B2[1-h]):
                    v=w^seen[s];assert v.bit_count()==4
                    assert all(not ((row&v).bit_count()%2) for row in M[h])
                    ws.append([k for k in range(n) if v>>k&1])
                    break
                seen.setdefault(s,w)
            else:ws.append([])
        assert any(ws)
        D.update(d=4,logical_supports_Z_then_X=ws)
    return D

def main():
    d={7:3,10:4}; zeros={7:(0,)*8,10:(0,)*11}
    verify=[product_code(S,T,1,zeros[len(S)],zeros[len(T)],True) for S,T in ((R7,R10),(R10,R10))]
    hist={};tables={}
    for R in (R7,R10):
        m=len(R);t={}
        for v in product(range(2),repeat=m+1):
            k=2*m-rank(factor(R,2,v))-d[m]
            assert 0<=k<=d[m] and (not any(v) or k<d[m])
            t[v]=k
        tables[m]=t
        hist[m]=dict(sorted(Counter(t.values()).items()))
    mixed=[]
    for v,t in tables[10].items():
        if t==3:
            assert any(v)
            rec=product_code(R7,R10,2,zeros[7],v,True)
            assert rec["k"]==42
            mixed.append(rec)
    rng=random.Random(418)
    ctrl=[]
    for S,T in ((R7,R10),(R10,R10)):
        for q in (2,3,4,5,6,8,9,12,16):
            for j in range(4):
                as_,bs=[tuple(rng.randrange(q) for _ in range(len(R)+1)) for R in (S,T)]
                if gcd(q,*as_,*bs)!=1:continue
                r=product_code(S,T,q,as_,bs)
                ceiling=(18*q+6) if len(S)==7 else (24*q+8)
                assert r['k']<=ceiling
                if q==2:
                    a,b=tables[len(S)][as_],tables[len(T)][bs]
                    assert r['k']==2*(d[len(S)]*d[len(T)]+a*b)
                ctrl.append(r)
    print(json.dumps(dict(desargues_support_iso=petersen_double(R10),minor_certificates=[determinants(R7),determinants(R10)],
                          finite_base_controls=verify,two_sheet_histograms=hist,mixed_two_sheet_survivors=mixed,
                          connected_binary_controls=ctrl),indent=2))
if __name__=='__main__':main()
