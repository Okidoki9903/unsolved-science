#!/usr/bin/env python3
"""Exact full CSS ranks for unbalanced disjoint-pair/singleton A corners."""
from itertools import product
import json,random
from collections import Counter

def bits(x):
    while x:
        y=x&-x;yield y.bit_length()-1;x^=y
def mask(xs):
    return sum(1<<i for i in xs)
def rank(rows):
    b={}
    for x in rows:
        while x:
            j=x.bit_length()-1
            if j not in b:b[j]=x;break
            x^=b[j]
    return len(b)
def cyc(n):return [[(a+b)%n for b in range(n)] for a in range(n)]
def dih(n):
    return [[2*((a//2+(-1 if a%2 else 1)*(b//2))%n)+((a^b)&1) for b in range(2*n)] for a in range(2*n)]
def E(P):return [mask((t[0],j)) for t in P for j in t[1:]]
def R(P):return list(map(mask,P))
U=[mask(t) for t in [(0,1,2),(0,3,4),(1,3,5)]]
W=[mask(t) for t in [(0,2,4),(1,2,5),(3,4,5)]]
def check(T,A,B,Ps,F,I,Q0,Q1):
    N=len(T);e=len(B);n=6*e*N
    V=R(Ps)+[1<<j for j in F];D=R(Ps)+[1<<j for j in I];a=len(V)
    assert a!=3 and 1<=a<=5 and len(D)==6-a
    assert all(not (x&y).bit_count()%2 for x,y in product(V,D))
    m0,m1=len(Q0),len(Q1)
    ia=[[T[j].index(g) for g in range(N)] for j in A]
    ib=[[next(h for h in range(N) if T[h][j]==g) for g in range(N)] for j in B]
    def tensor(L,H,chart):
        return [mask((chart(g,i,j)*6+i)*e+j for i in bits(u) for j in bits(v))
                for g,u,v in product(range(N),L,H)]
    X=tensor(U,E(Q0),lambda g,i,j:g)+tensor(V,R(Q1),lambda g,i,j:ib[j][ia[i][g]])
    Z=tensor(D,R(Q0),lambda g,i,j:ia[i][g])+tensor(W,E(Q1),lambda g,i,j:ib[j][g])
    for x,z in product(X,Z):assert (x&z).bit_count()%2==0
    assert max(x.bit_count() for x in X+Z)<=6
    assert len(X)+len(Z)==n+(3-a)*(m0-m1)*N
    Dx,Dz=len(X)-rank(X),len(Z)-rank(Z)
    k=(a-3)*(m0-m1)*N+Dx+Dz
    c0,c1=[{j:b for b,p in enumerate(t) for j in p} for t in (Q0,Q1)]
    M=[0]*(m0*N)
    for g,j in product(range(N),range(e)):M[c0[j]*N+g]^=1<<(c1[j]*N+T[g][B[j]])
    r=rank(M)
    t0,t1=[sum(len(t)==3 for t in Q) for Q in (Q0,Q1)]
    dd=[[0]*n for _ in range(2)]
    for H,d in zip((X,Z),dd):
        for w in H:
            for j in bits(w):d[j]+=1
    hh=sum(min(x,y)>=3 for x,y in zip(*dd));assert hh<=3*(t0+t1)*N
    def sr(H,S):
        s=mask(S)
        return max(1,rank(w&s for w in H))
    lx,lz=sr(W,F),sr(U,I);assert lx+lz>=3
    assert Dx<=(a-lx)*(m1*N-r) and Dz<=(6-a-lz)*(m0*N-r)
    assert k<=(m0+m1+max(m0,m1))*N-3*r
    if t0==m0 and t1==m1:assert 9*k<=n
    return dict(n=n,k=k,a=a,rank_B=r,dependencies=[Dx,Dz],elimination=[lx,lz],high_high=hh)
def main():
    rng=random.Random(951);out=[]
    def partition(e):
        t=rng.choice([t for t in range(e//3+1) if (e-3*t)%2==0])
        p=list(range(e));rng.shuffle(p)
        return [tuple(p[3*j:3*j+3]) for j in range(t)]+[tuple(p[j:j+2]) for j in range(3*t,e,2)]
    k23=(((0,1,2),(3,4,5)),((0,3),(1,4),(2,5)))
    twin=(((0,1),(2,3,4)),((0,1,2),(3,4)))
    for G in [cyc(1),cyc(3),cyc(7),cyc(15),dih(4),dih(7)]:
        N=len(G)
        for a in (1,2,4,5):
            for p in range(min(a,6-a)+1):
                f=a-p
                for repeat in range(6):
                    arr=list(range(6));rng.shuffle(arr)
                    P=[arr[j:j+2] for j in range(0,2*p,2)]
                    F=arr[2*p:2*p+f];I=arr[2*p+f:]
                    A=[rng.randrange(N) for _ in arr]
                    for Q in P:
                        if repeat%2==0:A[Q[1]]=A[Q[0]]
                    if repeat in (0,1):Q0,Q1=k23;e=6
                    elif repeat in (2,3):Q0,Q1=twin;e=5
                    else:
                        e=rng.randrange(6,13)
                        Q0,Q1=partition(e),partition(e)
                    if repeat%2:Q0,Q1=Q1,Q0
                    B=[rng.randrange(N) for _ in range(e)] if repeat>=4 else [0]*e
                    out.append(check(G,A,B,P,F,I,Q0,Q1))
    print(json.dumps(dict(controls=out,rate_qualified=sum(20*x['k']>=3*x['n'] for x in out),
        maximum_rate=max(x['k']/x['n'] for x in out)),indent=2))
if __name__=='__main__':main()
