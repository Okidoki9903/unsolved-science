#!/usr/bin/env python3
"""Exact GF(2)[z] Smith reductions and independent binary rank checks."""
import json
from collections import Counter

N = 48

def matrices():
    A, B = ([[0]*N for _ in range(N)] for _ in range(2))
    def term(M, dst, src, h, a, b):
        for t in range(24):
            M[24*dst + (a*t+b)%24][24*src+t] ^= 1<<h
    for i in range(2):
        term(A,i,i,0,1,0)
        term(A,i,i,1,1,2)
        term(B,i,i,0,1,0)
    term(A,0,1,1,7,7)
    term(A,1,0,0,7,7)
    for dst,src,h,b in [(0,1,1,8),(0,1,3,10),(1,0,0,8),(1,0,2,22)]:
        term(B,dst,src,h,1,b)
    return A,B

def divmod2(x,y):
    assert y
    q=0
    while x and x.bit_length()>=y.bit_length():
        h=x.bit_length()-y.bit_length()
        q^=1<<h
        x^=y<<h
    return q,x

def mul(x,y):
    z=0
    while y:
        l = y & -y
        z ^= x << (l.bit_length()-1)
        y ^= l
    return z

def gcd(x,y):
    while y:
        x,y=y,divmod2(x,y)[1]
    return x

def matmul(a,b):
    cols=list(zip(*b))
    def dot(x,y):
        t=0
        for s,r in zip(x,y):
            t^=mul(s,r)
        return t
    return [[dot(r,c) for c in cols] for r in a]

def smith(rows):
    m,n=len(rows),len(rows[0])
    a=[list(r) for r in rows]
    for k in range(min(m,n)):
        p=min(((a[i][j].bit_length(),i,j) for i in range(k,m)
               for j in range(k,n) if a[i][j]), default=None)
        if p is None:
            break
        _,i,j=p
        a[k],a[i]=a[i],a[k]
        def col_swap(j):
            for r in a:
                r[k],r[j]=r[j],r[k]
        col_swap(j)
        while True:
            for i in range(k+1,m):
                if not a[i][k]:
                    continue
                q,_=divmod2(a[i][k],a[k][k])
                a[i]=[x^mul(y,q) for x,y in zip(a[i],a[k])]
                if a[i][k]:
                    a[i],a[k]=a[k],a[i]
                    break
            else:
                for j in range(k+1,n):
                    if not a[k][j]:
                        continue
                    q,_=divmod2(a[k][j],a[k][k])
                    for r in a:
                        r[j]^=mul(q,r[k])
                    if a[k][j]:
                        col_swap(j)
                        break
                else:
                    bad=next((i for i in range(k+1,m) for j in range(k+1,n)
                              if divmod2(a[i][j],a[k][k])[1]),None)
                    if bad is None:
                        break
                    a[k]=[x^y for x,y in zip(a[k],a[bad])]
    assert all(not a[i][j] or i==j for i in range(m) for j in range(n))
    ds=[a[i][i] for i in range(min(m,n))]
    assert all(not x or not divmod2(y,x)[1] for x,y in zip(ds,ds[1:]))
    return ds

def lift(M,q):
    rows=[0]*(len(M)*q)
    for i,r in enumerate(M):
        for j,v in enumerate(r):
            for h in range(v.bit_length()):
                if v>>h&1:
                    for u in range(q):
                        rows[i*q+(u+h)%q]^=1<<(j*q+u)
    return rows

def rank(rows):
    piv={}
    for x in rows:
        while x:
            i=x.bit_length()-1
            if i not in piv:
                piv[i]=x
                break
            x^=piv[i]
    return len(piv)

def main():
    A,B=matrices()
    assert matmul(A,B)==matmul(B,A)
    At,Bt=map(lambda x:list(zip(*x)),(A,B))
    ds=[smith(X+Y) for X,Y in ((A,B),(At,Bt))]
    assert all(all(x for x in d) for d in ds)
    assert [Counter(d) for d in ds]==[Counter({1:44,5:2,65:2})]*2
    verified=[]
    for q in range(2,65):
        modulus=(1<<q)|1
        null=[sum(gcd(f,modulus).bit_length()-1 for f in d) for d in ds]
        for i,(X,Y) in enumerate(((A,B),(At,Bt))):
            assert null[i]==N*q-rank(lift(X+Y,q)), (q,i)
        from math import gcd as integer_gcd
        assert sum(null)==4*(integer_gcd(2,q)+integer_gcd(6,q))
        assert 12*sum(null)<=2*N*q
        verified.append({"q":q,"n":2*N*q,"k":sum(null)})
    print(json.dumps({"smith_factors_in_coeff_bitmasks":ds,"independent_binary_rank_checks":verified},indent=2))

if __name__=="__main__":
    main()
