#!/usr/bin/env python3
"""Finite group controls for equal-label twins and the simple K2,3."""
from itertools import product
import json, random

def ids(x):
    while x:
        t=x&-x;yield t.bit_length()-1;x^=t
def mask(xs):
    return sum(1<<i for i in xs)
def red(x,base):
    while x and x.bit_length()-1 in base:x^=base[x.bit_length()-1]
    return x
def basis(rows):
    base={}
    for x in rows:
        w=red(x,base)
        if w:base[w.bit_length()-1]=w
    return base
def cyc(n):
    return [[(i+j)%n for j in range(n)] for i in range(n)]
def dih(p):
    return [[2*((a//2+(-1 if a%2 else 1)*(b//2))%p)+((a^b)&1)
             for b in range(2*p)] for a in range(2*p)]
def even(Q):
    return [mask((t[0],i)) for t in Q for i in t[1:]]
U=[mask(t) for t in [(0,1,2),(0,3,4),(1,3,5)]]
W=[mask(t) for t in [(0,2,4),(1,2,5),(3,4,5)]]
assert not any((u&w).bit_count()%2 for u,w in product(U,W))
P=((0,5),(1,4),(2,3))
def case(T,A,B,Q0,Q1,mode):
    N=len(T);e=len(B);n=6*e*N
    ia=[[T[i].index(g) for g in range(N)] for i in A]
    ib=[[next(k for k in range(N) if T[k][j]==g) for g in range(N)] for j in B]
    def q(g,i,j):return (g*6+i)*e+j
    def tensor(A,B,f):
        return [mask(q(f(g,i,j),i,j) for i in ids(a) for j in ids(b))
                for g,a,b in product(range(N),A,B)]
    X=tensor(U,even(Q0),lambda g,i,j:g)+tensor(list(map(mask,P)),list(map(mask,Q1)),lambda g,i,j:ib[j][ia[i][g]])
    Z=tensor(list(map(mask,P)),list(map(mask,Q0)),lambda g,i,j:ia[i][g])+tensor(W,even(Q1),lambda g,i,j:ib[j][g])
    RX,RZ=basis(X),basis(Z)
    assert max(w.bit_count() for w in X+Z)==6
    assert not any((x&z).bit_count()%2 for x,z in product(X,Z))
    k=n-len(RX)-len(RZ)
    m0,m1=len(Q0),len(Q1)
    c0,c1=[{j:i for i,p in enumerate(c) for j in p} for c in (Q0,Q1)]
    mat=[0]*(m0*N)
    for g,j in product(range(N),range(e)):mat[c0[j]*N+g]^=1<<(c1[j]*N+T[g][B[j]])
    r=len(basis(mat))
    assert k<=2*((m0+m1)*N-2*r)
    if not k:return dict(n=n,k=0,rank_B=r)
    if mode=='twin0' or mode=='twin1':
        aa,bb=(RX,Z) if mode=='twin1' else (RZ,X)
        witnesses=(mask((q(g,i,0),q(g,i,1))) for g,i in product(range(N),range(6)))
    elif mode=='k23':
        assert r==N
        return dict(n=n,k=k,rank_B=r)
    else:
        raise ValueError(mode)
    w=next(x for x in witnesses if red(x,aa) and not any((r&x).bit_count()%2 for r in bb))
    return dict(n=n,k=k,rank_B=r,witness=list(ids(w)))

def main():
    R=random.Random(1029)
    p0=[(0,1),(2,3,4)];p1=[(0,1,2),(3,4)]
    c0=[(0,1,2),(3,4,5)];c1=[(0,3),(1,4),(2,5)]
    out=[]
    for name,T in [(f'C{n}',cyc(n)) for n in (1,2,3,7,15,23)]+[(f'D{2*n}',dih(n)) for n in (3,4,5,8,12)]:
        N=len(T)
        for h in range(10):
            A=[R.randrange(N) for _ in range(6)]
            if h%2==0:
                for p,q in P:A[q]=A[p]
            b=[R.randrange(N) for _ in range(5)];b[1]=b[0]
            for mode,(Q0,Q1) in [('twin0',(p0,p1)),('twin1',(p1,p0))]:
                out.append(dict(group=name,mode=mode,**case(T,A,b,Q0,Q1,mode)))
            g0=[R.randrange(N) for _ in range(2)]
            g1=[R.randrange(N) for _ in range(3)]
            shift=[T[T[g0[j//3]].index(0)][g1[j%3]] for j in range(6)]
            gauge=[g0[j//3] for j in range(6)]
            out.append(dict(group=name,mode='k23',**test_k23(T,A,shift,c0,c1,gauge)))
    print(json.dumps(out,indent=2))

def test_k23(T,A,B,Q0,Q1,gauge):
    out=case(T,A,B,Q0,Q1,'k23')
    if not out['k']:return out
    # Verify against the original checks, not only the trivial gauge.
    N=len(T);n=36*N
    ia=[[T[i].index(g) for g in range(N)] for i in A]
    ib=[[next(k for k in range(N) if T[k][j]==g) for g in range(N)] for j in B]
    def q(g,i,j):return (g*6+i)*6+j
    def tensor(A,B,f):
        return [mask(q(f(g,i,j),i,j) for i in ids(a) for j in ids(b))
                for g,a,b in product(range(N),A,B)]
    X=tensor(U,even(Q0),lambda g,i,j:g)+tensor(list(map(mask,P)),list(map(mask,Q1)),lambda g,i,j:ib[j][ia[i][g]])
    Z=tensor(list(map(mask,P)),list(map(mask,Q0)),lambda g,i,j:ia[i][g])+tensor(W,even(Q1),lambda g,i,j:ib[j][g])
    bx=basis(X)
    b=tuple(sorted(Q1[0]+Q1[1]))
    for i,g in product(range(6),range(N)):
        x=mask(q(T[g][gauge[j]],i,j) for j in b)
        if red(x,bx) and not any((z&x).bit_count()%2 for z in Z):
            out['witness']=list(ids(x));return out
    raise AssertionError('no weight-four ideal logical witness')
if __name__=='__main__':main()
