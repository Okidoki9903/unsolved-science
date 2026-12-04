#!/usr/bin/env python3
"""Exact original-coordinate CSS rank controls for all 15 pairings."""
from itertools import product
from collections import Counter
import json, random

U = (7, 25, 42)
D = (21, 38, 56)
EXCEPTION = ((0,5),(1,4),(2,3))

def pairs(s):
    if not s:
        yield ()
        return
    for v in s[1:]:
        for p in pairs(tuple(t for t in s if t not in (s[0],v))):
            yield ((s[0],v),)+p

def ids(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def mask(s):
    return sum(1<<x for x in s)

def span(rows):
    b={}
    for v in rows:
        while v:
            i=v.bit_length()-1
            if i not in b:
                b[i]=v
                break
            v^=b[i]
    return b

def rank(rows): return len(span(rows))
def cyc(n): return [[(a+b)%n for b in range(n)] for a in range(n)]
def dih(n): return [[2*((a//2+(-1 if a%2 else 1)*(b//2))%n)+((a^b)&1) for b in range(2*n)] for a in range(2*n)]

def groups():
    for n in (1,2,3,5,7,12):
        yield f'C{n}',cyc(n)
    for n in (3,4,5,6):
        yield f'D{2*n}',dih(n)

def partition(o,t):
    out=[tuple(o[3*i:3*i+3]) for i in range(t)]
    return out+[tuple(o[i:i+2]) for i in range(3*t,len(o),2)]

def check(T,A,B,p,q0,q1,equal_generator):
    N=len(T);e=len(B);n=6*e*N
    ax=[[T[a].index(g) for g in range(N)] for a in A]
    bx=[[next(h for h in range(N) if T[h][b]==g) for g in range(N)] for b in B]
    rep=lambda q: [mask(t) for t in q]
    even=lambda q: [mask((t[0],j)) for t in q for j in t[1:]]
    def rows(L,R,chart):
        return [mask((6*chart(g,i,j)+i)*e+j for i in ids(l) for j in ids(r))
                for g,l,r in product(range(N),L,R)]
    X=rows(U,even(q0),lambda g,i,j:g)+rows(rep(p),rep(q1),lambda g,i,j:bx[j][ax[i][g]])
    Z=rows(rep(p),rep(q0),lambda g,i,j:ax[i][g])+rows(D,even(q1),lambda g,i,j:bx[j][g])
    assert len(X)+len(Z)==n and max(map(int.bit_count,X+Z))<=6
    support=[0]*n;xd=[0]*n;zd=[0]*n
    for h,z in enumerate(Z):
        for b in ids(z):
            support[b]^=1<<h
            zd[b]+=1
    for x in X:
        s=0
        for b in ids(x):
            s^=support[b]
            xd[b]+=1
        assert not s
    t0=sum(len(q)==3 for q in q0);t1=sum(len(q)==3 for q in q1)
    hh=sum(x>=3 and z>=3 for x,z in zip(xd,zd))
    assert 2*e*hh <= (t0+t1)*n
    m0,m1=len(q0),len(q1)
    c0,c1=[{j:i for i,block in enumerate(q) for j in block} for q in (q0,q1)]
    M=[0]*(m0*N);Mt=[0]*(m1*N)
    for g,j in product(range(N),range(e)):
        a=N*c0[j]+g;b=N*c1[j]+T[g][B[j]]
        M[a]^=1<<b;Mt[b]^=1<<a
    assert rank(M)==rank(Mt)
    g0,g1=m0*N-rank(M),m1*N-rank(M)
    dx,dz=len(X)-rank(X),len(Z)-rank(Z);k=dx+dz
    if p!=EXCEPTION:
        assert dx<=g1 and dz<=g0
        if 20*k>=3*n: assert 10*hh<=n
    if equal_generator is not None:
        h=equal_generator;s=h;L=1
        while s:
            s=T[h][s];L+=1
        reps=sorted({min(orbit(T,h,g)) for g in range(N)})
        L2=len(reps);assert L*L2==N
        where={g:i for i,start in enumerate(reps) for g in orbit(T,h,start)}
        # A fixed coefficient is constant on each left orbit; restrict M and M^t.
        def qr(mat,rows_n,cols_n):
            out=[]
            for b,g in product(range(rows_n),reps):
                row=0
                for j in ids(mat[b*N+g]):
                    col,sh=divmod(j,N)
                    assert col<cols_n
                    row^=1<<(col*L2+where[sh])
                out.append(row)
            return rank(out)
        assert dx==2*(m1*L2-qr(M,m0,m1))
        assert dz==2*(m0*L2-qr(Mt,m1,m0))
        if L>=2 and 20*k>=3*n: assert 10*hh<=n
    return k,hh,n,dx,dz

def orbit(T,h,g):
    out=[g];x=T[h][g]
    while x!=g:
        out.append(x);x=T[h][x]
    return out

def main():
    assert all((u&v).bit_count()%2==0 for u,v in product(U,D))
    P=list(pairs(tuple(range(6))))
    classes={}
    for name,vec in (('U',U),('dual',D)):
        h=[mask(a for a,v in enumerate(vec) if (v>>b)&1) for b in range(6)]
        assert len(set(h))==6 and min(h)>0
        common=tuple(i for i in range(1,8) if i not in h)[0]
        assert tuple(p for p in P if len({h[i]^h[j] for i,j in p})==1)==(EXCEPTION,)
        assert {h[i]^h[j] for i,j in EXCEPTION}=={common}
        classes[name]={'six_coordinate_forms':h,'missing_form':common}
    rng=random.Random(439820)
    counts=Counter(); rates=Counter(); max_n=0; examples={}
    for name,T in groups():
        N=len(T)
        for p,index in product(P,range(14)):
            e,t,u=((12,0,2),(12,2,2),(12,4,2),(24,0,4),(24,6,8),(24,8,8),(36,8,10))[index%7]
            o=list(range(e));v=o[:];rng.shuffle(o);rng.shuffle(v)
            q0,q1=partition(o,t),partition(v,u)
            A=[rng.randrange(N) for _ in range(6)]
            B=[rng.randrange(N) for _ in range(e)]
            h=None
            if p==EXCEPTION and index<7:
                h=index%N
                hi=T[h].index(0)
                for i,j in p:
                    A[j]=T[A[i]][rng.choice((h,hi))]
            if index in (1,3,5):
                B=[0]*e
            k,hh,n,dx,dz=check(T,A,B,p,q0,q1,h)
            category='ordinary' if p!=EXCEPTION else 'exception/unaligned' if h is None else 'exception/aligned'
            counts[category]+=1;max_n=max(n,max_n)
            if 20*k>=3*n:
                rates[category]+=1
                examples.setdefault(category,dict(group=name,k=k,n=n,high_high=hh))
    # Sharp finite-rate controls: equal labels on repeated B pair edges
    # cancel M. Use them so the rate-qualified branch checks are non-vacuous.
    p=next(q for q in P if q!=EXCEPTION and len({(sum(((v>>q0)&1)<<i for i,v in enumerate(U)))^(sum(((v>>q1)&1)<<i for i,v in enumerate(U))) for q0,q1 in q})==2)
    Q=partition(list(range(24)),0)
    T=cyc(6)
    for p,A,h,category in (
        (p,[0]*6,None,'ordinary'),
        (EXCEPTION,[0,0,0,3,3,3],3,'exception/aligned')
    ):
        k,hh,n,_,_=check(T,A,[0]*24,p,Q,Q,h)
        assert 6*k==n and hh==0
        examples[category]=dict(group='C6',k=k,n=n,high_high=hh)
        counts[category]+=1
        rates[category]+=1
    print(json.dumps(dict(local_classes=classes,ordinary_pairings=14,exceptional_pairing=EXCEPTION,
                          exact_full_CSS_cases=counts,rate_qualified=rates,examples=examples,
                          maximum_n=max_n),indent=2,sort_keys=True))

if __name__=='__main__': main()
