#!/usr/bin/env python3
"""Binary controls and exact determinant certificates for cyclic Fano lifts."""
from itertools import combinations, permutations, product
from collections import Counter
from math import gcd
import random,json
R=[7,28,42,49,73,82,100]
E=[(i,j) for i in range(7) for j in range(7) if R[i]>>j&1]
parent=list(range(14))
def root(i):
    while i!=parent[i]: i=parent[i]
    return i
F=[]
for i,j in E:
    a,b=root(i),root(j+7)
    if a!=b:parent[a]=b
    else:F.append((i,j))
assert len(F)==8 and len({root(i) for i in range(14)})==1

def det_cert():
    monomial=None; binomials={}
    for n in (4,5):
        for ri in combinations(range(7),n):
            for cj in combinations(range(7),n):
                terms=[tuple((i,j) for i,j in zip(ri,p) if (i,j) in F)
                       for p in permutations(cj) if all((i,j) in E for i,j in zip(ri,p))]
                if n==4 and len(terms)==1 and monomial is None:
                    monomial=(ri,cj,terms)
                if n==5 and len(terms)==2:
                    delta=set(terms[0])^set(terms[1])
                    if len(delta)==1:
                        edge=next(iter(delta))
                        binomials.setdefault(edge,(ri,cj,terms))
    assert monomial and set(binomials)==set(F)
    return dict(tree_edges=[e for e in E if e not in F],free_edges=F,
                monomial_minor=monomial,binomial_minors=[binomials[e] for e in F])

def basis(rows):
    p={}
    for x in rows:
        d=reduce(x,p)
        if d:p[d.bit_length()-1]=d
    return p

def reduce(x,p):
    while x and x.bit_length()-1 in p:x^=p[x.bit_length()-1]
    return x

def weights(t):
    A=[[None]*7 for _ in range(7)]
    for u,v in E:A[u][v]=0
    for (u,v),x in zip(F,t):A[u][v]=x
    return A

def factor(q,t):
    A=weights(t)
    return [sum(1<<(u*q+(g+A[u][i])%q) for u in range(7) if A[u][i] is not None)
            for i,g in product(range(7),range(q))]

def matrices(q,at,bt):
    A,B=weights(at),weights(bt)
    n=98*q
    U=[[0]*n for _ in range(2)];M=[[0]*(49*q) for _ in range(2)]
    def add(j,X,Z):
        for s,rows in enumerate((X,Z)):
            for r in rows:M[s][r]|=1<<j;U[s][j]|=1<<r
    for i,j,g in product(range(7),range(7),range(q)):
        add((7*i+j)*q+g,
            [(7*u+j)*q+(g+A[u][i])%q for u in range(7) if A[u][i] is not None],
            [(7*i+v)*q+(g-B[v][j])%q for v in range(7) if B[v][j] is not None])
    for u,v,g in product(range(7),range(7),range(q)):
        add((49+7*u+v)*q+g,
            [(7*u+j)*q+(g+B[v][j])%q for j in range(7) if B[v][j] is not None],
            [(7*i+v)*q+(g-A[u][i])%q for i in range(7) if A[u][i] is not None])
    assert set(map(int.bit_count,M[0]+M[1]))=={6}
    assert set(map(int.bit_count,U[0]+U[1]))=={3}
    for x in M[0]:
        s=0
        while x:
            t=x&-x;x^=t
            s^=U[1][t.bit_length()-1]
        assert not s
    return M,U

def light(cols,opp):
    seen={}
    for i,j in combinations(range(len(cols)),2):
        s=cols[i]^cols[j];u=(1<<i)^(1<<j)
        if s in seen:
            if reduce(u^seen[s],opp):return u^seen[s]
        else:seen[s]=u
    return 0

def replay(q,A,B,need_distance=False):
    M,U=matrices(q,A,B)
    bx,bz=map(basis,M)
    k=98*q-len(bx)-len(bz)
    record={'q':q,'A':A,'B':B,'n':98*q,'k':k,'components':gcd(q,*A,*B)}
    if need_distance:
        # Nonzero odd weights violate parity, and distinct columns rule out weight two.
        assert all(len(set(cols))==len(cols) for cols in U)
        wz,wx=light(U[0],bz),light(U[1],bx)
        assert any(w.bit_count()==4 for w in (wz,wx))
        for w,other in ((wz,M[0]),(wx,M[1])):
            assert all(not ((w&r).bit_count()%2) for r in other)
        record.update(distance=4,z_support=[i for i in range(98*q) if wz>>i&1],
                      x_support=[i for i in range(98*q) if wx>>i&1])
    return record

def nonabelian_minor_controls(cert):
    rng=random.Random(1145)
    S4=list(permutations(range(4)))
    lu={p:i for i,p in enumerate(S4)}
    def sym(x,y):return lu[tuple(S4[x][i] for i in S4[y])]
    def dih(x,y):
        return 2*((x//2+(1 if x%2==0 else -1)*(y//2))%8)+((x^y)&1)
    out={}
    for name,N,mul in (('D16',16,dih),('S4',24,sym)):
        hist=Counter()
        for _ in range(24):
            t=tuple(rng.randrange(N) for _ in F)
            A=weights(t)
            for j,((ri,cj,terms),edge) in enumerate(zip(cert['binomial_minors'],F)):
                h=t[j];s=1;g=h
                while g:g=mul(g,h);s+=1
                rows=[sum(1<<(i*N+v) for i,c in enumerate(cj) if A[r][c] is not None
                          for v in range(N) if mul(A[r][c],v)==x)
                      for r,x in product(ri,range(N))]
                assert len(basis(rows))==5*N-N//s
                hist[s]+=1
        out[name]=dict(sorted(hist.items()))
    return out

def main():
    zero=(0,)*8
    table={}
    for t in product(range(2),repeat=8):
        d=14-len(basis(factor(2,t)))
        assert 3<=d<=6
        if t!=zero:assert d<=5
        table[t]=d-3
    surv=[]
    for a,b in product(table,repeat=2):
        exact=2*(9+table[a]*table[b])
        if not (any(a) or any(b)):continue
        if 20*exact>=3*196:
            assert exact==30 and (a==zero or b==zero)
            res=replay(2,a,b,True)
            assert res['k']==exact
            surv.append(res)
    assert surv
    rng=random.Random(227)
    other=[]; k2_other=0
    for _ in range(48):
        a,b=[tuple(rng.randrange(2) for _ in F) for _ in range(2)]
        assert replay(2,a,b)['k']==2*(9+table[a]*table[b])
        k2_other+=1
    for q in (3,4,5,6,7,8,9,10,12,14,15,16,18,20,24,27,28,32):
        for _ in range(4):
            a,b=[tuple(rng.randrange(q) for _ in F) for _ in range(2)]
            record=replay(q,a,b)
            assert record['components']==1
            assert record['k']<=12*q+6
            other.append(record)
    h=surv[0]
    repeated=[replay(2*s,tuple(s*x for x in h['A']),tuple(s*x for x in h['B']),True) for s in (2,3,4)]
    assert all(t['k']==30*t['components'] for t in repeated)
    cert=det_cert()
    print(json.dumps(dict(determinants=cert,nonabelian_minor_controls=nonabelian_minor_controls(cert),base=replay(1,zero,zero,True),
                          q2_factor_doubled_length_histogram=dict(sorted(Counter(table.values()).items())),
                          q2_connected_pair_count=256**2-1,q2_rate_qualified=surv,extra_q2_rank_checks=k2_other,
                          larger_connected_cases=other,repeated_q2_controls=repeated),indent=2))

if __name__=='__main__':main()
