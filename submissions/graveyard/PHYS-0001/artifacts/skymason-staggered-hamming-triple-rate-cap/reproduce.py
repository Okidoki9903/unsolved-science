#!/usr/bin/env python3
"""Independent GF(2) full CSS and factor-rank checks for the staggered Tanner bound."""
from itertools import combinations, product
import json, random

def mask(xs):return sum(1<<i for i in xs)
def ids(x):
    while x:
        lo=x&-x;yield lo.bit_length()-1;x^=lo
def rank(rows):
    piv={}
    for v in rows:
        while v:
            i=v.bit_length()-1
            if i not in piv:piv[i]=v;break
            v^=piv[i]
    return len(piv)
def span(rows):
    V={0}
    for r in rows:V|={v^r for v in V}
    return V
def small_basis(words):
    B=[]
    for w in sorted(set(words),key=lambda t:(t.bit_count(),t)):
        if w and rank(B+[w])>len(B):B.append(w)
    return B
def dual(rows,s):
    return small_basis(v for v in range(1<<s) if all((v&r).bit_count()%2==0 for r in rows))
def even(P):return [mask((b[0],x)) for b in P for x in b[1:]]
def rep(P):return [mask(b) for b in P]
def colors(P):return {j:k for k,x in enumerate(P) for j in x}
def cyc(n):return [[(g+h)%n for h in range(n)] for g in range(n)]
def dih(n):return [[2*((g//2+(-1 if g%2 else 1)*(h//2))%n)+((g^h)&1) for h in range(2*n)] for g in range(2*n)]
def torus(a,b):return [[((i//b+j//b)%a)*b+(i+j)%b for j in range(a*b)] for i in range(a*b)]
def s3():
    from itertools import permutations
    p=list(permutations(range(3))); ix={v:i for i,v in enumerate(p)}
    return [[ix[tuple(a[b[i]] for i in range(3))] for b in p] for a in p]
def checks_orthogonal(X,Z,n):
    cols=[set() for _ in range(n)]
    for k,z in enumerate(Z):
        for j in ids(z):cols[j].add(k)
    for x in X:
        s=set()
        for j in ids(x):s^=cols[j]
        assert not s
def case(group,T,A,B,P,Q0,Q1,label):
    N=len(T);b=len(B);m=b//3;n=6*b*N
    assert b==3*m and len(Q0)==len(Q1)==m and all(len(t)==3 for t in Q0+Q1)
    U=[mask(x) for x in [(0,1,2),(0,3,4),(1,3,5)]]
    Ud=dual(U,6); V=rep(P)
    assert rank(U)==rank(Ud)==rank(V)==3 and set(V)==set(dual(V,6))
    assert max(x.bit_count() for x in U+Ud)==3
    assert min(x.bit_count() for x in span(U)-{0})==min(x.bit_count() for x in span(Ud)-{0})==3
    IA=[[T[a].index(g) for g in range(N)] for a in A]
    IB=[[next(h for h in range(N) if T[h][b]==g) for g in range(N)] for b in B]
    def loc(U,V,chart):
        return [mask((chart(g,i,j)*6+i)*b+j for i in ids(u) for j in ids(v))
                for g,u,v in product(range(N),U,V)]
    X=loc(U,even(Q0),lambda g,i,j:g)+loc(V,rep(Q1),lambda g,i,j:IB[j][IA[i][g]])
    Z=loc(V,rep(Q0),lambda g,i,j:IA[i][g])+loc(Ud,even(Q1),lambda g,i,j:IB[j][g])
    assert len(X)==len(Z)==9*m*N and max(map(int.bit_count,X+Z))==6
    checks_orthogonal(X,Z,n)
    rx,rz=rank(X),rank(Z)
    cx,cz=len(X)-rx,len(Z)-rz
    c0,c1=colors(Q0),colors(Q1)
    # Use parity/XOR, not integer sum, when parallel shifted edges cancel.
    MB=[0]*(m*N); BT=[0]*(m*N)
    for g,j in product(range(N),range(b)):
        i=c0[j]*N+g;h=c1[j]*N+T[g][B[j]]
        MB[i]^=1<<h; BT[h]^=1<<i
    rB=rank(MB)
    assert rank(BT)==rB and 3*rB>=m*N and all(MB) and all(BT)
    assert max(map(int.bit_count,MB+BT))<=3
    q=m*N-rB
    # Independently compute X and Z dependencies from lifted repetition coefficients.
    cP=colors(P)
    def dependency(H,M,shift):
        eq=[]
        for p in range(3):
            for row in M:eq.append(row<<(m*N*p))
        for r,g,b in product(H,range(N),range(m)):
            eqn=0
            for i in ids(r):eqn^=1<<((m*cP[i]+b)*N+shift(i,g))
            eq.append(eqn)
        return 3*m*N-rank(eq)
    assert (cx,cz)==(dependency(Ud,MB,lambda i,g:T[A[i]][g]),
                     dependency(U,BT,lambda i,g:T[A[i]][g]))
    k=n-rx-rz
    assert cx<=2*q and cz<=2*q and 27*k<=4*n and 20*k<3*n
    return dict(group=group,case=label,sheets=N,n=n,k=k,ranks=[rx,rz],B_rank=rB,
                X_dependency=cx,Z_dependency=cz,A=A,B=B,P=P,Q0=Q0,Q1=Q1)

def all_pairs(S):
    if not S:yield ();return
    for b in S[1:]:
        for rem in all_pairs(tuple(x for x in S[1:] if x!=b)):
            yield ((S[0],b),)+rem

def main():
    rng=random.Random(442)
    pairs=list(all_pairs(tuple(range(6))))
    triples=[(a,tuple(i for i in range(6) if i not in a)) for a in combinations(range(6),3) if 0 in a]
    groups=[(f'C{n}',cyc(n)) for n in (1,3,6,9,12,15,21,27,39,63,96)]
    groups += [(f'D{2*n}',dih(n)) for n in (3,6,9,15,24)]
    groups += [('S3',s3()),('C3xC9',torus(3,9)),('C3xC24',torus(3,24))]
    out=[]
    for label,T in groups:
        n=len(T); ids3=[a for a in range(1,n) if T[a][a]!=0 and T[a][T[a][a]]==0]
        for j in range(10):
            A=[rng.randrange(n) for _ in range(6)]
            B=[rng.randrange(n) for _ in range(6)]
            P=pairs[(j+len(out))%len(pairs)]
            Q0,Q1=triples[j],triples[(3*j+1)%len(triples)]
            if j%3==0 and ids3:
                u=ids3[0]; B=[0,u,T[u][u]]*2;Q0=Q1=triples[0]
            if j==0:A=[0]*6
            out.append(case(label,T,A,B,P,Q0,Q1,str(j)))
    for name,T in [('C12',cyc(12)),('D18',dih(9)),('C3xC15',torus(3,15))]:
        n=len(T)
        for m in (1,3,4,6,9):
            for z in range(3):
                x=list(range(3*m)); y=x.copy(); rng.shuffle(y)
                q0=tuple(tuple(x[j:j+3]) for j in range(0,3*m,3))
                q1=tuple(tuple(y[j:j+3]) for j in range(0,3*m,3))
                A=[rng.randrange(n) for _ in range(6)];B=[rng.randrange(n) for _ in x]
                out.append(case(name,T,A,B,pairs[(m+z)%15],q0,q1,f'wide-{m}-{z}'))
    # Align A labels pairwise to preserve the two-dimensional local overlap.
    q=((0,1,2),(3,4,5))
    # Select the pairing with the largest simultaneous local intersections.
    U=[mask(x) for x in [(0,1,2),(0,3,4),(1,3,5)]]
    p=max(pairs,key=lambda v:(len(span(U)&span(rep(v))),v))
    assert len(span(U)&span(rep(p)))==4 and len(span(dual(U,6))&span(rep(p)))==4
    for n in (3,9,21,39,63,96,192):
        T=cyc(n);a=[0]*6
        for z,ab in enumerate(p):
            for i in ab:a[i]=z
        c=[0,n//3,2*n//3]*2
        r=case(f'C{n}',T,a,c,p,q,q,'sharp')
        assert 27*r['k']==4*r['n']
        out.append(r)
    print(json.dumps(out,indent=2))

if __name__=='__main__':main()
