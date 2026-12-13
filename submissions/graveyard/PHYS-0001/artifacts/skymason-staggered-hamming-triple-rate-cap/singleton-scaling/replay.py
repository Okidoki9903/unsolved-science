#!/usr/bin/env python3
"""Replay CSS rank, module identities, and original-coordinate witnesses."""
from itertools import product,combinations
from collections import Counter
import random,json
from local_classes import U,D,allpairs,bal2

def bits(x):
    while x:
        y=x&-x;yield y.bit_length()-1;x^=y
def mask(js):return sum(1<<j for j in js)
def reduce(x,B):
    while x and x.bit_length()-1 in B:x^=B[x.bit_length()-1]
    return x
def basis(vs):
    B={}
    for v in vs:
        r=reduce(v,B)
        if r:B[r.bit_length()-1]=r
    return B
def rank(vs):return len(basis(vs))
def null(rows,n):
    B=basis(rows)
    for j in range(n):
        if j in B:continue
        x=1<<j
        for i in sorted(B):
            if (B[i]&x).bit_count()&1:x|=1<<i
        yield x
def cyc(n):return [[(i+j)%n for j in range(n)] for i in range(n)]
def dih(n):
    return [[2*((a//2+(-1 if a%2 else 1)*(b//2))%n)+((a^b)&1) for b in range(2*n)] for a in range(2*n)]
def pairs_matrix(p):return list(map(mask,p))
def even(p):return [mask((t[0],j)) for t in p for j in t[1:]]
def small_basis(v):
    b=[];r=0
    for w in sorted(v,key=lambda x:(x.bit_count(),x)):
        if rank(b+[w])>r:b.append(w);r+=1
    return b
U0,D0=small_basis(U),[21,38,56]
assert rank(D0)==3 and set(D0)<=D
def setup(T,A,B,P,F,I,Q0,Q1):
    N=len(T);e=len(B);n=6*e*N
    V=pairs_matrix(P)+[1<<j for j in F];R=pairs_matrix(P)+[1<<j for j in I];a=len(V)
    IA=[[T[h].index(g) for g in range(N)] for h in A]
    IB=[[next(h for h in range(N) if T[h][j]==g) for g in range(N)] for j in B]
    def q(g,i,j):return (g*6+i)*e+j
    def tensor(L,D,chart):
        return [mask(q(chart(g,i,j),i,j) for i in bits(u) for j in bits(v))
                for g,u,v in product(range(N),L,D)]
    X=tensor(U0,even(Q0),lambda g,i,j:g)+tensor(V,pairs_matrix(Q1),lambda g,i,j:IB[j][IA[i][g]])
    Z=tensor(R,pairs_matrix(Q0),lambda g,i,j:IA[i][g])+tensor(D0,even(Q1),lambda g,i,j:IB[j][g])
    assert max(map(int.bit_count,X+Z))<=6
    colz=[[] for _ in range(n)]
    for j,row in enumerate(Z):
        for t in bits(row):colz[t].append(j)
    for row in X:
        c=set()
        for i in bits(row):c^=set(colz[i])
        assert not c
    RX,RZ=basis(X),basis(Z);k=n-len(RX)-len(RZ)
    m0,m1=len(Q0),len(Q1)
    c0,c1=[{j:b for b,p in enumerate(p0) for j in p} for p0 in (Q0,Q1)]
    M=[0]*(m0*N);MT=[0]*(m1*N)
    for g,j in product(range(N),range(e)):
        u=c0[j]*N+g;v=c1[j]*N+T[g][B[j]]
        M[u]^=1<<v;MT[v]^=1<<u
    r=rank(M);assert r==rank(MT)
    g0,g1=m0*N-r,m1*N-r
    out=dict(k=k,n=n,a=a,g0=g0,g1=g1,block_counts=[m0,m1])
    return out,X,Z,RX,RZ,IB,M,MT

def sh(v,a,T):
    N=len(T)
    return mask((j//N)*N+T[a][j%N] for j in bits(v))
def subgroup(T,gens):
    S={0};todo=[0]
    while todo:
        g=todo.pop()
        for h in gens:
            x=T[g][h]
            if x not in S:S.add(x);todo.append(x)
    return S
def ord_(a,T):return len(subgroup(T,[a]))
def diffrank(W,H,T):return rank(v^sh(v,h,T) for h in H for v in W)
def invdim(W,H,T):
    rows=[]
    for h in H:
        if not h:continue
        count=max((w.bit_length() for w in W),default=0)
        A=[0]*count
        for i,v in enumerate(W):
            for j in bits(v^sh(v,h,T)):A[j]^=1<<i
        rows+=A
    return len(W)-rank(rows)
def wt_small(T,A,B,P,F,I,X,Z,RX,RZ,IB,cap):
    N=len(T);e=len(B)
    rel=[T[T[A[i]].index(0)][A[j]] for i,j in P]
    for kind,left,fixed,H,R in [('X',U,I,Z,RX),('Z',D,F,X,RZ)]:
        choices=[u for u in left if u and not u&mask(fixed)]
        for i in range(N):
            for j in range(i,N):
                for v,w in product(choices,choices+[0]):
                    if w and i==j or v.bit_count()+w.bit_count()>cap:continue
                    z=(v<<(6*i))|(w<<(6*j))
                    if any((z>>(6*g+b)^z>>(6*T[h][g]+a))&1
                           for (a,b),h in zip(P,rel) for g in range(N)):continue
                    for color in range(e):
                        def q(x):
                            g,a=divmod(x,6)
                            if kind=='Z':g=IB[color][g]
                            return (g*6+a)*e+color
                        y=mask(q(x) for x in bits(z))
                        if reduce(y,R) and all(not (line&y).bit_count()%2 for line in H):
                            return [kind,list(bits(y))]
    return None
def fixed_ranks(M,T,shift,m):
    N=len(T);reps={min(g,T[shift][g]) for g in range(N)};ix={g:i for i,g in enumerate(sorted(reps))}
    def q(j):
        b,g=divmod(j,N)
        return b*len(reps)+ix[min(g,T[shift][g])]
    selected=[i for i in range(len(M)) if i%N in reps]
    barred=[0]*len(selected)
    for c,i in enumerate(selected):
        for j in bits(M[i]):barred[c]^=1<<q(j)
    return rank(barred)

def audit(T,A,B,P,F,I,Q0,Q1,kind):
    d,X,Z,RX,RZ,IB,M,MT=setup(T,A,B,P,F,I,Q0,Q1)
    a,k,g0,g1,n=(d[x] for x in ('a','k','g0','g1','n'));N=len(T);e=len(B)
    m0,m1=d['block_counts'];W=list(null(M,m1*N));Wp=list(null(MT,m0*N))
    rel=[T[T[A[i]].index(0)][A[j]] for i,j in P]
    h=len(subgroup(T,rel));d['H_order']=h
    if kind in ('extreme','near'):
        assert k==((3-a)*g1 if a<3 else (a-3)*g0)
        if k:
            w=wt_small(T,A,B,P,F,I,X,Z,RX,RZ,IB,3 if kind=='extreme' else 4)
            assert w;d['witness']=w
    elif kind=='const4':
        assert a==4 and k==g0 and 12*k<=n
    elif kind=='one4':
        assert a==4 and len(P)==1 and len(I)==1
        if g0:
            w=wt_small(T,A,B,P,F,I,X,Z,RX,RZ,IB,3);assert w;d['witness']=w
        else:assert 36*k<=n
    elif kind=='zero3' or kind=='one3':
        assert a==3
        if kind=='zero3' or not rel[0]:
            if k:
                w=wt_small(T,A,B,P,F,I,X,Z,RX,RZ,IB,6);assert w;d['witness']=w
        else:assert 12*k<=n
    elif kind=='exc4':
        assert a==4
        coin=len(W)-diffrank(W,rel,T);inv=invdim(Wp,rel,T)
        assert k==g0+coin+inv
        if h>=3:
            if any(ord_(z,T)>=3 for z in subgroup(T,rel)):assert 36*k<=5*n
            else:assert 48*k<=7*n
        elif h==1:
            if k:
                w=wt_small(T,A,B,P,F,I,X,Z,RX,RZ,IB,4);assert w;d['witness']=w
        elif not g0:assert 24*k<=n
        else:
            w=wt_small(T,A,B,P,F,I,X,Z,RX,RZ,IB,8);assert w,(kind,N,A,B,P,F,I,Q0,Q1,d);d['witness']=w
    elif kind=='independent':
        assert a==3
        assert k==sum(invdim(W,[h],T)+invdim(Wp,[h],T) for h in rel)
        if k:
            w=wt_small(T,A,B,P,F,I,X,Z,RX,RZ,IB,8)
            if w:d['witness']=w
            held=(rel[0]==rel[1] and ord_(rel[0],T)==2 and
                  invdim(W,rel,T)==len(W) and invdim(Wp,rel,T)==len(Wp))
            if 20*k>=3*n and held:
                r0=fixed_ranks(M,T,rel[0],m0);r1=fixed_ranks(MT,T,rel[0],m1)
                assert r0==r1 and m0==m1 and k==2*m0*N-4*r0
                assert 100*(e-2*m0)<=6*e
                deg=[[0]*n for _ in range(2)]
                for mat,row in zip((X,Z),deg):
                    for w in mat:
                        for j in bits(w):row[j]+=1
                hh=sum(x>=3 and y>=3 for x,y in zip(*deg))
                assert 100*hh<=6*n
                d['residual']=True;d['high_high']=hh
            if 20*k>=3*n:assert w or held
    elif kind in ('mixed','permutation','nonpermutation'):
        assert a==3
        if 20*k>=3*n:
            assert kind!='nonpermutation'
            w=wt_small(T,A,B,P,F,I,X,Z,RX,RZ,IB,8);assert w,(kind,N,A,B,P,F,I,Q0,Q1,d);d['witness']=w
    else:raise ValueError(kind)
    return dict(kind=kind,**d)

def main():
    rng=random.Random(51097);out=[]
    bm=[(((0,1),(2,3)),((0,2),(1,3))),(((0,1),(2,3,4)),((0,1,2),(3,4))),
        (((0,1,2),(3,4,5)),((0,3),(1,4),(2,5))),(((0,1),(2,3)),((0,1),(2,3)))]
    local=[]
    for P in allpairs(range(6)):
        Q=set(range(6))-set(P[0]+P[1])
        projection={sum((w>>i&1)<<j for j,i in enumerate(P[0]+P[1])) for w in U}
        local.append(('exc4' if all(z.bit_count()%2==0 for z in projection) else 'const4',P,list(Q),[]))
        for i in Q:local.append((bal2(U,P,i),P,list(Q-{i}),[i]))
    local += [('const4',(),list(F),sorted(set(range(6))-set(F))) for F in combinations(range(6),4)]
    local += [('zero3',(),list(F),sorted(set(range(6))-set(F))) for F in combinations(range(6),3)]
    for p in combinations(range(6),2):
        rest=set(range(6))-set(p)
        for i in rest:
            F=sorted(rest-{i})
            size=len({tuple(w>>j&1 for j in (*p,i)) for w in U})
            local.append(('const4' if size==8 else 'one4',(p,),F,[i]))
        for I in combinations(rest,2):local.append(('one3',(p,),sorted(rest-set(I)),list(I)))
    for a in (0,1,5,6):
        for P in [(),((0,1),)] if a in (1,5) else [()]:
            free=[j for j in range(6) if all(j not in t for t in P)]
            f=free[:a-len(P)];i=free[a-len(P):]
            local.append(('near' if a in (1,5) else 'extreme',P,f,i))
    kinds=sorted(set(x[0] for x in local))
    for label,T in [(f'C{n}',cyc(n)) for n in (2,3,4,6,9)]+[(f'D{2*n}',dih(n)) for n in (2,3,4,6)]:
        N=len(T)
        for kind in kinds:
            options=[v for v in local if v[0]==kind]
            for test in range(10):
                _,P,F,I=rng.choice(options)
                Q0,Q1=bm[test%len(bm)]
                e=sum(map(len,Q0));A=[rng.randrange(N) for _ in range(6)];B=[rng.randrange(N) for _ in range(e)]
                if test%3==0:B=[0]*e
                elif test%3==1:
                    inv=[h for h in range(1,N) if ord_(h,T)==2]
                    if inv and kind=='independent':
                        h=inv[0]
                        Q0=Q1=((0,1),(2,3));e=4
                        for i,j in P:A[i]=0;A[j]=h
                        B=[0,h,0,h]
                elif test%3==2:
                    for i,j in P:A[j]=A[i]
                out.append(dict(group=label,**audit(T,A,B,P,F,I,Q0,Q1,kind)))
    s=Counter()
    for w in out:
        s[w['kind']]+=1
        s['witnesses']+=bool(w.get('witness'));s['residual']+=bool(w.get('residual'))
        s['rate_qualified']+=20*w['k']>=3*w['n']
    assert s['residual']>0 and s['witnesses']>100
    print(json.dumps(dict(counts=s,controls=out),indent=2))
if __name__=='__main__':main()
