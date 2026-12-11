#!/usr/bin/env python3
from itertools import combinations,product
import json
F=[7,28,42,49,73,82,100]
D=[7,25,42,52,193,322,388,584,656,800]

def rank(R):
    p={}
    for v in R:
        while v:
            a=(v&-v).bit_length()
            if a not in p:p[a]=v;break
            v^=p[a]
    return len(p)

def tree(R):
    m=len(R);E=[(i,j) for i,j in product(range(m),repeat=2) if R[i]>>j&1]
    par=list(range(2*m));F=[]
    def root(i):
        while i!=par[i]:i=par[i]
        return i
    for i,j in E:
        u,v=root(i),root(j+m)
        if u!=v:par[u]=v
        else:F.append((i,j))
    assert len({root(i) for i in range(2*m)})==1
    return E,F

def cert_minors(R):
    m=len(R);base={7:4,10:6}[m];E,F=tree(R)
    lut={a:1<<i for i,a in enumerate(F)}
    def terms(rows,cols):
        cm=sum(1<<j for j in cols)
        rr=sorted(rows,key=lambda i:(R[i]&cm).bit_count());out=[]
        def walk(k,left,mask):
            if k==len(rr):
                out.append(mask);return
            y=R[rr[k]]&left
            while y:
                b=y&-y;y^=b
                walk(k+1,left^b,mask^lut.get((rr[k],b.bit_length()-1),0))
        walk(0,cm,0)
        return out
    def minors(d):
        for rs in combinations(range(m),d):
            for cs in combinations(range(m),d):
                yield rs,cs,terms(rs,cs)
    unit=next((rs,cs,ss) for rs,cs,ss in minors(base) if len(ss)==1)
    b={}
    for rs,cs,ss in minors(base+1):
        if len(ss)==2 and 1<=(ss[0]^ss[1]).bit_count()<=2:
            b.setdefault(ss[0]^ss[1],(rs,cs,ss))
    done=0;out=[]
    assert sum((1<<i) in b for i in range(len(F)))==({7:8,10:10}[m])
    for i in range(len(F)):
        if 1<<i in b:out.append(b[1<<i]);done|=1<<i
    while done!=(1<<len(F))-1:
        k=next(k for k in sorted(b) if (k&~done).bit_count()==1)
        done|=k;out.append(b[k])
    return dict(unit=unit,binomial=out,free_edges=F)

def factor_perms(R,labels,tab,right):
    N=len(tab);E,F=tree(R);assert len(labels)==len(F)
    L=dict(zip(F,labels))
    return {e:[tab[g][L.get(e,0)] if right else tab[L.get(e,0)][g] for g in range(N)] for e in E}

def factor_rank(R,P,N):
    return rank(sum(1<<(i*N+y[g]) for (i,k),y in P.items() if k==j)
                for j,g in product(range(len(R)),range(N)))

def full(A,B,la,lb,tab):
    N=len(tab);a,b=len(A),len(B)
    PA,PB=factor_perms(A,la,tab,False),factor_perms(B,lb,tab,True)
    IA={e:[p.index(g) for g in range(N)] for e,p in PA.items()}
    IB={e:[p.index(g) for g in range(N)] for e,p in PB.items()}
    X=[0]*(a*b*N);Z=[0]*(a*b*N)
    n=2*a*b*N;U=[[] for _ in range(n)]
    def add(j,xi,zi):
        for t in xi:X[t]|=1<<j
        for t in zi:Z[t]|=1<<j;U[j].append(t)
    for i,j,g in product(range(a),range(b),range(N)):
        add((i*b+j)*N+g,[(u*b+j)*N+p[g] for (u,k),p in PA.items() if k==i],
                         [(i*b+v)*N+p[g] for (v,k),p in PB.items() if k==j])
    for u,v,g in product(range(a),range(b),range(N)):
        add((a*b+u*b+v)*N+g,[(u*b+j)*N+p[g] for (h,j),p in IB.items() if h==v],
                              [(i*b+v)*N+p[g] for (h,i),p in IA.items() if h==u])
    assert set(map(int.bit_count,X+Z))=={6}
    for x in X:
        s=set()
        while x:
            l=x&-x;x^=l;s^=set(U[l.bit_length()-1])
        assert not s
    ss={0};queue=[0]
    for h in queue:
        for t in [tab[g][h] for g in la]+[tab[h][g] for g in lb]:
            if t not in ss:ss.add(t);queue.append(t)
    rr=(rank(X),rank(Z))
    return dict(n=n,k=n-sum(rr),rank_X=rr[0],rank_Z=rr[1],orbit=len(ss))

def dihedral(m):
    return [[2*((x//2 + (1 if x%2==0 else -1)*(y//2))%m)+((x^y)&1)
             for y in range(2*m)] for x in range(2*m)]

def V4():return [[x^y for y in range(4)] for x in range(4)]
def actual(group,tab):
    out=[]
    one=1;two=2 if group=='V4' else 3
    for A,B,k4,k8 in ((F,F,54,102),(F,D,78,150),(D,D,104,200)):
        a,b=len(A),len(B)
        za=(0,)*(a+1);zb=(0,)*(b+1)
        if (a,b)==(7,7):la,lb=za[:-2]+(one,two),zb
        else:la,lb=za,zb[:-2]+(one,two)
        r=full(A,B,la,lb,tab)
        assert r['orbit']==len(tab) and r['k']==(k4 if group=='V4' else k8)
        r.update(group=group,factors=(a,b),voltage_A=la,voltage_B=lb)
        out.append(r)
    return out
def split_lines():
    out=[]
    V=V4()
    for A,B in ((F,F),(F,D),(D,D)):
        labels=[]
        for R,x in ((A,1),(B,2)):
            t=next(v for v in product((0,x),repeat=len(R)+1) if any(v) and
                   factor_rank(R,factor_perms(R,v,V,False),4)==(4*({7:4,10:6}[len(R)])+2))
            labels.append(t)
        r=full(A,B,*labels,V)
        assert r['k']==2*(5 if A==F else 7)*(5 if B==F else 7) and r['orbit']==4
        r.update(labels=labels)
        out.append(r)
    return out

if __name__=='__main__':
    print(json.dumps(dict(minor_certificates=[cert_minors(R) for R in (F,D)],klein_extrema=actual('V4',V4()),split_line_extrema=split_lines(),
                          central_double_controls=actual('D8',dihedral(4))),indent=2))
