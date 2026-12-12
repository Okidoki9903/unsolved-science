#!/usr/bin/env python3
"""Compute a residual graphic logical witness and cross-check the dimension."""
import json, math, random
from collections import deque

def basis(rows, order):
    work=list(rows)
    pivots=[]
    r=0
    for j in order:
        i=next((i for i in range(r,len(work)) if work[i]>>j&1),None)
        if i is None:
            continue
        work[r],work[i]=work[i],work[r]
        for i in range(r+1,len(work)):
            if work[i]>>j&1:
                work[i]^=work[r]
        pivots.append(j)
        r+=1
    return work[:r],pivots

def synzero(x,H):
    return all(not ((x&h).bit_count()%2) for h in H)

def min_cycle(edges):
    adj={}
    best=None
    for j,u,v in edges:
        if u==v:
            return 1<<j
        adj.setdefault(u,[]).append((j,v))
        adj.setdefault(v,[]).append((j,u))
    for j,u,v in edges:
        seen={u:0}
        q=deque([u])
        while q and v not in seen:
            w=q.popleft()
            for i,t in adj[w]:
                if i!=j and t not in seen:
                    seen[t]=seen[w]|(1<<i)
                    q.append(t)
        if v in seen:
            w=seen[v]|(1<<j)
            if best is None or w.bit_count()<best.bit_count():
                best=w
    return best

def screen(H,G,n,exact=False):
    J=list(range(n))
    assert all(synzero(g,H) for g in G)
    cols=[tuple(i for i,h in enumerate(H) if h>>j&1) for j in J]
    T=[j for j in J if len(cols[j])>2]
    L=[j for j in J if len(cols[j])<=2]
    _,p=basis(G,T+L)
    Tmask=sum(1<<j for j in T)
    Lmask=((1<<n)-1)^Tmask
    rankH=len(basis(H,J)[1])
    k=n-rankH-len(p)
    a=len(basis([g&Tmask for g in G],J)[1])
    assert a==len(set(p)&set(T))
    remaining=set(L)-set(p)
    m=sum(1<<j for j in remaining)
    r=len(remaining)-len(basis([h&m for h in H],J)[1])
    assert r==len(L)-len(basis([h&Lmask for h in H],J)[1])-len(p)+a
    assert r>=k-len(T)+a
    es=[]
    for j in sorted(remaining):
        uv=cols[j]+(len(H),)*(2-len(cols[j]))
        es.append((j,*uv))
    w=min_cycle(es)
    assert (w is not None)==(r>0)
    if w is not None:
        assert not (w&~m) and synzero(w,H)
        assert len(basis(G+[w],J)[1])==len(p)+1
        if r>=2:
            assert w.bit_count()<=2+2*math.log(n)/math.log1p(2*(r-1)/n)+1e-9
    if exact:
        states=[0]
        for g in basis(G,J)[0]:
            states += [x^g for x in states]
        states=set(states)
        short=[]; allweights=[]
        for u in range(1,1<<n):
            if synzero(u,H):
                if not u&~m:
                    short.append(u.bit_count())
                    assert u not in states
                if u not in states:
                    allweights.append(u.bit_count())
        assert len(short)==(1<<r)-1
        assert min(short,default=None)==(w.bit_count() if w is not None else None)
        assert not short or min(allweights)<=min(short)
    return dict(n=n,k=k,heavy_columns=len(T),opposite_heavy_rank=a,
                residual_cycle_rank=r,witness_weight=None if w is None else w.bit_count(),
                witness_support=[] if w is None else [j for j in J if w>>j&1])

def published(N):
    def block_rows(bs):
        return [sum(1<<(j*N+(t-s)%N) for j,s in enumerate(b))
                for b in bs for t in range(N)]
    return (block_rows([(0,)*6,(0,1,3,8,12,18)]),
            block_rows([(0,-5,-5,0,12,12),(0,0,2,8,2,8)]))

def main():
    rng=random.Random(341)
    tally={"cases":0,"with_graphical_cycle":0,"formula_improves_over_t":0,
           "shortened_rank_exceeds_lower_bound":0}
    for _ in range(700):
        n=rng.randrange(4,12); m=rng.randrange(2,8)
        cs=[rng.sample(range(m),rng.randrange(min(m,4)+1))
            if rng.randrange(3)==0 else rng.sample(range(m),rng.randrange(3))
            for _ in range(n)]
        H=[sum(1<<j for j,c in enumerate(cs) if i in c) for i in range(m)]
        ker=[u for u in range(1,1<<n) if synzero(u,H)]
        G=rng.sample(ker,rng.randrange(min(len(ker),n)+1))
        o=screen(H,G,n,True)
        tally["cases"]+=1
        tally["with_graphical_cycle"]+=o["residual_cycle_rank"]>0
        tally["formula_improves_over_t"]+=o["opposite_heavy_rank"]>0
        tally["shortened_rank_exceeds_lower_bound"]+=o["residual_cycle_rank"]>o["k"]-o["heavy_columns"]+o["opposite_heavy_rank"]
    controls=[]
    for N in (31,37,128):
        H,G=published(N)
        for X,Z in ((H,G),(G,H)):
            o=screen(X,Z,6*N)
            assert o["k"]==o["residual_cycle_rank"]==2*N+2
            assert o["witness_weight"]==6
            controls.append(o)
    print(json.dumps({"exact_small_css_checks":tally,"published_controls_X_then_Z":controls},indent=2))
if __name__=="__main__":
    main()
