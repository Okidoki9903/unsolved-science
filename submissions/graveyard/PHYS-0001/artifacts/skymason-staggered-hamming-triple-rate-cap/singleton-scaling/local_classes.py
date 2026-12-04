#!/usr/bin/env python3
"""Exact six-site classification for staggered singleton corners."""
from itertools import combinations
from collections import Counter
import json
U={0,7,25,30,42,45,51,52};D={0,11,21,30,38,45,51,56}
assert D=={v for v in range(64) if all((u&v).bit_count()%2==0 for u in U)}
def allpairs(F):
    for a,b in combinations(F,2):
        for c,d in combinations(set(F)-{a,b},2):
            if (a,b)<(c,d):yield ((a,b),(c,d))
def bal2(U,P,s):
    W=[w for w in U if not(w>>s&1)];assert len(W)==4
    a,b=P
    def p(w,r):return tuple(w>>j&1 for j in r)
    L={p(w,a) for w in W}; R={p(w,b) for w in W}
    assert len({(p(w,a),p(w,b)) for w in W})==4
    if len(L)==len(R)==2:
        assert L==R=={(0,0),(1,1)};return 'independent'
    elif min(len(L),len(R))==2:
        assert ({(0,0),(1,1)} in (L,R)) and max(len(L),len(R))==4
        return 'mixed'
    else:
        assert len(L)==len(R)==4
        if all(sum(p(w,a))==sum(p(w,b)) for w in W):return 'permutation'
        return 'nonpermutation'
def no_twists_projection(U,P,s):
    return {tuple(w>>i&1 for i in (*P,s)) for w in U}
if __name__=='__main__':
    bal=Counter(); imbal=Counter(); one=Counter();single=Counter(); examples={}
    for P in allpairs(range(6)):
        q=set(range(6))-set(P[0]+P[1]);assert len(q)==2
        a,b=P
        shear=any(((w>>a[0]^w>>a[1])&1) and not((w>>b[0]|w>>b[1])&1) or
                  ((w>>b[0]^w>>b[1])&1) and not((w>>a[0]|w>>a[1])&1) for w in U)
        kind='gaugeable' if shear else 'exceptional'
        imbal[kind]+=1
        if shear:
            options=[(i,Q) for E,Q in (P,P[::-1]) for i,j in (E,E[::-1])
                     if any(w>>i&1 and not(w>>j&1) and not any(w>>t&1 for t in Q) for w in U)]
            assert any(len(no_twists_projection(U,Q,i))==8 for i,Q in options)
        if not shear:
            assert {sum((w>>i&1)<<j for j,i in enumerate(a+b)) for w in U}=={x for x in range(16) if x.bit_count()%2==0}
        for fixed in q:
            free=next(iter(q-{fixed}))
            x,y=bal2(U,P,fixed),bal2(D,P,free)
            bal[x,y]+=1
            examples.setdefault(x,dict(pairs=P,fixed=fixed,free=free))
    for p in combinations(range(6),2):
        for s in set(range(6))-set(p):
            L=no_twists_projection(U,p,s)
            if len(L)==8:one['gaugeable']+=1
            else:
                assert len(L)==4
                z=63^(sum(1<<j for j in (*p,s)));assert z in U and z.bit_count()==3
                one['short_word']+=1
        for ss in combinations(set(range(6))-set(p),2):
            A=[w for w in U if all(not(w>>j&1) for j in ss)]
            B=[w for w in D if all(not(w>>j&1) for j in set(range(6))-set((*p,*ss)))]
            assert len(A)==len(B)==2
            h0=sum(A[1]>>i&1 for i in p);h1=sum(B[1]>>i&1 for i in p)
            assert h0==h1 and h0 in (1,2)
            single[str(h0)]+=1
    print(json.dumps(dict(balanced={'/'.join(k):v for k,v in sorted(bal.items())},
        imbalanced_two=imbal,imbalanced_one=one,balanced_one=single,examples=examples),indent=2))
