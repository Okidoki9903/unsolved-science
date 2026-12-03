"""Verify the archived binary logical witnesses using check supports, not graph search."""
from collections import Counter
from pathlib import Path
from itertools import product
import json

def rank(supports):
    pivots={}
    for support in supports:
        v=sum(1<<q for q in support)
        while v:
            b=v&-v
            if b not in pivots:
                pivots[b]=v
                break
            v^=pivots[b]
    return len(pivots)

def main():
    records=json.loads(Path(__file__).with_name('certificates.json').read_text())
    histogram=Counter(); params=set()
    assert len(records)==24 and Counter(x['prime'] for x in records)=={5:6,7:6,11:6,13:6}
    assert len({(str(x['A']),str(x['B'])) for x in records})==24
    for r in records:
        p=r['prime']
        def norm(m):
            return min(m,tuple(-x%p for x in m))
        def inv(m):
            a,b,c,d=m
            return norm((d,-b%p,-c%p,a))
        def mul(m,n):
            a,b,c,d=m; e,f,g,h=n
            return norm(((a*e+b*g)%p,(a*f+b*h)%p,(c*e+d*g)%p,(c*f+d*h)%p))
        G=[m for m in product(range(p),repeat=4)
           if (m[0]*m[3]-m[1]*m[2])%p==1 and m==norm(m)]
        N=len(G); idx={g:i for i,g in enumerate(G)}
        A=list(map(tuple,r['A'])); B=list(map(tuple,r['B']))
        assert all(a in idx for a in A+B)
        assert r['n']==20*N and r['k_gt_eq']==4*N
        def vv(i,j,g):return (4*i+j)*N+idx[g]
        def cc(i,j,g):return (16+2*i+j)*N+idx[g]
        X=[{vv(i,j,g if u==0 else mul(inv(A[i]),g)) for i in range(4)}
           |{cc(u,v,g if v==0 else mul(g,B[j])) for v in range(2)}
           for u,j,g in product(range(2),range(4),G)]
        Z=[{vv(i,j,g if v==0 else mul(g,inv(B[j]))) for j in range(4)}
           |{cc(u,v,g if u==0 else mul(A[i],g)) for u in range(2)}
           for i,v,g in product(range(4),range(2),G)]
        assert {len(x) for x in X+Z}=={6}
        incidence=[set() for _ in range(20*N)]
        for z,row in enumerate(Z):
            for q in row: incidence[q].add(z)
        for row in X:
            s=set()
            for q in row:s^=incidence[q]
            assert not s
        k=20*N-rank(X)-rank(Z)
        assert k==r['k_exact'] and k/(20*N)>=.20
        params.add((20*N,k))
        bounds=[]
        for rawz,rawx in r['pairs']:
            z={vv(i,j,G[t]) for i,j,t in rawz}; x={vv(i,j,G[t]) for i,j,t in rawx}
            assert len(z)==len(rawz) and len(x)==len(rawx)
            assert len(z&x)==1
            assert all(not (len(row&z)%2) for row in X)
            assert all(not (len(row&x)%2) for row in Z)
            bounds.append((len(z),len(x)))
        assert (bounds[0][0],bounds[1][1])==(r['d_Z_upper'],r['d_X_upper'])
        histogram[min(r['d_Z_upper'],r['d_X_upper'])]+=1
    print(json.dumps(dict(checked=len(records),parameters=sorted(params),
        paired_logical_witnesses=2*len(records),upper_bound_histogram=histogram),sort_keys=True))
if __name__=='__main__':main()
