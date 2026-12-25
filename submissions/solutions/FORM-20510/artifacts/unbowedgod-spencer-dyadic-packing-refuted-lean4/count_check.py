import sys, itertools
from functools import lru_cache
sys.setrecursionlimit(100000)
def count(d,n,equal=True,N=None):
    # grid side 2^n, bitmask cover; count tilings of cube by dyadic boxes of volume 2^-n
    side=2**n; pts=list(itertools.product(range(side),repeat=d)); idx={p:i for i,p in enumerate(pts)}
    boxes_at={}
    for a in itertools.product(range(n+1),repeat=d):
        if sum(a)!=n: continue
        for k in itertools.product(*[range(2**ai) for ai in a]):
            cells=itertools.product(*[range(ki*2**(n-ai),(ki+1)*2**(n-ai)) for ai,ki in zip(a,k)])
            m=0; mn=None
            for c in cells:
                j=idx[c]; m|=1<<j; mn=j if mn is None or j<mn else mn
            boxes_at.setdefault(mn,[]).append(m)
    full=(1<<len(pts))-1
    @lru_cache(None)
    def go(cov):
        if cov==full: return 1
        low=(~cov)&(cov+1); j=low.bit_length()-1
        return sum(go(cov|m) for m in boxes_at.get(j,[]) if not cov&m)
    return go(0)
for d in (1,2,3,4):
    for n in range(0,4 if d<4 else 3):
        c=count(d,n); print(d,n,c, round(c**(1/2**n),4), 'bound ok' if c<=4**((2**d-1)*2**n) else 'VIOLATION')
