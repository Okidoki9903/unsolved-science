"""Caps invariant under subgroups of a Singer cycle of GL(8,3) (multiplication by d-th roots of unity in F_6561),
optionally extended by Frobenius. Exact orbit-level optimum by CP-SAT where it closes."""
import sys; sys.path.insert(0,'src')
from capsym import *
def mpow(M,e):
    R=np.eye(8,dtype=int)
    while e:
        if e&1: R=R@M%3
        M=M@M%3; e>>=1
    return R
rng=np.random.default_rng(1)
while True:
    co=rng.integers(0,3,8); 
    if co[0]==0: continue
    M=np.zeros((8,8),int); M[1:,:-1]=np.eye(7,dtype=int); M[:,-1]=(-co)%3   # companion matrix
    I=np.eye(8,dtype=int)
    if np.array_equal(mpow(M,6560),I) and all(not np.array_equal(mpow(M,6560//p),I) for p in (2,5,41)): break
print('primitive polynomial coefficients (low to high, monic):',co.tolist(),flush=True)
# Frobenius: basis vector e_i = alpha^i -> alpha^(3i) = M^(3i) e_0
Fr=np.stack([mpow(M,3*i)[:,0] for i in range(8)],1)
assert np.array_equal(mpow(Fr,8),I)
tl=float(sys.argv[1]); workers=int(sys.argv[2])
divs=[d for d in range(2,6561) if 6560%d==0]
for frob in (1,0):
    for d in sorted(divs,reverse=True):
        gens=[linear(mpow(M,6560//d))]+([linear(Fr)] if frob else [])
        oid,norb=orbits(gens)
        if norb>1400: continue
        r=solve(gens,None,time_limit=tl,workers=workers); c=r.pop('cap',None)
        r.update(d=d,frobenius=frob,verified=bool(c is not None and is_cap(c)))
        print(json.dumps(r),flush=True)
        if r.get('best',0)>512 and r['verified']: np.save(f'data/FOUND_singer_{d}_{frob}.npy',c); print('!!!! FOUND',flush=True)
