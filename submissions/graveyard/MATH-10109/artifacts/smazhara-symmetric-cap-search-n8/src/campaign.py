import sys, random, hashlib; sys.path.insert(0,'src')
from capsym import *
seed,target,tl,reps,workers,use_hint=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]),int(sys.argv[6])
cap=load_cap('data/n8_size512.txt')
ins=np.zeros(N,bool); ins[cap]=True
F=[monomial(range(8),s) for s in itertools.product([1,2],repeat=8)]; F=[g for g in F if np.all(ins[g[cap]])]
perms=[(0,1,2,5,4,3,6,7),(0,2,1,3,4,5,7,6),(0,6,7,3,4,5,1,2),(4,1,6,3,0,5,2,7)]
G=closure(F+[monomial(p,[1]*8) for p in perms])
rng=random.Random(seed); seen=set(); miss=0; rep=0
while rep<reps and miss<300:
    gens=[]; H=[G[0]]
    while len(H)<target:
        gens.append(rng.choice(G)); H=closure(gens)
    if len(H)!=target: continue
    oid,_=orbits(gens); key=hashlib.sha1(oid.tobytes()).hexdigest()
    if key in seen: miss+=1; continue
    seen.add(key); miss=0; rep+=1
    r=solve(gens,cap if use_hint else None,time_limit=tl,workers=workers); c=r.pop('cap',None)
    r.update(order=target,seed=seed,rep=rep,partition=key[:12],hint=use_hint)
    print(json.dumps(r),flush=True)
    if r.get('best',0)>512 and is_cap(c):
        np.save(f'data/FOUND_{target}_{seed}_{rep}_{r["best"]}.npy',c); print('!!!! FOUND',r['best'],flush=True)
print('done distinct partitions',len(seen),flush=True)
