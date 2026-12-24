import sys, random, subprocess, hashlib; sys.path.insert(0,'src')
from capsym import *
# usage: tabu_driver.py seed order seconds reps from_record(0/1) Th Tl
seed,target,secs,reps,fromrec=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],int(sys.argv[4]),int(sys.argv[5]); Th,Tl=sys.argv[6],sys.argv[7]
cap=load_cap('data/n8_size512.txt'); ins=np.zeros(N,bool); ins[cap]=True
F=[monomial(range(8),s) for s in itertools.product([1,2],repeat=8)]; F=[g for g in F if np.all(ins[g[cap]])]
perms=[(0,1,2,5,4,3,6,7),(0,2,1,3,4,5,7,6),(0,6,7,3,4,5,1,2),(4,1,6,3,0,5,2,7)]
G=closure(F+[monomial(p,[1]*8) for p in perms])
rng=random.Random(seed)
for rep in range(reps):
    while True:
        gens=[]; H=[G[0]]
        while len(H)<target:
            gens.append(rng.choice(G)); H=closure(gens) if gens else H
        if len(H)==target: break
    if target==1: gens=[np.arange(N)]
    oid,norb=orbits(gens); size=np.bincount(oid,minlength=norb); C=orbit_constraints(oid)
    bad=np.zeros(norb,bool); bad[C[C[:,0]==C[:,2]][:,0]]=True
    C=C[~(bad[C[:,0]]|bad[C[:,1]]|bad[C[:,2]])]
    keep=np.nonzero(~bad)[0]; remap=-np.ones(norb,int); remap[keep]=np.arange(len(keep))
    init=(np.bincount(oid,weights=ins,minlength=norb)>0)[keep].astype(int) if fromrec else np.zeros(len(keep),int)
    fn=f'inst/i_{target}_{seed}_{rep}.txt'
    with open(fn,'w') as f:
        f.write(f'{len(keep)}\n'+' '.join(map(str,size[keep]))+f'\n{len(C)}\n')
        np.savetxt(f,remap[C],fmt='%d'); f.write(' '.join(map(str,init))+'\n')
    out=subprocess.run(['./orbtabu',fn,secs,str(seed*1000+rep),Th,Tl,'513'],capture_output=True,text=True)
    lines=out.stdout.split('\n'); best=int(lines[0]); selv=np.array(lines[1].split(),int).astype(bool)
    pts=np.nonzero(np.isin(oid,keep[selv]))[0]; ok=is_cap(pts)
    print(json.dumps(dict(order=target,seed=seed,rep=rep,orbits=int(len(keep)),clauses=int(len(C)),from_record=fromrec,best=best,points=int(len(pts)),verified_cap=bool(ok),partition=hashlib.sha1(oid.tobytes()).hexdigest()[:12])),flush=True)
    if len(pts)>512 and ok: np.save(f'data/FOUND_tabu_{target}_{seed}_{rep}_{len(pts)}.npy',pts); print('!!!! FOUND',len(pts),flush=True)
