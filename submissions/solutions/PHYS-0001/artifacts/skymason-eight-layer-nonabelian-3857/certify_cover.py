from pathlib import Path
import sys,json,collections
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"source"))
from physical_dem import physical_signatures
import cover_eight
import cover_padded
for name,mod in [('eight',cover_eight),('padded',cover_padded)]:
 for basis,d in [('X',18),('Z',20)]:
    c,o,hx,hz=mod.memory(203,basis,.0015)
    hs,stabs=(hx,hz) if basis=='X' else (hz,hx)
    n=mod.geometry(203).n
    cov=[set() for _ in range(n)]
    masks=[]
    for j,row in enumerate(stabs):
        masks.append(sum(1<<q for q in row))
        for q in row:cov[q].add(j)
    sigs=physical_signatures(c,o,n,basis)
    raw=collections.Counter();red=collections.Counter(); witnesses={}
    pat=set(s for _,s in sigs)
    for sites in pat:
        x=sum(1<<q for q in sites)
        candidates=set().union(*(cov[q] for q in sites))
        w=min([len(sites),*((x^masks[j]).bit_count() for j in candidates)])
        raw[len(sites)]+=1;red[w]+=1;witnesses.setdefault(w,sites)
    high=max(red)
    print(json.dumps(dict(circuit=name,basis=basis,d_static=d,sig_count=len(sigs),raw_weights=dict(raw),weight_after_at_most_one_stabilizer=dict(red),
            max_reduced=high,conditional_min_faults=(d+high-1)//high,witness=witnesses[high])),flush=True)
