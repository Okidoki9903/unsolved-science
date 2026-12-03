import json,sys,time,itertools,collections,functools
from pathlib import Path
import z3

cfg=json.loads(Path('construction.json').read_text())
q,m,t=map(cfg.get,('q','m','multiplier')); stride=q*m
X,Z=cfg['checks']['X'],cfg['checks']['Z']; base=X+Z
groups=[];links=[[] for _ in range(cfg['qubit_blocks'])]
for i,row in enumerate(base):
    for a,(u,*_) in enumerate(row):links[u].append((i,a))
for i,x in enumerate(X):
    bm={u:(j,a,b) for j,(u,a,b) in enumerate(x)}
    for j,z in enumerate(Z,8):
        d=collections.defaultdict(list)
        for k,(u,az,bz) in enumerate(z):
            if u in bm:
                ix,ax,bx=bm[u]; b=(bx-bz)%m;a=(ax-pow(t,b,q)*az)%q
                d[a,b].append(((i,ix),(j,k)))
        groups+=list(d.values())
assert all(len(g)%2==0 for g in groups)
def verify(cal):
    maximum=max(max(row) for row in cal)
    assert all(len(set(row))==8 and min(row)>=1 and max(row)<=maximum for row in cal)
    for block in links:
        assert len({cal[i][j] for i,j in block})==len(block)
    for row in cal:
        ds=sorted(row[:6]);assert row[6]<ds[1] and row[7]>ds[4]
    gates=[set() for _ in range(maximum)]; rows=[[] for _ in base]
    for i,row in enumerate(base):
        for b in range(m):
            for a in range(q):
                meter=cfg['qubit_blocks']*stride+i*stride+b*q+a
                for k,(u,x,y) in enumerate(row):
                    d=u*stride+((b+y)%m)*q+(a+pow(t,b,q)*x)%q
                    slot=cal[i][k]-1
                    assert meter not in gates[slot] and d not in gates[slot]
                    gates[slot].update([meter,d])
                    rows[i].append((b*q+a,d,slot))
                flag=(cfg['qubit_blocks']+16+i)*stride+b*q+a
                for tick in cal[i][6:]:
                    assert meter not in gates[tick-1] and flag not in gates[tick-1]
                    gates[tick-1].update([meter,flag])
    zz=collections.defaultdict(list);pairs=collections.Counter()
    for i in range(8,16):
        for j,d,k in rows[i]:zz[d].append((i,j,k))
    for i in range(8):
        for j,d,k in rows[i]:
            for a,b,tz in zz[d]:pairs[i,j,a,b]^=(k<tz)
    assert not any(pairs.values())
    return dict(depth=maximum, data_qubits=cfg['qubit_blocks']*stride, checked_overlapping_pairs=len(pairs), layer_cnots=[len(g)//2 for g in gates])

if __name__=="__main__":
 for depth in map(int,sys.argv[1:]):
    v=[[z3.BitVec(f'g_{i}_{j}',4) for j in range(8)] for i in range(16)]
    s=z3.SolverFor("QF_BV");s.set(timeout=20000,random_seed=13)
    for row in v:
        s.add(z3.Distinct(row))
        for a in row:s.add(z3.UGE(a,1),z3.ULE(a,depth))
        s.add(z3.ULT(row[6],row[7]))
        s.add(*[z3.Or(z3.ULT(row[6],a),z3.ULT(row[6],b)) for a,b in itertools.combinations(row[:6],2)])
        s.add(*[z3.Or(z3.ULT(a,row[7]),z3.ULT(b,row[7])) for a,b in itertools.combinations(row[:6],2)])
    for block in links:s.add(z3.Distinct(*[v[i][j] for i,j in block]))
    for g in groups:
        comparisons=[z3.ULT(v[i][j],v[k][l]) for (i,j),(k,l) in g]
        s.add(z3.Not(functools.reduce(z3.Xor,comparisons)))
    tm=time.time();r=s.check()
    print(depth,str(r),round(time.time()-tm,2),flush=True)
    if r==z3.sat:
        cal=[[s.model().eval(a).as_long() for a in row] for row in v]
        report=verify(cal);report['calendar']=cal
        Path(f'calendar_{depth}.json').write_text(json.dumps(report,indent=2)+'\n')
        print(report,flush=True)
