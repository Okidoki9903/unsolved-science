"""An exact commuting mixed-basis local design on two published mitten inputs."""
from collections import Counter
from itertools import combinations,product
from pathlib import Path
from hashlib import sha256
import json,sys
from mixed_screen import load_mat,systematic

def wt(v):return v.bit_count()
def parity(v):return wt(v)%2

def recovery(rows,forbidden,oldmask):
    piv={}; out=[]
    for v in rows:
        while v&forbidden:
            i=(v&forbidden).bit_length()-1
            if i not in piv:
                piv[i]=v;break
            v^=piv[i]
        else:
            out.append(v&oldmask)
    return out

def pilot(x,z,n):
    aZ=1<<n;aX=1<<(n+1);mask=aZ-1
    # Split the first X check and one intersecting Z check, sweeping all
    # their 4/5 partitions. The remaining rows are left unsplit.
    xi=0; oldx=x[xi]
    def subs(v):
        return (sum(1<<j for j in js) for js in combinations([i for i in range(n) if (v>>i)&1],4))
    choices=[]
    for zi,oldz in enumerate(z):
        if not oldx&oldz:continue
        for a,b in product(subs(oldx),subs(oldz)):
            def X(v):return v|(aX if parity(v&b) else 0)
            def Z(v):return v|(aZ if parity(v&a) else 0)
            xu,xv=X(a)|aZ,X(oldx^a)|aZ
            zu,zv=b|aX,Z(oldz)^b^aX
            if max(map(wt,(xu,xv,zu,zv)))>6:continue
            growth=sum(parity(v&b) for i,v in enumerate(x) if i!=xi)+sum(parity(v&a) for j,v in enumerate(z) if j!=zi)
            choices.append((growth,zi,a,b,(xu,xv,zu,zv)))
    growth,zi,a,b,(xu,xv,zu,zv)=min(choices)
    xx=[v|(aX if parity(v&b) else 0) for i,v in enumerate(x) if i!=xi]+[xu,xv]
    zz=[v|(aZ if parity(v&a) else 0) for j,v in enumerate(z) if j!=zi]+[zu,zv]
    assert all(not parity(u&v) for u,v in product(xx,zz))
    rx=recovery(xx,aZ,mask); rz=recovery(zz,aX,mask)
    assert len(systematic(rx,range(n))[0])==len(systematic(rx+x,range(n))[0])==len(x)
    assert len(systematic(rz,range(n))[0])==len(systematic(rz+z,range(n))[0])==len(z)
    assert len(systematic(xx,range(n+2))[0])==len(x)+1
    assert len(systematic(zz,range(n+2))[0])==len(z)+1
    return dict(n=n,k=n-len(x)-len(z),extended_n=n+2,split_rows=[xi,zi],
        masks=[[i for i in range(n) if (m>>i)&1] for m in (a,b)],
        split_weights=list(map(wt,(xu,xv,zu,zv))),valid_partition_choices=len(choices),
        unsplit_checks_growing_to_ten=growth,output_weight_hist=[dict(Counter(map(wt,h))) for h in (xx,zz)],
        verifies_commutation_and_mixed_recovery=True,full_weight_six=False)
if __name__=='__main__':
    repo,source=sys.argv[1:3]
    out=[]
    for c in json.loads(Path(source).read_text())['cases']:
        n=c['n']
        if n not in (150,540):continue
        checks=[]
        for s in 'xz':
            p=Path(repo)/'processor_codes'/'mitten'/c['label']/f'H{s}.npy'
            assert sha256(p.read_bytes()).hexdigest()==c['sha256'][s]
            checks.append(load_mat(p,n))
        out.append(pilot(*checks,n))
    print(json.dumps(out,sort_keys=True,separators=(',',':')))
