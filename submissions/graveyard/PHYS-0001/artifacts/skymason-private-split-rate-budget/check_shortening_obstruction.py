"""Exact cutoff six kernel replay, plus scoped mixed-measurement rate screen."""
import hashlib
from itertools import product
from pathlib import Path
import sys,json,subprocess
import numpy as np

PIN='1b58edd24e19b6b5da6814fd3a74ebb376b6e90f'

def search(exe,n,rows):
    inp=f'{n} {len(rows)}\n'+'\n'.join(f'{len(r)} '+' '.join(map(str,r)) for r in rows)+'\n'
    ss=subprocess.check_output([exe],input=inp,text=True).splitlines()
    counts=list(map(int,ss[0].split()))
    c,*sites=map(int,ss[1].split())
    assert len(counts)==6 and c==len(sites) and len(set(sites))==c<=6
    if sites: assert all(len(set(r)&set(sites))%2==0 for r in rows)
    else: assert counts[0]==n
    return dict(nodes=counts,witness=sites)

def kernel_projected(rows, incompatible, old_mask):
    piv={}
    output=[]
    for v in rows:
        while v&incompatible:
            i=(v&incompatible).bit_length()-1
            if i not in piv:
                piv[i]=v;break
            v^=piv[i]
        else:
            output.append(v&old_mask)
    return output,len(piv)

def mixed_control():
    # X checks split a weight-nine X row; Z checks split a disjoint
    # weight-nine Z row. The attached auxiliaries are measured oppositely.
    n=18;old=(1<<n)-1;ax=1<<18;az=1<<19
    x=[0xf|az,(0x1f<<4)|az]
    z=[(0xf<<9)|ax,(0x1f<<13)|ax]
    assert all((a&b).bit_count()%2==0 for a,b in product(x,z))
    assert {w.bit_count() for w in x+z}=={5,6}
    px,qx=kernel_projected(x,az,old);pz,qz=kernel_projected(z,ax,old)
    assert (qx,qz)==(1,1) and px==[0x1ff] and pz==[0x1ff<<9]
    assert kernel_projected(x,ax|az,old)[0]==px and kernel_projected(z,ax|az,old)[0]==pz
    assert 20-len(x)-len(z)==18-len(px)-len(pz)
    return dict(original_n=18,extended_n=20,k=16,recovered_X_weight=9,recovered_Z_weight=9)

def main(exe,repo,receipt):
    result=[]
    for c in json.loads(receipt.read_text())['cases']:
        n=c['n'];k=c['k'];r=[s['rank'] for s in c['sectors']]
        assert sum(r)==n-k
        test=[]
        for s in ('x','z'):
            p=Path(repo)/'processor_codes'/'mitten'/c['label']/f'H{s}.npy'
            assert hashlib.sha256(p.read_bytes()).hexdigest()==c['sha256'][s]
            a=np.load(p,allow_pickle=False)
            assert a.shape[1]==n and np.all((a==0)|(a==1))
            res=search(exe,n,[list(map(int,np.flatnonzero(row))) for row in a])
            assert not res['witness']
            test.append(res)
        allowed=20*k//3-n
        q3=sum((i+1)//2 for i in r); q4=[(i+2)//3 for i in r]
        result.append(dict(n=n,k=k,kernel_cutoff=6,checks=test,added_budget=allowed,
            mixed_degree_3_min_added=q3,mixed_degree_4_min_by_basis=q4,
            mixed_degree_4_max_aux_only_rank=allowed-sum(q4),
            mixed_degree_4_min_degree_four_pivot_columns=max(0,sum(r)-2*allowed)))
    assert len(result)==8
    controls=[search(exe,3,[r]) for r in ([0,1],[1,2])]
    assert all(c['witness'] for c in controls)
    triangle=search(exe,3,[[0,1],[0,2],[1,2]])
    assert set(triangle['witness'])=={0,1,2}
    identity=search(exe,7,[[j] for j in range(7)])
    assert not identity['witness']
    print(json.dumps(dict(source_pin=PIN,cases=result,total_search_nodes=sum(
        sum(ch['nodes']) for d in result for ch in d['checks']),mixed_control=mixed_control(),
        kernel_controls=controls+[triangle,identity]),sort_keys=True,separators=(',',':')))

if __name__=='__main__':
    main(*sys.argv[1:3],Path(sys.argv[3]) if len(sys.argv)>3 else Path(__file__).with_name('two_bases_receipt.json'))
