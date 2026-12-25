"""Paired observable comparison on identical backbone sequences with different condition labels."""
from pathlib import Path
import json,sys,hashlib,subprocess
import numpy as np
from scipy.stats import wasserstein_distance
from fetch import HERE,MOD
from folds import metrics

def bmrb(cache,entry):
    url=f'https://api.bmrb.io/v2/entry/{entry}?saveframe_category=assigned_chemical_shifts'
    f=cache/f'shifts-{entry}.json'
    if not f.exists():subprocess.run(['curl','-fsSL','--retry','2',url,'-o',str(f)],check=True)
    expected={16657:'3832952b45c12f36185727ba9b60da691bf65ea99bc791e69c0454d0651334fd',16659:'add9d9d20b6da5f8aaced3b248a2e744a11b5b79e13625404dc7bec2e07c71da'}
    if hashlib.sha256(f.read_bytes()).hexdigest()!=expected[entry]:
        raise ValueError(f'BMRB source changed: {entry}')
    frames=json.loads(f.read_text())[str(entry)]['assigned_chemical_shifts']
    assert len(frames)==1
    table=next(k for k in frames[0]['loops'] if k['category']=='_Atom_chem_shift')
    out={}
    for x in table['data']:
        r=dict(zip(table['tags'],x))
        if r['Atom_ID'] not in ('CA','CB'):continue
        key=(int(r['Auth_seq_ID']),r['Atom_ID'])
        assert key not in out
        out[key]=(r['Comp_ID'],float(r['Val']))
    return out,dict(url=url,sha256=hashlib.sha256(f.read_bytes()).hexdigest())

def run(cache):
    out={}
    a,ar=bmrb(cache,16657);b,br=bmrb(cache,16659)
    out['nmr_sources']=[ar,br]
    shift={}
    for atom in ('CA','CB'):
        keys=sorted(k for k in a.keys()&b.keys() if k[1]==atom)
        for k in keys:assert a[k][0]==MOD.get(b[k][0],b[k][0])
        d=np.array([b[k][1]-a[k][1] for k in keys])
        modified=np.array([b[k][0] in ('TPO','SEP') for k in keys])
        shift[atom]={}
        for name,select in [('all',np.ones(len(d),bool)),('modified',modified),('other',~modified)]:
            shift[atom][name]=dict(sites=int(sum(select)),pair_rms=float(np.sqrt(np.mean(d[select]**2))),minimax_rms=float(np.sqrt(np.mean(d[select]**2))/2))
    out['chemical_shifts']=shift
    def read(entry,pools):
        ds=[np.load(cache/f'PED{entry:05d}e{i:03d}.npz') for i in pools]
        assert all(np.array_equal(ds[0]['resid'],d['resid']) for d in ds)
        return ds[0]['resid'],ds[0]['seq'],np.concatenate([d['xyz'] for d in ds]),np.concatenate([d['weights']/len(ds) for d in ds])
    out['comparisons']=[]
    for ea,eb,ids in [(23,1,(1,2,3)),(159,160,(1,)),(159,161,(1,))]:
        ra,sa,xa,wa=read(ea,ids);rb,sb,xb,wb=read(eb,ids)
        # Newer deposits may number N-terminal tags differently. Require coordinates of the same residue sequence.
        assert np.array_equal(sa,sb),(ea,eb,sa,sb)
        ga,ca=metrics(xa,wa);gb,cb=metrics(xb,wb)
        d=wasserstein_distance(ga,gb,wa,wb)
        dist=float(np.sqrt(np.mean((ca-cb)**2)))
        ij=np.triu_indices(len(sa),12);k=int(np.argmax(abs(ca-cb)))
        out['comparisons'].append(dict(entries=[ea,eb],n=len(sa),counts=[len(wa),len(wb)],rg_mean=[float(ga@wa),float(gb@wb)],rg_w1=d,minimax_w1=d/2,contact_rms=dist,minimax_contact_rms=dist/2,
            max_pair_seq_indices_one_based=[int(ij[0][k]+1),int(ij[1][k]+1)],max_pair_prob=[float(ca[k]),float(cb[k])]))
    return out
if __name__=='__main__':
    out=run(Path(sys.argv[1]))
    (HERE/'paired-results.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out))
