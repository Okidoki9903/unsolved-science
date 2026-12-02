"""Recheck independent intensity points and cap conformer weight concentration."""
from pathlib import Path
import sys,json
import numpy as np
from scipy.optimize import linprog
from fetch import HERE
from ambiguity import PAIRS

def tests(cache,entry,models,pairs):
    ds=[np.load(cache/f'PED{entry:05d}e{i:03d}.npz') for i in models]
    xyz=np.concatenate([d['xyz'] for d in ds])
    n=xyz.shape[1]
    w=np.concatenate([d['weights']/len(ds) for d in ds])
    radii2=((xyz-xyz.mean(axis=1,keepdims=True))**2).sum(axis=2).mean(axis=1)
    q=np.arange(1,41)*.005
    # Independent from the condensed-distance implementation in ambiguity.py.
    intensity=[]
    for row in xyz:
        d=np.linalg.norm(row[:,None,:]-row[None,:,:],axis=2)
        intensity.append([np.sinc(s*d/np.pi).mean() for s in q])
    intensity=np.array(intensity).T
    primary=np.arange(5,36,6)
    dense=np.vstack([radii2,intensity])
    eps=np.array([.01]+[.0001]*len(q))
    outputs=[]
    for pair in pairs:
        i,j=pair['pair']; loc={v:k for k,v in enumerate(ds[0]['resid'])}
        c=(np.linalg.norm(xyz[:,loc[i]]-xyz[:,loc[j]],axis=1)<8).astype(float)
        if 'endpoints' in pair:
            for ep in pair['endpoints']:
                x=np.array(ep['weights'])
                assert abs(c@x-ep['value'])<1e-8 and abs(sum(x)-1)<1e-7 and min(x)>-1e-8
                assert abs(radii2@(x-w))<=.010001 and max(abs(np.einsum('ij,j->i',intensity[primary],x-w)))<=.00010001
        row=dict(pair=pair['pair'],baseline=float(c@w))
        for cap in (None,4,2):
            v=dense/eps[:,None]
            rhs=np.einsum('ij,j->i',v,w)
            ends=[]
            for sign in (1,-1):
                res=linprog(sign*c,A_ub=np.vstack([v,-v]),b_ub=np.r_[1+rhs,1-rhs],A_eq=np.ones((1,len(w))),b_eq=[1],
                    bounds=[(0,None if cap is None else cap*z) for z in w],method='highs-ipm')
                if not res.success:raise ValueError(res.message)
                assert np.max(np.abs(np.einsum('ij,j->i',dense,res.x-w))-eps)<1e-7 and abs(sum(res.x)-1)<1e-7
                ends.append(float(c@res.x))
            row[str(cap)]=ends
        outputs.append(row)
    return dict(entry=entry,results=outputs)
if __name__=='__main__':
    cache=Path(sys.argv[1])
    out=[tests(cache,r['entry'],[1,2,3],r['pairs']) for r in json.loads((HERE/'ambiguity.json').read_text())]
    for e in (159,160,161):
        nums=np.load(cache/f'PED{e:05d}e001.npz')['resid']
        pairs=[dict(pair=[int(nums[round(frac*(len(nums)-1))]) for frac in ab]) for ab in PAIRS]
        out.append(tests(cache,e,[1],pairs))
    (HERE/'sensitivity.json').write_text(json.dumps(out,indent=2)+'\n')
    for r in out:print(r['entry'],next(p for p in r['results'] if p['pair']==[26,54]))
