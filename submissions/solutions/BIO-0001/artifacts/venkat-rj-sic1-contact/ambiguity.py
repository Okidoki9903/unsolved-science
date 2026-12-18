"""Bound Sic1 contact probabilities over nonnegative weights on deposited conformers."""
import json,sys
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.spatial.distance import pdist
from fetch import HERE
PAIRS=[(.1,.4),(.1,.6),(.1,.8),(.2,.5),(.2,.7),(.2,.9),(.3,.6),(.3,.8),(.4,.7),(.4,.9)]

def run(cache,entry):
    panels=[np.load(cache/f'PED{entry:05d}e{i:03d}.npz') for i in (1,2,3)]
    assert all(np.array_equal(panels[0]['resid'],p['resid']) for p in panels)
    xyz=np.concatenate([p['xyz'] for p in panels])
    base=np.concatenate([p['weights']/3 for p in panels])
    n=xyz.shape[1]
    dist=np.array([pdist(chain) for chain in xyz])
    values=[(dist**2).sum(axis=1)/n**2]
    for q in (.03,.06,.09,.12,.15,.18):
        values.append((n+2*np.sinc(q*dist/np.pi).sum(axis=1))/n**2)
    obs=np.array(values)
    tol=np.array([.01]+[.0001]*6)
    center=obs@base
    lhs=np.vstack([obs/tol[:,None],-obs/tol[:,None]])
    rhs=np.r_[center/tol+1,-center/tol+1]
    out=[]
    for p1,p2 in PAIRS:
        i,j=round((n-1)*p1),round((n-1)*p2)
        contact=(np.linalg.norm(xyz[:,i]-xyz[:,j],axis=1)<8).astype(float)
        ends=[]
        for sign in (1,-1):
            res=linprog(sign*contact,A_ub=lhs,b_ub=rhs,A_eq=np.ones((1,len(base))),b_eq=[1],method='highs')
            assert res.success and abs(sum(res.x)-1)<1e-7 and min(res.x)>-1e-8
            assert np.all(np.abs(obs@res.x-center)<tol+1e-7)
            ends.append(dict(value=float(contact@res.x),weights=res.x.tolist()))
        out.append(dict(pair=[int(panels[0]['resid'][k]) for k in (i,j)],reference=float(contact@base),width=ends[1]['value']-ends[0]['value'],endpoints=ends))
    return dict(entry=entry,conformers=len(base),residues=n,reference_observables=center.tolist(),pairs=out)

if __name__=='__main__':
    results=[run(Path(sys.argv[1]),e) for e in (1,23)]
    (HERE/'ambiguity.json').write_text(json.dumps(results,indent=2)+'\n')
    for r in results: print(r['entry'],[(p['pair'],round(p['width'],3)) for p in r['pairs']])
