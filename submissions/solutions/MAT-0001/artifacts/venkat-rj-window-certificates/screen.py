"""Pair measured Li conduction with necessary equilibrium stability conditions at 0 K."""
import argparse
import csv
import gzip
import hashlib
import itertools
import json
from collections import defaultdict
from functools import lru_cache
from pathlib import Path
import numpy as np
from pymatgen.core import Composition
from scipy.optimize import linprog

SIGMA = 'Ionic conductivity (S cm-1)'
BANNED = {'Co','Ge','La'}
OBELIX_SHA = '54f6265ef84d16a919d08c6815f14b0fd7465fa00090bee2511c16c042e57f3c'
MP_MD5 = '7eb0c49fc169ba92783f2f6d0d19d741'


@lru_cache(None)
def composition(formula):
    return Composition(formula).fractional_composition.get_el_amt_dict()


def key(comp):
    return tuple(sorted((k, round(v,8)) for k,v in comp.items()))


def solve(c,**kwargs):
    result = linprog(c,method='highs',**kwargs)
    if not result.success:
        raise ValueError(result.message)
    return result


def ceilings(q,frac,eng,window=4):
    # Primal: chemical potentials for other elements at each endpoint, Vlow, E0.
    count,d=frac.shape
    m=d-1
    bounds=[(None,None)]*(2*m)+[(0,None),(None,None)]
    limits=np.zeros((2*count,len(bounds)))
    limits[:count,:m]=frac[:,1:]
    limits[count:,m:2*m]=frac[:,1:]
    limits[:,-2]=-np.tile(frac[:,0],2)
    equal=np.zeros((2,len(bounds)))
    equal[0,:m]=-q[1:]
    equal[1,m:2*m]=-q[1:]
    equal[:,-2:]=[q[0],1]
    rhs=np.r_[eng,eng+window*frac[:,0]]
    target=np.zeros(len(bounds))
    target[-1]=-1
    ans=solve(target,A_ub=limits,b_ub=rhs,A_eq=equal,b_eq=[0,-window*q[0]],bounds=bounds)
    # Dual coefficients are a mixture of competing phases at each endpoint.
    weights=-ans.ineqlin.marginals.reshape(2,count)
    endpoint_weights=-ans.eqlin.marginals
    assert np.min(weights)>-1e-7 and min(endpoint_weights)>-1e-7
    assert abs(sum(endpoint_weights)-1)<1e-7
    for w,share in zip(weights,endpoint_weights):
        assert np.max(abs(w@frac[:,1:]-share*q[1:]))<1e-7
    assert (weights.sum(axis=0)@frac[:,0])-q[0]<1e-7
    cap=weights.sum(axis=0)@eng+window*(weights[1]@frac[:,0]-endpoint_weights[1]*q[0])
    assert abs(cap+ans.fun)<1e-7
    return float(cap),float(ans.x[-2]),weights,endpoint_weights,list(ans.x[:m]),list(ans.x[m:2*m])


def interval(q,energy,frac,eng):
    # At a fixed target energy, the admissible chemical potentials form a convex set.
    lin=np.column_stack((-frac[:,0],frac[:,1:]))
    eq=np.r_[-q[0],q[1:]]
    objective=np.zeros(len(q))
    objective[0]=1
    settings=dict(A_ub=lin,b_ub=eng,A_eq=eq.reshape(1,-1),b_eq=[energy],
                  bounds=[(0,None)]+[(None,None)]*(len(q)-1),method='highs')
    left=linprog(objective,**settings)
    if left.status==2:
        return None
    right=linprog(-objective,**settings)
    if not left.success or not right.success:
        raise ValueError((left.message,right.message))
    return [float(left.fun),float(-right.fun)]


def read_mp(path):
    assert hashlib.md5(path.read_bytes()).hexdigest()==MP_MD5
    minimum={}
    with gzip.open(path,'rt') as f:
        for r in csv.DictReader(f):
            comp=composition(r['formula'])
            label=key(comp)
            energy=float(r['formation_energy_per_atom'])
            if label not in minimum or energy<minimum[label][0]:
                minimum[label]=(energy,r['material_id'],r['formula'],comp)
    groups=defaultdict(list)
    for record in minimum.values():
        groups[frozenset(record[-1])].append(record)
    return groups


def analyze(comp,groups):
    elements=['Li']+sorted(set(comp)-{'Li'})
    rows=[]
    for i in range(1,len(elements)+1):
        for subset in itertools.combinations(elements,i):
            rows.extend(groups.get(frozenset(subset),[]))
    eng=np.array([row[0] for row in rows])
    frac=np.array([[row[3].get(el,0) for el in elements] for row in rows])
    q=np.array([comp[el] for el in elements])
    closed_solution=solve(eng,A_eq=frac.T,b_eq=q,bounds=(0,None))
    closed=closed_solution.fun
    cap,v,weights,alphas,low_mu,high_mu=ceilings(q,frac,eng)
    def phases(w):
        return [dict(mp=r[1],formula=r[2],weight=float(a),formation=r[0])
                for r,a in zip(rows,w) if a>1e-10]
    match=next((r for r in rows if key(r[3])==key(comp)),None)
    record=dict(elements=elements,fractions=list(q),phases=len(rows),closed_hull=float(closed),
                closed_phases=phases(closed_solution.x),
                closed_mu=list(closed_solution.eqlin.marginals),
                low_mu=[-v]+low_mu,high_mu=[-v-4]+high_mu,
                four_volt_ceiling=cap,stabilization_mev=1000*(closed-cap),
                optimizing_v_lower=v,mixture_endpoint_shares=list(alphas),
                low_phases=phases(weights[0]),high_phases=phases(weights[1]),match=None)
    assert record['stabilization_mev']>=-1e-4
    if match:
        record['match']=dict(mp=match[1],formula=match[2],formation=match[0],
                             above_hull_mev=1000*(match[0]-closed),
                             voltage_interval=interval(q,match[0],frac,eng))
    return record


def run(args):
    assert hashlib.sha256(args.obelix.read_bytes()).hexdigest()==OBELIX_SHA
    with args.obelix.open() as f:
        rows=list(csv.DictReader(f))
    groups=read_mp(args.mp)
    records={}
    screened=[]
    for r in rows:
        comp=composition(r['True Composition'])
        if set(comp)&BANNED or 'Li' not in comp:
            continue
        ident=key(comp)
        if ident not in records:
            records[ident]=analyze(comp,groups)
        screened.append(dict(id=r['ID'],formula=r['Reduced Composition'],sigma=r[SIGMA],
                             doi=r['DOI'],cif=r['Cif ID'],**records[ident]))
    args.out.write_text(json.dumps(screened,indent=1)+'\n')
    print(len(rows),len(screened),len(records))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('obelix','mp','out'):
        parser.add_argument(name,type=Path)
    run(parser.parse_args())
