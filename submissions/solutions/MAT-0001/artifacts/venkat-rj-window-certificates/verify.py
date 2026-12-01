"""Check certificates from raw formation energies, using only Python's standard library."""
import argparse
import csv
import gzip
import hashlib
import itertools
import json
import math
import re
from collections import defaultdict
from functools import lru_cache
from pathlib import Path

TOL=2e-6


@lru_cache(None)
def fractions(formula):
    tokens=re.findall(r'[A-Z][a-z]?|\d+(?:\.\d+)?|[()]',formula)
    assert ''.join(tokens)==formula,formula
    stack=[defaultdict(float)]
    index=0
    while index<len(tokens):
        token=tokens[index]
        index+=1
        if token=='(':
            stack.append(defaultdict(float))
            continue
        if token==')':
            assert len(stack)>1
            add=stack.pop()
        else:
            assert token[0].isupper()
            add={token:1.}
        multiple=1.
        if index<len(tokens) and tokens[index][0].isdigit():
            multiple=float(tokens[index])
            index+=1
        for el,count in add.items():
            stack[-1][el]+=multiple*count
    assert len(stack)==1
    total=sum(stack[0].values())
    return {k:v/total for k,v in stack[0].items()}


def near(a,b):
    if not math.isclose(a,b,rel_tol=0,abs_tol=TOL):
        raise ValueError((a,b))


def check(path,results,measurements):
    assert hashlib.md5(path.read_bytes()).hexdigest()=='7eb0c49fc169ba92783f2f6d0d19d741'
    rows=[r for f in results for r in json.loads(f.read_text())]
    systems={frozenset(r['elements']) for r in rows}
    sub={frozenset(s) for system in systems for n in range(1,len(system)+1)
         for s in itertools.combinations(system,n)}
    groups=defaultdict(list)
    by_id={}
    with gzip.open(path,'rt') as f:
        for row in csv.DictReader(f):
            if frozenset(re.findall('[A-Z][a-z]?',row['formula'])) not in sub:
                continue
            composition=fractions(row['formula'])
            value=float(row['formation_energy_per_atom'])
            record=composition,value
            by_id[row['material_id']]=record
            groups[frozenset(composition)].append(record)
    observed={}
    if measurements:
        assert hashlib.sha256(measurements.read_bytes()).hexdigest()=='54f6265ef84d16a919d08c6815f14b0fd7465fa00090bee2511c16c042e57f3c'
        with measurements.open() as f:
            for m in csv.DictReader(f):
                c=fractions(m['True Composition'])
                if 'Li' in c and not set(c)&{'La','Ge','Co'}:
                    observed[m['ID']]=m
        assert sorted(observed)==sorted(r['id'] for r in rows if 'id' in r)

    def combine(products,elems):
        vector=[0.]*len(elems)
        energy=0.
        for p in products:
            comp,val=by_id[p['mp']]
            near(val,p['formation'])
            w=p['weight']
            assert w>=0
            energy+=w*val
            for i,e in enumerate(elems):
                vector[i]+=w*comp.get(e,0.)
        return vector,energy

    for r in rows:
        elements=r['elements']
        q=r['fractions']
        assert elements[0]=='Li'
        if r.get('id') in observed:
            m=observed[r['id']]
            assert m['Ionic conductivity (S cm-1)']==r['sigma']
            target=fractions(m['True Composition'])
        else:
            target=fractions(r['formula'])
        for el,x in zip(elements,q):
            near(x,target.get(el,0.))
        closed,rlo,rhi=(r[k] for k in ('closed_mu','low_mu','high_mu'))
        for n in range(1,len(elements)+1):
            for subset in itertools.combinations(elements,n):
                for comp,energy in groups[frozenset(subset)]:
                    for potentials in (closed,rlo,rhi):
                        assert sum(p*comp.get(e,0) for e,p in zip(elements,potentials))<=energy+TOL
        near(rlo[0]-rhi[0],4.)
        assert rlo[0]<=TOL
        for chemical in (rlo,rhi):
            near(sum(c*x for c,x in zip(chemical,q)),r['four_volt_ceiling'])
        x,eref=combine(r['closed_phases'],elements)
        for a,b in zip(x,q):near(a,b)
        near(eref,r['closed_hull'])
        near(sum(c*x for c,x in zip(closed,q)),eref)
        low,el=combine(r['low_phases'],elements)
        high,eh=combine(r['high_phases'],elements)
        a,b=r['mixture_endpoint_shares']
        near(a+b,1.)
        assert min(a,b)>=-TOL
        for i in range(1,len(q)):
            near(low[i],a*q[i])
            near(high[i],b*q[i])
        assert low[0]+high[0]<=q[0]+TOL
        cap=el+eh+4*(high[0]-b*q[0])
        near(cap,r['four_volt_ceiling'])
        near((eref-cap)*1000,r['stabilization_mev'])
    print(f'Checked {len(rows)} records against raw measurements or proposed formulas and all relevant MP competitors.')


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('mp',type=Path)
    ap.add_argument('results',nargs='+',type=Path)
    ap.add_argument('--measurements',type=Path)
    args=ap.parse_args()
    check(args.mp,args.results,args.measurements)
