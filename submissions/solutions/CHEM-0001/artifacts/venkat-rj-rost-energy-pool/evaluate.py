"""Replay published reaction errors and certify the best possible fixed energy mixture."""
import argparse
import collections
import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess
import numpy as np
from scipy.optimize import linprog

SHA = 'f52a73d6b1fcc543379d537d50c5a7933b833c5d4bc0a1cb1a2ab5a5dad06e9e'
PIN = 'd663e76fcdc0246904d57f106315bb223b6194b9'
HERE = Path(__file__).parent
METALS = set('Sc Ti V Cr Mn Fe Co Ni Cu Zn Y Zr Nb Mo Tc Ru Rh Pd Ag Cd La Hf Ta W Re Os Ir Pt Au Hg'.split())
FIRST_ROW = set('Sc Ti V Cr Mn Fe Co Ni Cu Zn'.split())
SCALE = 10**8


def read_source(pdf, repository, converter):
    assert hashlib.sha256(pdf.read_bytes()).hexdigest() == SHA
    rev = subprocess.check_output(['git','-C',str(repository),'rev-parse','HEAD'],text=True).strip()
    assert rev == PIN
    text = subprocess.check_output([converter,'-layout',str(pdf),'-'],text=True)
    table = text.split('Table S12: Reference reactions energies')[1].split('Table S13: Statistical evaluation')[0]
    stats = text.split('Table S13: Statistical evaluation')[1].split('Table S14: Further')[0]
    methods = []
    reported = {}
    for line in stats.splitlines():
        p = line.split()
        if len(p)>=7 and all(re.fullmatch(r'-?\d+\.\d+',x) for x in p[-6:]):
            name=''.join(p[:-6])
            methods.append(name)
            reported[name] = np.array(list(map(float,p[-6:])))
    assert len(methods)==97 and methods[27]=='r2SCAN' and methods[60]=='MN15'
    # Table S12 prints the r2SCAN group, revM06-L and MN15 in its penultimate band.
    ordering=[*range(27),*range(32,60),*range(61,93),*range(27,31),93,31,60,*range(94,97)]
    names = [methods[i] for i in ordering]
    rows=collections.defaultdict(list)
    refs={}
    for line in table.splitlines():
        if re.match(r'^\s*\d+\s+-?\d+\.\d+\s+',line):
            i,ref,*entry=line.split()
            idx=int(i)
            assert refs.setdefault(idx,float(ref))==float(ref)
            rows[idx].extend(entry)
    full=[[rows[i][names.index(m)] for m in methods] for i in range(1,62)]
    errors=np.array([[float(x.rstrip('*')) for x in row] for row in full])
    for i,m in enumerate(methods):
        vals=np.array([v for row,v in zip(full,errors[:,i]) if '*' not in row[i]])
        observed=[np.abs(vals).mean(),vals.mean(),np.sqrt(np.mean(vals**2)),vals.std(ddof=1),vals.min(),vals.max()]
        assert np.max(np.abs(np.array(observed)-reported[m]))<=.01001,(m,observed,reported[m])
    with (repository/'ref.csv').open() as f:
        records=list(csv.DictReader(f))
    for i,rec in enumerate(records,1):
        assert refs[i]==float(rec['reference']) and int(rec['reaction_id'])==i
        species=set(re.findall(r'm\d+',rec['equation']))
        symbols={line.split()[0] for s in species for line in (repository/'ROST61'/s/'mol.xyz').read_text().splitlines()[2:] if line.strip()}
        metal=symbols & METALS
        assert len(metal)==1, rec
        rec.update(metal=next(iter(metal)),species=sorted(species))
    return methods, np.rint(100*errors).astype('int64'), records


def weighted_fit(E):
    n,p=E.shape
    D=E/100
    eye=np.eye(n)
    sol=linprog(np.r_[np.zeros(p),np.ones(n)], A_ub=np.block([[D,-eye],[-D,-eye]]),
                b_ub=np.zeros(2*n),A_eq=[np.r_[np.ones(p),np.zeros(n)]],b_eq=[1],method='highs')
    assert sol.success
    w=np.maximum(sol.x[:p],0)*SCALE
    rounded=np.floor(w).astype('int64')
    remaining=SCALE-int(rounded.sum())
    assert 0<=remaining<=p
    for j in np.argsort(-(w-rounded))[:remaining]:
        rounded[j]+=1
    v=np.rint((sol.ineqlin.marginals[n:]-sol.ineqlin.marginals[:n])*SCALE).astype('int64')
    assert np.abs(v).max()<=SCALE and rounded.sum()==SCALE
    dual_num=int((v@E).min())
    primal_num=int(abs(E@rounded).sum())
    assert 0<=primal_num-dual_num<=3e-5*(100*n*SCALE)
    return rounded, dict(denominator=100*n*SCALE,lower_numerator=dual_num,upper_numerator=primal_num,
                         dual=v.tolist())


def run(pdf,repo,converter):
    methods,E,rows=read_source(pdf,repo,converter)
    first=[i for i,r in enumerate(rows) if r['metal'] in FIRST_ROW]
    other=[i for i in range(len(rows)) if i not in first]
    assert len(first)==38
    dh=[i for i in range(methods.index('B2PLYP'),methods.index('revDSD-PBEPBE-D4')+1) if methods[i].endswith(('-D3','-D4'))]
    dfa=list(range(methods.index('revDSD-PBEPBE-D4')+1))
    data=dict(source_sha256=SHA,source_commit=PIN,weight_scale=SCALE,methods=methods,oracle=[],transfer=[],cohorts={
      '3d_reactions':[i+1 for i in first],'3d_metals':dict(collections.Counter(rows[i]['metal'] for i in first))})
    def weights(w,js):
        return {methods[j]:int(v) for j,v in zip(js,w) if v}
    for panel,indices in [('3d',first),('all',list(range(61)))]:
        for pool,js in [('D3/D4 double hybrids',dh),('all primary DFAs',dfa),('all methods',list(range(len(methods))))]:
            w,bound=weighted_fit(E[np.ix_(indices,js)])
            data['oracle'].append(dict(panel=panel,pool=pool,methods=len(js),reactions=[i+1 for i in indices],
                 weights=weights(w,js),certificate=bound))
    def evaluate(train,test,label):
        w,_=weighted_fit(E[np.ix_(train,dfa)])
        prediction=(E[np.ix_(test,dfa)]@w)/(100*SCALE)
        train_species=set.union(*(set(rows[i]['species']) for i in train))
        test_species=set.union(*(set(rows[i]['species']) for i in test))
        shared=sorted(train_species&test_species)
        data['transfer'].append(dict(fold=label,train=[i+1 for i in train],test=[i+1 for i in test],
           mae=float(abs(prediction).mean()),weights=weights(w,dfa),errors=prediction.tolist(),overlapping_species=shared,
           baseline={m:float(abs(E[test,methods.index(m)]/100).mean()) for m in ('SCAN','PWPB95-D4')}))
    evaluate(other,first,'4d/5d to 3d')
    for metal in sorted(set(rows[i]['metal'] for i in first)):
        test=[i for i in first if rows[i]['metal']==metal]
        evaluate([i for i in first if i not in test],test,metal)
    (HERE/'results.json').write_text(json.dumps(data,indent=2)+'\n')
    for row in data['oracle']:
        b=row['certificate'];print(row['panel'],row['pool'],row['methods'],b['lower_numerator']/b['denominator'],b['upper_numerator']/b['denominator'])
    print([(r['fold'],len(r['test']),round(r['mae'],4)) for r in data['transfer']])

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('pdf',type=Path)
    p.add_argument('repository',type=Path)
    p.add_argument('--pdftotext',default='pdftotext')
    args=p.parse_args()
    run(args.pdf,args.repository,args.pdftotext)
