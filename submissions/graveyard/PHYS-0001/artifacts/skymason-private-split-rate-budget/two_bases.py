"""Certify absence (or bound the count) of weight<=6 stabilizers with two disjoint information sets."""
from collections import Counter
from hashlib import sha256
from math import comb
from pathlib import Path
from random import Random
import json,sys,subprocess
import numpy as np
from screen import signature, project

PIN='1b58edd24e19b6b5da6814fd3a74ebb376b6e90f'

def systematic(rows,order):
    rows=list(rows); k=0; cols=[]
    for j in order:
        h=next((i for i in range(k,len(rows)) if rows[i]>>j&1),None)
        if h is None:continue
        rows[k],rows[h]=rows[h],rows[k]; cols.append(j)
        for i in range(len(rows)):
            if i!=k and rows[i]>>j&1:rows[i]^=rows[k]
        k+=1
        if k==len(rows):break
    assert [sum(((v>>p)&1)<<j for j,p in enumerate(cols)) for v in rows[:k]]==[1<<j for j in range(k)]
    return cols,rows[:k]

def two_information_sets(h,n):
    h=project(h,n)
    rng=Random(19206)
    order=list(range(n))
    for _ in range(32):
        rng.shuffle(order)
        a,A=systematic(h,order)
        b,B=systematic(h,[j for j in order if j not in set(a)])
        if len(a)==len(b)==len(h):
            assert set(a).isdisjoint(b)
            return (a,A),(b,B)
    raise RuntimeError('No pair of disjoint information sets certified; no conclusion')

def check(exe,sparse,n):
    h=project(sparse,n); N=len(h); width=(n+63)//64; mask=(1<<64)-1
    result=[]; candidates=0
    for coords,p in two_information_sets(h,n):
        args=f'{N} {width} 3\n'+'\n'.join(' '.join(str((v>>(64*j))&mask) for j in range(width)) for v in p)+'\n'
        rr=[list(map(int,line.split())) for line in subprocess.check_output([exe],input=args,text=True).splitlines()]
        assert [r[0] for r in rr]==[comb(N,j) if j<=3 else 0 for j in range(7)]
        hits=[sum(row[t] for row in rr) for t in range(1,7)]
        candidates+=sum(hits)
        result.append(dict(information_set=coords,subset_counts=[r[0] for r in rr[:4]],hits_by_weight=hits))
    return dict(rank=N,light_rank_upper=min(N,candidates),enumerations=result)

def paper_data(exe,repo):
    data=[]
    for directory in sorted((Path(repo)/'processor_codes'/'mitten').iterdir()):
        if not directory.name.startswith('[['):continue
        label=directory.name; n,k,_=map(int,label[2:-2].split(','))
        hs=[]; hashes={}
        for s in ('x','z'):
            path=directory/f'H{s}.npy';a=np.load(path,allow_pickle=False)
            assert a.shape==(2*n//5,n) and np.all((a==0)|(a==1))
            hs.append([sum(1<<int(t) for t in np.flatnonzero(row)) for row in a])
            hashes[s]=sha256(path.read_bytes()).hexdigest()
        assert n <=1024
        sig=signature(*hs,n)
        assert sig['k']==k and all(w=={9:2*n//5} for w in sig['row_weights'])
        results=[check(exe,h,n) for h in hs]
        anc=sum(r['rank']-r['light_rank_upper'] for r in results)
        data.append(dict(label=label,n=n,k=k,sha256=hashes,sectors=results,
            extra_qubits_allowed=20*k//3-n,extra_qubits_at_least=anc,
            rate_upper_fraction=[k,n+anc],can_fit=anc<=20*k//3-n))
    return dict(source_pin=PIN,cases=sorted(data,key=lambda t:t['n']))

if __name__=='__main__':
    print(json.dumps(paper_data(*sys.argv[1:]),sort_keys=True,separators=(',',':')))
