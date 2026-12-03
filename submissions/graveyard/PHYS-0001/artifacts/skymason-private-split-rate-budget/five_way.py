"""Replay allowed pivot-pair graph for the degree-five mixed recovery model."""
from collections import Counter
from hashlib import sha256
from math import comb
from itertools import combinations
from random import Random
from pathlib import Path
import json,sys,subprocess
import numpy as np

def support(v):
    s=[]
    while v:
        p=v&-v
        s.append(p.bit_length()-1)
        v^=p
    return s

def orthogonal_basis(rows,n):
    a=list(rows); j=0;piv=[]
    for i in range(n):
        p=next((s for s in range(j,len(a)) if a[s]>>i&1),None)
        if p is None:continue
        a[p],a[j]=a[j],a[p]
        for h in range(len(a)):
            if h!=j and a[h]>>i&1:a[h]^=a[j]
        piv.append(i);j+=1
    assert len(piv)==len(rows)
    universe=set(range(n))-set(piv)
    K=[(1<<i)|sum(((h>>i)&1)<<b for h,b in zip(a,piv)) for i in sorted(universe)]
    assert all((x&y).bit_count()%2==0 for x in rows for y in K)
    return K

def graph_bound(exe,old,other,n):
    K=orthogonal_basis(old,n)
    inp=f'{n} {len(old)} {len(other)} {len(K)}\n'+''.join(
        f'{len(s)} '+' '.join(map(str,s))+'\n' for s in map(support,old+other+K))
    lines=subprocess.check_output([exe],input=inp,text=True).splitlines()
    edges=[]
    for line in lines[:-2]:
        t,i,j=line.split();assert t=='edge'
        i,j=int(i),int(j);assert 0<=i<j<len(old)
        edges.append((i,j))
    assert len(edges)==len(set(edges))
    def count(line,key):
        name,*values=line.split()
        assert key==name
        return dict(zip(('pairs','subsets','overfull_inside','exact_collisions'),map(int,values)))
    a,b=count(lines[-2],'relaxed'),count(lines[-1],'exact')
    assert a['pairs']==comb(len(old),2) and b['pairs']==a['overfull_inside']+a['exact_collisions']
    assert len(edges)==b['overfull_inside']+b['exact_collisions']
    degrees=Counter(v for e in edges for v in e)
    cap=min(len(edges),sum(min(3,d) for d in degrees.values())//2)
    return dict(relaxed=a,exact=b,edges=edges,edge_upper=cap,min_q=max(
        (2*len(old)+4)//5,(7*len(old)-cap+15)//16))

def selftest(exe):
    def brute(H):
        span={0}
        for h in H:
            span|={s^h for s in span}
        expected=[]
        for i,j in combinations(range(len(H)),2):
            x,y=H[i],H[j]
            U=x|y
            if any(z not in (0,x,y,x^y) and (z&~U).bit_count()<=4 for z in span):
                expected.append((i,j))
        return expected
    cases=[(25,[31<<(5*i) for i in range(5)]),
           (24,[15,15<<4,15<<8,15<<12,15<<16])]
    rng=Random(4271)
    for _ in range(12):
        # Guaranteed independent marker coordinates, with overlapping random
        # supports elsewhere to test the exact membership logic.
        n=24;H=[(1<<i)|((rng.getrandbits(18))<<6) for i in range(6)]
        cases.append((n,H))
    counts=[]
    for n,H in cases:
        K=orthogonal_basis(H,n)
        actual=graph_bound(exe,H,K[::2],n)['edges']
        assert actual==brute(H)
        counts.append(len(actual))
    assert counts[0]==0 and counts[1]==10
    return counts

def main(exe,repo,receipt,only):
    selftest(exe)
    d=json.loads(receipt.read_text())
    for c in d['cases']:
        n=c['n'];k=c['k']
        if only and n not in only:continue
        mats=[]
        for op in 'xz':
            p=repo/'processor_codes'/'mitten'/c['label']/f'H{op}.npy'
            data=p.read_bytes()
            assert sha256(data).hexdigest()==c['sha256'][op]
            m=np.load(p,allow_pickle=False)
            assert m.shape==(2*n//5,n) and np.all((m==0)|(m==1))
            mats.append([sum(1<<int(i) for i in np.flatnonzero(row)) for row in m])
        x,z=mats
        assert all((u&v).bit_count()%2==0 for u in x for v in z)
        xx=graph_bound(exe,x,z,n); zz=graph_bound(exe,z,x,n)
        budget=20*k//3-n
        needed=xx['min_q']+zz['min_q']
        print(json.dumps(dict(n=n,k=k,budget=budget,needed_at_least=needed,
             excluded=needed>budget,x=xx,z=zz),sort_keys=True,separators=(',',':')),flush=True)
if __name__=='__main__':
    exe,repo,receipt,*only=sys.argv[1:]
    main(exe,Path(repo),Path(receipt),set(map(int,only)))
