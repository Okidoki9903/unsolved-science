"""Pinned mitten light-stabilizer certificate and mixed-measurement budget."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import comb
from pathlib import Path
from random import Random
import json,subprocess,sys
import numpy as np

WIDTH=64
def systematic(rows,order):
    rows=list(rows); k=0; cols=[]
    for j in order:
        h=next((i for i in range(k,len(rows)) if (rows[i]>>j)&1),None)
        if h is None:continue
        rows[k],rows[h]=rows[h],rows[k]; cols.append(j)
        for i in range(len(rows)):
            if i!=k and (rows[i]>>j)&1:rows[i]^=rows[k]
        k+=1
        if k==len(rows):break
    assert [sum(((v>>p)&1)<<j for j,p in enumerate(cols)) for v in rows[:k]]==[1<<j for j in range(k)]
    return cols,rows[:k]

def light(exe,rows,n,bound,bases):
    width=(n+63)//64; mask=(1<<64)-1; size=len(rows)
    rng=Random(4271)
    possible=list(range(n))
    # When 3 full disjoint information sets are found, weight <=10 forces
    # restriction weight <=3 in one of them. Otherwise use 2 and cutoff 5.
    found=[]
    for _ in range(18):
        rng.shuffle(possible)
        avail=possible[:]; fs=[]
        for k in range(bases):
            ii,p=systematic(rows,avail)
            if len(ii)!=size:break
            have=set(ii);avail=[c for c in avail if c not in have];fs.append((ii,p))
        if len(fs)>len(found):found=fs
        if len(found)==bases:break
    assert found and bound//len(found)<=5
    cap=bound//len(found); hits=set()
    checks=[]
    for ii,p in found:
        arg=f'{size} {width} {cap} {bound}\n'+'\n'.join(
            ' '.join(str((x>>(64*j))&mask) for j in range(width)) for x in p)+'\n'
        got=subprocess.check_output([exe],input=arg,text=True).splitlines()
        tested,hit=map(int,got[0].split());assert tested==sum(comb(size,j) for j in range(cap+1))
        assert len(got)==hit+1
        ws={sum(int(x)<<(WIDTH*j) for j,x in enumerate(line.split())) for line in got[1:]}
        assert all(0<w.bit_count()<=bound for w in ws)
        hits.update(ws)
        checks.append(dict(info=ii,count=tested,hits=hit))
    return hits,checks

def load_mat(path,n):
    arr=np.load(path,allow_pickle=False)
    assert arr.shape==(2*n//5,n) and np.all((arr==0)|(arr==1))
    return [sum(1<<int(p) for p in np.flatnonzero(r)) for r in arr]

def corpus(exe,repo,source,only):
    for case in json.loads(source.read_text())['cases']:
        n=case['n'];k=case['k'];N=n//5
        if only and n not in only:continue
        out=[]
        for basis in ('x','z'):
            f=repo/'processor_codes'/'mitten'/case['label']/f'H{basis}.npy'
            assert sha256(f.read_bytes()).hexdigest()==case['sha256'][basis]
            full=load_mat(f,n); checks=[]; short=set()
            aux=((1<<N)-1)<<(4*N)
            psets=[]
            for bi in range(2):
                rows=full[bi*N:(bi+1)*N]
                old=(0,2) if basis=='x' else (0,1)
                if bi: old=tuple(j+(1 if basis=='x' else 2) for j in old)
                slots=(*old,4)
                bits=(1<<N)-1
                visible=sum(bits<<(b*N) for b in slots)
                psets.append(visible^aux)
                assert all((v&~visible)==0 for v in rows)
                assert len(systematic(rows,range(n))[0])==N
                comp=[sum(((v>>(b*N))&bits)<<(j*N) for j,b in enumerate(slots)) for v in rows]
                oldonly=[u&((1<<(2*N))-1) for u in comp]
                oldhits,co=light(exe,oldonly,2*N,5,bases=2)
                assert not oldhits, (n,basis,bi,'weight<=5 in old projection; split shortcut unavailable')
                hits,cr=light(exe,comp,3*N,10,bases=3)
                lifted={sum(((w>>(j*N))&bits)<<(b*N) for j,b in enumerate(slots)) for w in hits}
                short|=lifted
                checks.append(dict(old=co,full=cr,hist=dict(Counter(w.bit_count() for w in hits))))
            assert not(psets[0]&psets[1])
            assert set(full)<=short
            # Maximum clique in the XOR Cayley graph through origin, restricted
            # to size <=4 because a pivot column has degree <=4.
            ordered=sorted(short)
            triangles=[(u,v) for u,v in combinations(ordered,2) if (u^v) in short]
            cliques=sum(1 for u,v in triangles for w in ordered
                        if w>v and (w^u) in short and (w^v) in short)
            limit=4 if cliques else (3 if triangles else 2)
            q=(2*len(full)+(4+limit-2)-1)//(4+limit-2)
            out.append(dict(basis=basis,matrix_sha=case['sha256'][basis],checks=checks,
                short_weights=dict(Counter(w.bit_count() for w in short)),
                short_triangle_pairs=len(triangles),short_quads_through_zero=cliques,
                one_pivot_group_limit=limit,minimum_q_cap4=q))
        yield dict(n=n,k=k,allowed=20*k//3-n,sectors=out,q_min=sum(d['minimum_q_cap4'] for d in out))
if __name__=='__main__':
    exe,repo,src,*only=sys.argv[1:]
    for d in corpus(exe,Path(repo),Path(src),set(map(int,only))):
        print(json.dumps(d,sort_keys=True,separators=(',',':')),flush=True)
