#!/usr/bin/env python3
"""Exact singleton closure for same-axis shortening; standard Python plus C++17."""
import argparse,hashlib,json,subprocess,tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parent
SHA="9b291d184389ee466889e92418bf86ea6d821694794c9757a98dbb568fd0bfca"
COLS,ROWS=196,84
def mask(p):return sum(1<<x for x in p)
def ids(x):
    while x:
        b=x&-x;x^=b;yield b.bit_length()-1
def red(x,p):
    while x and x.bit_length()-1 in p:x^=p[x.bit_length()-1]
    return x
def add(p,x):
    x=red(x,p)
    if x:p[x.bit_length()-1]=x
def red(x,p):
    while x and x.bit_length()-1 in p:x^=p[x.bit_length()-1]
    return x
def add(p,x):
    x=red(x,p)
    if x:p[x.bit_length()-1]=x
def rp(i,j):return i//14*14+(i+j)%14
def syn(U,C):
    x=0
    for i in ids(U):x^=C[i]
    return x
def model(H,binary,L,collect=False):
    C=[0]*COLS
    for i,r in enumerate(H):
        assert len(set(r))==6
        for j in r:C[j]|=1<<i
    assert all(2<=x.bit_count()<=3 for x in C)
    for t,r in enumerate(H):
        assert set(H[rp(t,1)])=={rp(j,1) for j in r}
    inp=str(L)+'\n'+'\n'.join(' '.join(map(str,r)) for r in H)+'\n'
    out=subprocess.check_output([str(binary)],input=inp,text=True)
    all_w=[set() for _ in H];stats=[];r=-1
    for line in out.splitlines():
        s,*d=line.split();v=[int(z) for z in d]
        if s=='r':r=v[0]
        elif s=='c':stats.append(v[0])
        else:
            assert s=='w'
            for j in range(14):
                k=rp(r,j);u=mask(rp(i,j) for i in v)
                assert u not in all_w[k] and u.bit_count()<=L
                assert syn(u,C)==1<<k
                p={}
                for i in ids(u):add(p,C[i])
                assert len(p)==u.bit_count()
                all_w[k].add(u)
    all_w=[sorted(S) for S in all_w]
    memo=set();dead=dep=0;success=None;solutions=set()
    def close(u):
        nonlocal dead,dep,success
        if u in memo:return
        memo.add(u)
        p={};touched=0
        for j in ids(u):
            touched|=C[j];add(p,C[j])
        if len(p)<u.bit_count():dep+=1;return
        holes=[r for r in ids(touched) if red(1<<r,p)]
        if not holes:
            success=list(ids(u)) if success is None else success
            if collect:solutions.add(min(mask(rp(i,j) for i in ids(u)) for j in range(14)))
            return
        best=None
        for r in holes:
            v=[u|s for s in all_w[r] if (u|s).bit_count()<=L]
            if not v:dead+=1;return
            if best is None or len(v)<len(best):best=v
        for v in best:
            close(v)
            if success is not None and not collect:return
    for i in range(0,ROWS,14):
        for s in all_w[i]:
            close(s)
            if success is not None and not collect:break
        if success is not None and not collect:break
    result=dict(representative_witness_counts=[len(all_w[r]) for r in range(0,ROWS,14)],
                enumeration_nodes=stats,closure_supports=len(memo),missing_witness_prunes=dead,
                dependent_unions=dep,success_support=success)
    if collect:result["all_independent_surjective_rotation_representatives"]=[list(ids(u)) for u in sorted(solutions)]
    return result

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--limit",type=int,default=10)
    p.add_argument("--input",type=Path,default=ROOT/'196-28-10.json')
    p.add_argument("--all",action="store_true")
    a=p.parse_args();data=a.input.read_bytes()
    assert hashlib.sha256(data).hexdigest()==SHA
    d=json.loads(data)
    with tempfile.TemporaryDirectory() as D:
        exe=Path(D)/"enum"
        subprocess.check_call(['g++','-O3','-std=c++17',str(ROOT/'enumerate.cpp'),'-o',str(exe)])
        print(json.dumps(dict(limit=a.limit,input_sha256=SHA,sectors={k:model(d["checks"][k],exe,a.limit,a.all) for k in "XZ"}),indent=2))
if __name__=='__main__':main()
