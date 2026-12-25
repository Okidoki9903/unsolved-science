"""Find contractions that preclude simultaneous integral tensors, using doubled factors."""
from argparse import ArgumentParser
from itertools import combinations, permutations, product
from pathlib import Path
import json
import numpy as np
from check import read

ROOT=Path(__file__).parent


def trace(x):
    return np.trace(x,axis1=-2,axis2=-1)


def witnesses(modes):
    a,b,c=np.array(modes,dtype=np.int64)
    # Entries derive from 4x4 factors with small integer coefficients.
    # In a contraction of nine factors there are at most 4^9 index assignments.
    assert (4*int(np.abs(modes).max()))**9 < 2**63
    blocks=(a[:,None,None]@b[None,:,None])@c[None,None,:]
    pairs={}
    for i,j in combinations(range(48),2):
        for sb,sc in product((0,1),repeat=2):
            x=blocks[i,j if sb else i,j if sc else i]
            y=blocks[j,i if sb else j,i if sc else j]
            for sep,val in enumerate((trace(x@y),trace(x)*trace(y))):
                if val%64:
                    pairs[i,j]=[i,j,sb,sc,sep]
                    break
            if (i,j) in pairs:break
    special={i for i in range(48) if np.prod([np.gcd.reduce(abs(x[i]).flatten()) for x in (a,b,c)])%8}
    remaining=np.array([s for s in combinations(range(48),3) if set(s)&special
                        and not any(p in pairs for p in combinations(s,2))])
    triples={}
    perms=list(permutations(range(3)))
    for ib,pb in enumerate(perms):
        for ic,pc in enumerate(perms):
            if not len(remaining):break
            x,y,z=[blocks[remaining[:,i],remaining[:,pb[i]],remaining[:,pc[i]]] for i in range(3)]
            values=(trace(x)*trace(y)*trace(z),trace(x@y)*trace(z),trace(x@z)*trace(y),
                    trace(y@z)*trace(x),trace(x@y@z),trace(x@z@y))
            for cycle,vec in enumerate(values):
                for idx in np.flatnonzero(vec%512):
                    ids=tuple(map(int,remaining[idx]))
                    triples.setdefault(ids,[*ids,ib,ic,cycle])
            remaining=np.array([s for s in remaining if tuple(s) not in triples])
    return list(pairs.values()),[triples[t] for t in sorted(triples)]


def neighbor_bases():
    # Canonical lattices between 2 Z^4 and Z^4, up to homothety.
    for size in range(1,5):
        for pivot in combinations(range(4),size):
            free=[(k,j) for j in pivot for k in range(j+1,4) if k not in pivot]
            for bits in product((0,1),repeat=len(free)):
                q=2*np.eye(4,dtype=np.int64)
                for j in pivot:q[j,j]=1
                for (x,y),v in zip(free,bits):q[x,y]=v
                yield q


def attaining_bases(modes):
    lattices=np.array(list(neighbor_bases()))
    inv=np.rint(2*np.linalg.inv(lattices)).astype(np.int64)
    assert np.all(inv@lattices==2*np.eye(4,dtype=np.int64))
    content=[np.gcd.reduce(abs(x).reshape(48,16),axis=-1) for x in modes]
    special=np.prod(content,axis=0)%8!=0
    tables=[]
    for mode in modes:
        num=inv[:,None,None]@mode[None,None]@lattices[None,:,None]
        tables.append(np.gcd.reduce(abs(num).reshape(len(inv),len(inv),48,16),axis=-1))
    u,v,w=tables
    best=0
    for i in range(len(inv)):
        valid=(u[i,:,None]*v*w[:,i][None,:])%64==0
        count=np.where(valid[:,:,special].any(axis=-1),valid.sum(axis=-1),0)
        if int(count.max())>best:
            j,k=np.unravel_index(np.argmax(count),count.shape)
            choice=[i,int(j),int(k)]
            best=int(count[j,k])
    assert best==12
    return lattices[choice].tolist(),inv[choice].tolist()


if __name__=='__main__':
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('directory',type=Path)
    ap.add_argument('output',type=Path)
    args=ap.parse_args()
    modes=np.array(read(args.directory),dtype=np.int64)
    pairs,triples=witnesses(modes)
    bases,inv=attaining_bases(modes)
    args.output.write_text(json.dumps(dict(pairs=pairs,triples=triples,bases=bases,twice_inverses=inv),
                                      separators=(',',':'))+'\n')
