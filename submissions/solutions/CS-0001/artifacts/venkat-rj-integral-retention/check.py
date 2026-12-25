"""Verify the canonical 32/12 integral-retention dichotomy. Standard library only."""
from argparse import ArgumentParser
from functools import lru_cache
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, permutations
from math import gcd, prod
from pathlib import Path
import json

PINS = {
    'L':'acd034de1ccd02570d41b098827666f062346eccc8eceea9b352e292391d05fa',
    'R':'bde98dc3051e8109bf1c2de5c30dbd671345d39acd6c5c2d1cc3c7c1256777b8',
    'P':'fcd97838986bf12d7704723335a1cc72effe337dfede46ed9558ed094d772a0d',
}
ROOT=Path(__file__).parent


def read(directory):
    modes=[]
    for mode,expected in PINS.items():
        raw=(directory/f'4x4x4_48_canonical_{mode}.sms').read_bytes()
        assert sha256(raw).hexdigest()==expected
        lines=[line.split() for line in raw.decode().splitlines() if line.strip() and not line.startswith('#')]
        matrices=[[[0]*4 for _ in range(4)] for _ in range(48)]
        for i,j,v in lines[1:-1]:
            term,entry=(int(i)-1,int(j)-1) if mode!='P' else (int(j)-1,int(i)-1)
            row,col=divmod(entry,4)
            if mode=='P':row,col=col,row
            value=2*Fraction(v)
            assert value.denominator==1
            matrices[term][row][col]=int(value)
        modes.append(matrices)
    return modes


def mm(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]


def tr(a):
    return sum(a[i][i] for i in range(4))


def content(a):
    return gcd(*(v for row in a for v in row))


def confirm_identity(modes):
    sums={}
    def nonzero(m):
        return [(i,j,v) for i,row in enumerate(m) for j,v in enumerate(row) if v]
    for a,b,c in zip(*modes):
        for i,j,u in nonzero(a):
            for k,l,v in nonzero(b):
                for t,s,w in nonzero(c):
                    key=(i,j,k,l,t,s)
                    sums[key]=sums.get(key,0)+u*v*w
    expected={(i,j,j,k,k,i):8 for i in range(4) for j in range(4) for k in range(4)}
    assert {k:v for k,v in sums.items() if v}==expected


def obstruction(modes,ids,pb,pc,cycles):
    a,b,c=modes
    n=len(ids)
    assert sorted(pb)==sorted(pc)==sorted(j for cycle in cycles for j in cycle)==list(range(n))
    blocks=[mm(mm(a[ids[i]],b[ids[pb[i]]]),c[ids[pc[i]]]) for i in range(n)]
    value=1
    for cycle in cycles:
        mat=blocks[cycle[0]]
        for j in cycle[1:]:
            mat=mm(mat,blocks[j])
        value*=tr(mat)
    return value%(2**(3*n))!=0


def max_good(vertices,forbidden_pairs):
    neighbors=[sum(1<<j for j,y in enumerate(vertices) if tuple(sorted((x,y))) in forbidden_pairs)
               for x in vertices]
    @lru_cache(None)
    def maximum(mask):
        if not mask:return 0
        bit=mask&-mask
        rest=mask^bit
        return max(maximum(rest),1+maximum(rest & ~neighbors[bit.bit_length()-1]))
    return maximum((1<<len(vertices))-1)


def upper(special,ordinary,pairs,triples):
    maxima={}
    for size in range(1,len(special)+1):
        for subset in combinations(special,size):
            if any(p in pairs for p in combinations(subset,2)) or any(p in triples for p in combinations(subset,3)):
                continue
            allowed=[g for g in ordinary if all(tuple(sorted((g,x))) not in pairs for x in subset)
                     and all(tuple(sorted((g,x,y))) not in triples for x,y in combinations(subset,2))]
            forbidden={p for p in combinations(allowed,2) if any(tuple(sorted((*p,x))) in triples for x in subset)}
            count=size+max_good(allowed,forbidden)
            maxima[size]=max(maxima.get(size,0),count)
    return maxima


def lower(modes,cert):
    bases=cert['bases']
    inverses=cert['twice_inverses']
    twice_identity=[[2*int(i==j) for j in range(4)] for i in range(4)]
    assert all(mm(i,b)==twice_identity for i,b in zip(inverses,bases))
    kept=[]
    for r,term in enumerate(zip(*modes)):
        factors=[mm(mm(inverses[i],m),bases[(i+1)%3]) for i,m in enumerate(term)]
        # Each displayed factor is four times the transformed factor.
        if prod(content(m) for m in factors)%64==0:
            kept.append(r)
    return kept


def run(directory):
    modes=read(directory)
    confirm_identity(modes)
    special=[r for r,t in enumerate(zip(*modes)) if prod(content(m) for m in t)%8]
    ordinary=[r for r in range(48) if r not in special]
    cert=json.loads((ROOT/'certificate.json').read_text())
    perms=list(permutations(range(3)))
    cy3=[[[0],[1],[2]],[[0,1],[2]],[[0,2],[1]],[[1,2],[0]],[[0,1,2]],[[0,2,1]]]
    pairs=set()
    triples=set()
    for i,j,pb,pc,sep in cert['pairs']:
        assert 0<=i<j<48
        b=[1,0] if pb else [0,1]
        c=[1,0] if pc else [0,1]
        assert obstruction(modes,(i,j),b,c,[[0],[1]] if sep else [[0,1]])
        pairs.add((i,j))
    for i,j,k,pb,pc,cycle in cert['triples']:
        assert 0<=i<j<k<48
        assert obstruction(modes,(i,j,k),perms[pb],perms[pc],cy3[cycle])
        triples.add((i,j,k))
    maxima=upper(special,ordinary,pairs,triples)
    attained=lower(modes,cert)
    assert len(ordinary)==32 and max(maxima.values())==12
    assert len(attained)==12 and set(attained)&set(special)
    return dict(pair_obstructions=len(pairs),triple_obstructions=len(triples),
                canonical_integral=len(ordinary),upper_by_special_count=maxima,
                sharp_with_special=len(attained),witness_terms=attained)


if __name__=='__main__':
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('directory',type=Path)
    print(json.dumps(run(ap.parse_args().directory),sort_keys=True))
