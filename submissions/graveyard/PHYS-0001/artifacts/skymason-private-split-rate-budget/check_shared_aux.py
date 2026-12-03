"""Exact GF(2) controls and a rate-budget screen for auxiliary shortening."""
from hashlib import sha256
from itertools import product
from pathlib import Path
import json, sys

def basis(words):
    pivots = {}
    for w in words:
        while w:
            p = w.bit_length()-1
            if p not in pivots:
                pivots[p] = w
                break
            w ^= pivots[p]
    return pivots

def rank(words):
    return len(basis(words))

def shortened(rows,n):
    """Take combinations that have zero coordinates at and above n."""
    aux={}; ret=[]; mask=(1<<n)-1
    for w in rows:
        while w>>n:
            p=w.bit_length()-1
            if p not in aux:
                aux[p]=w
                break
            w^=aux[p]
        else:
            if w&mask:ret.append(w&mask)
    return list(basis(ret).values()),len(aux)

def minimum_nonzero(rows):
    words={0}
    for w in rows:
        words|={x^w for x in words}
    return min(x.bit_count() for x in words if x)

def control(D):
    # Independent X and Z gadgets use disjoint old and auxiliary coordinates.
    # In each gadget, all D checks share its one auxiliary and have disjoint
    # old supports of size five. Both genuine shortened sectors have rank D-1.
    n=10*D; a=2
    X=[(31<<(5*j))|(1<<n) for j in range(D)]
    Z=[(31<<(5*(D+j)))|(1<<(n+1)) for j in range(D)]
    SX,ax=shortened(X,n);SZ,az=shortened(Z,n)
    assert all((x&z).bit_count()%2==0 for x,z in product(X,Z))
    assert all(w.bit_count()==6 for w in X+Z)
    assert ax==az==1 and rank(SX)==rank(SZ)==D-1
    assert minimum_nonzero(SX)==minimum_nonzero(SZ)==10
    assert n-rank(SX)-rank(SZ)==n+a-rank(X)-rank(Z)
    assert sum(w>>n&1 for w in X)==D and sum(w>>(n+1)&1 for w in Z)==D
    return dict(old_n=n,added=a,k=n+a-rank(X)-rank(Z),degree_cap=D,
                shortened_ranks=[rank(SX),rank(SZ)],projection_ranks=[ax,az],
                smallest_shortened_nonzero_weight=10,rank_bound_saturated=True)

def candidate(c):
    n,k=c['n'],c['k']; allowed=20*k//3-n
    sx,sz=c['sectors']
    assert sx['light_rank_upper']==sz['light_rank_upper']==0
    assert sx['rank']+sz['rank']==n-k
    r=n-k
    a3=(r+1)//2
    a4=(r+2)//3
    return dict(n=n,k=k,allowed=allowed,min_a_cap_3=a3,max_rate_cap_3=[k,n+a3],
                min_a_cap_4=a4,cap_4_excluded_by_this_bound=(a4>allowed),
                minimum_degree_four_pivots_if_cap_4=max(0,r-2*allowed))

if __name__=='__main__':
    inp=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('two_bases_receipt.json')
    data=inp.read_bytes()
    a=json.loads(data)
    assert len(a['cases'])==8
    cases=[candidate(c) for c in a['cases']]
    assert all(c['min_a_cap_3']>c['allowed']>=c['min_a_cap_4'] for c in cases)
    print(json.dumps(dict(mitten_replay_sha256=sha256(data).hexdigest(),cases=cases,
         controls=[control(D) for D in (2,3,4)]),sort_keys=True,separators=(',',':')))
