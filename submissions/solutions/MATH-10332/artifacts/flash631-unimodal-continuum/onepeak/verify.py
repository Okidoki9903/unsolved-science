"""Exact rational verification of one-peak overlap certificates."""

from argparse import ArgumentParser
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
import json
from math import lcm
from pathlib import Path


def require(ok,message):
    if not ok:
        raise ValueError(message)


def add(a,b):
    return tuple(x+y for x,y in zip(a,b))


def mul(c,a):
    return tuple(c*x for x in a)


def total(rows,n):
    return tuple(map(sum,zip((0,)*n,*rows)))


def subtract(a,b):
    return add(a,mul(-1,b))


def paired_odd(n,lo,hi):
    for d in range(1,n):
        yield d,None,0
        for i in dict.fromkeys((0,lo,hi,n-1)):
            for sign in (1,-1):
                yield d,i,sign


def model(record):
    n=record['n']
    lo,hi=record['lo'],record['hi']
    require(type(n) is int and n>=2 and 0<=lo<=hi<n and hi-lo<=1,'invalid mode indices')
    require(record['method']=='cell-average' and record['kind']=='facets' and record['surrogates'] is True,
            'invalid certificate type')
    dim=n
    e=[tuple(int(i==j) for i in range(dim)) for j in range(dim)]
    u=e[0]
    s=e[1:]+[mul(-1,total(e[1:],dim))]
    above=[add(u,row) for row in s]
    below=[subtract(u,row) for row in s]
    rise=[subtract(b,a) for a,b in zip(s,s[1:])]
    fall=[mul(-1,v) for v in rise]
    forms=[u,above[0],above[-1],below[lo],below[hi]]+rise[:lo]+fall[hi:]
    return u,s,above,below,list(dict.fromkeys(forms)),list(paired_odd(n,lo,hi))


def pivots(gram):
    scale=lcm(*(v.denominator for row in gram for v in row))
    A=[[int(v*scale) for v in row] for row in gram]
    last=1
    for i in range(len(A)):
        pivot=A[i][i]
        require(pivot>0,f'nonpositive leading minor {i+1}')
        for j in range(i+1,len(A)):
            for k in range(j,len(A)):
                A[j][k],r=divmod(pivot*A[j][k]-A[i][j]*A[i][k],last)
                require(r==0,'nonexact Bareiss division')
        last=pivot


def lag_weights(record,extra):
    n=record['n']
    raw=record['lagWeights']
    require(all(type(v) is int and v>=0 for v in raw) and len(raw)==2*n-1+len(extra) and sum(raw)>0,
            'invalid lag weights')
    w=[F(v,sum(raw)) for v in raw]
    coeffs=dict(zip(range(1-n,n),w[:2*n-1]))
    for (d,*_),weight in zip(extra,w[2*n-1:],strict=True):
        coeffs[d]+=weight/2
        coeffs[-d]+=weight/2
    return w[2*n-1:],coeffs


def grouped(coeffs,n):
    return (coeffs[0],*((coeffs[d]+coeffs[-d])/2 for d in range(1,n)))


def verify(record):
    n=record['n']
    u,s,above,below,forms,extra=model(record)
    dim=len(u)
    den=record['denominator']
    L=F(record['lower'])
    pad=F(record['pad'])
    require(pad>=0 and type(den) is int and den>0,'invalid pad or denominator')
    w,coeffs=lag_weights(record,extra)
    gram=[[F(0) for _ in u] for _ in u]

    def accumulate(a,b,c):
        if not c:
            return
        c/=2
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b):
                    if y:
                        value=c*x*y
                        gram[i][j]+=value
                        gram[j][i]+=value

    for (d,i,sgn),weight in zip(extra,w,strict=True):
        p=mul(F(1,2*n),subtract(total(s[:d],dim),total(s[-d:],dim)))
        probe=mul(F(n,min(d,n-d)),p) if i is None else mul(sgn,s[i])
        accumulate(p,probe,weight)
    for d,w_d in coeffs.items():
        for i in range(max(0,-d),min(n,n-d)):
            accumulate(above[i],below[i+d],w_d/(2*n))
    correction=max(grouped(coeffs,n))/n

    pair_list=list(combinations(range(len(forms)),2))
    seen=set()
    for j,v in record['productWeights']:
        require(type(j) is int and type(v) is int and 0<=j<len(pair_list) and j not in seen and v>0,
                'invalid pair coefficient')
        seen.add(j)
        i,k=pair_list[j]
        accumulate(forms[i],forms[k],-F(v,den))
    gram[0][0]-=L+correction+(dim-1)*pad
    for i in range(1,dim):
        gram[i][i]+=pad
    pivots(gram)
    return dict(n=n,lo=record['lo'],hi=record['hi'],method=record['method'],lower=str(L),
                correction=str(correction),positiveMinors=dim,products=len(seen))


@lru_cache(maxsize=None)
def clique_number(size,distances):
    # Every clique can be translated so its leftmost vertex is zero.
    edges=set(distances)
    neighbors=[sum(1<<j for j in range(size) if abs(i-j) in edges) for i in range(size)]
    best=1
    def visit(candidates,count):
        nonlocal best
        best=max(best,count)
        while count+candidates.bit_count()>best:
            bit=candidates&-candidates
            candidates-=bit
            visit(candidates&neighbors[bit.bit_length()-1],count+1)
    visit(neighbors[0],1)
    return best


def flank_upper(weights,size):
    """Upper bound for z^T Toeplitz(weights) z on the probability simplex."""
    last=bound=weights[0]
    for level in sorted({v for v in weights[1:size] if v>last}):
        edges=tuple(d for d in range(1,size) if weights[d]>=level)
        omega=clique_number(size,edges)
        bound+=(level-last)*(1-F(1,omega))
        last=level
    return bound


def mode_bounds(records):
    modes={}
    intervals=[]
    def add_cells(n,lo,hi,lower):
        a,b=F(-n+2*lo,n),F(-n+2*(hi+1),n)
        intervals.extend(((a,b,lower),(-b,-a,lower)))
    for row in records:
        n=row['n']
        extra=model(row)[-1]
        _,terms=lag_weights(row,extra)
        weights=grouped(terms,n)
        grid_lower=F(row['lower'])+max(weights)/n
        flank=[F(0)]+[flank_upper(weights,size) for size in range(1,n+1)]
        modes.setdefault(n,[]).append((row['lo'],row['hi'],grid_lower,flank))
    for n,entries in modes.items():
        for j in range(n):
            supported=[]
            for k in range(max(0,j-1),min(n,j+2)):
                options=[grid-(flank[j+1]+flank[n-j])/(2*n) for lo,hi,grid,flank in entries
                         if lo<=k<=hi or lo<=n-1-k<=hi]
                if options:
                    supported.append(max(options))
                else:
                    break
            else:
                add_cells(n,j,j,min(supported))
    return intervals


def coverage(intervals,threshold):
    union=[]
    for a,b in sorted((a,b) for a,b,lower in intervals if lower>=threshold):
        if union and a<=union[-1][1]:
            union[-1]=(union[-1][0],max(b,union[-1][1]))
        else:
            union.append((a,b))
    return [[str(a),str(b)] for a,b in union]


def uniform_lower(intervals):
    candidates={lower for _,_,lower in intervals}
    return max((L for L in candidates if coverage(intervals,L)==[['-1','1']]),default=None)


def main():
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('certificate',type=Path)
    ap.add_argument('--threshold',type=F)
    args=ap.parse_args()
    records=json.loads(args.certificate.read_bytes())
    for rec in records:
        print(json.dumps(verify(rec),separators=(',',':')),flush=True)
    if args.threshold is not None:
        bounds=mode_bounds(records)
        floor=uniform_lower(bounds)
        print(json.dumps({'threshold':str(args.threshold),
                          'coveredPeakPositions':coverage(bounds,args.threshold),
                          'uniformLower':str(floor) if floor is not None else None},separators=(',',':')))


if __name__=='__main__':
    main()
