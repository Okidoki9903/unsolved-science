"""Check a rational lower bound for all center-monotone profiles."""

import argparse
from fractions import Fraction as F
import json
from math import lcm
from pathlib import Path


def require(value,message):
    if not value:
        raise ValueError(message)


def kernel(k,i,j):
    """Integer overlap of centered intervals in radius units."""
    return max(i+j-k,0)-max(i-j-k,0)-max(j-i-k,0)


def lag_entry(n,k,i,j):
    return F(kernel(k,i,n)+kernel(k,j,n)-2*kernel(k,i,j),2*n)


def restricted(A,n):
    # p_0 = sum_{i=1}^n ((2i-n)/n) p_i follows from the mean constraint.
    a=[F(2*i-n,n) for i in range(n+1)]
    return [[A[i][j]+a[i]*A[0][j]+a[j]*A[i][0]+a[i]*a[j]*A[0][0]
             for j in range(1,n+1)] for i in range(1,n+1)]


def positive_definite(A):
    """Exact leading-minor signs by fraction-free elimination."""
    scale=lcm(*(x.denominator for row in A for x in row))
    M=[[int(x*scale) for x in row] for row in A]
    n=len(M)
    last=1
    for k in range(n):
        pivot=M[k][k]
        require(pivot>0,f'nonpositive leading minor at {k+1}')
        for i in range(k+1,n):
            for j in range(i,n):
                value,rem=divmod(pivot*M[i][j]-M[k][i]*M[k][j],last)
                require(rem==0,'fraction-free division was inexact')
                M[i][j]=value
        last=pivot
    return n


def verify(record):
    n=record['grid']
    require(type(n) is int and n>=2,'invalid grid size')
    lower=F(record['lower'])
    lag_weights=record['lagWeights']
    slack_weights=record['pairWeights']
    den=record['pairDenominator']
    require(type(den) is int and den>0,'pair denominator')
    require(len(lag_weights)==2*n+1 and all(type(x) is int and x>=0 for x in lag_weights),
            'lag weights must be nonnegative integers')
    count=sum(lag_weights)
    require(count>0,'nonzero total lag weight required')
    weights=[F(x,count) for x in lag_weights]
    active=[(i,w) for i,w in enumerate(weights) if w>0]
    error=max(2*weights[0],*weights[1:])/(4*n)
    grid_lower=lower+error
    pad=F(record.get('pad','0'))
    require(pad>=0,'negative padding')
    # Subtract pad*(1-sum(p_i^2)), nonnegative on the probability simplex.
    gram=[[sum(w*lag_entry(n,k,i,j) for k,w in active)-grid_lower-pad*(i!=j)
           for j in range(n+1)] for i in range(n+1)]
    seen=set()
    for i,j,a in slack_weights:
        require(type(i) is int and type(j) is int and type(a) is int and 0<=i<=j<=n and a>0,
                'invalid nonnegative pair coefficient')
        require((i,j) not in seen,'duplicate pair coefficient')
        seen.add((i,j))
        gram[i][j]-=F(a,den if i==j else 2*den)
        if i!=j:
            gram[j][i]-=F(a,2*den)
    pivots=positive_definite(restricted(gram,n))
    return {'grid':n,'lower':str(lower),'roundingPenalty':str(error),'gridWeightedLower':str(grid_lower),
            'positiveLagWeights':len(active),'positivePairWeights':len(seen),'positivePrincipalMinors':pivots}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate',type=Path)
    args=parser.parse_args()
    result=verify(json.loads(args.certificate.read_bytes()))
    print(json.dumps(result,separators=(',',':')))


if __name__=='__main__':
    main()
