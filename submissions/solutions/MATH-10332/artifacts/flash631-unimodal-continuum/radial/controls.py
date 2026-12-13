"""Exact small controls for the radius formula, rounding, and lower verifier."""

from copy import deepcopy
from fractions import Fraction as F
from itertools import combinations_with_replacement
import json
from pathlib import Path

from upper import monotone, score
from verify import lag_entry, require, verify


def length(a,b,t):
    return max(F(0),min(a,b-t)-max(-a,-b-t))


def objective(a,b,t):
    return (length(a,1,t)+length(b,1,t))/2-length(a,b,t)


def neighbors(r,n):
    z=r*n
    a=z.numerator//z.denominator
    u=z-a
    return [(F(a,n),1-u),(F(a+1,n),u)] if u else [(r,F(1))]


def interpolation_controls():
    checked=0
    for n in range(2,7):
        states=[F(i,4*n) for i in range(4*n+1)]
        weights=[F(1+(d%4),sum(1+(i%4) for i in range(2*n+1))) for d in range(2*n+1)]
        eps=max(2*weights[0],*weights[1:])/(4*n)
        for a,b in combinations_with_replacement(states,2):
            excess=F(0)
            for d,w in enumerate(weights):
                t=F(d,n)
                interp=sum(pa*pb*lag_entry(n,d,int(x*n),int(y*n))
                           for x,pa in neighbors(a,n) for y,pb in neighbors(b,n))
                exact=objective(a,b,t)
                excess+=w*(interp-exact)
                checked+=1
            require(excess<=eps,'weighted interpolation inequality failed')
    return checked


def direct_profile(profile,t):
    n=len(profile)
    width=F(2,n)
    left=[-1+width*i for i in range(n+1)]
    return sum(a*(1-b)*max(0,min(left[i+1],left[j+1]-t)-max(left[i],left[j]-t))
               for i,a in enumerate(profile) for j,b in enumerate(profile))


def profile_controls():
    checked=0
    for n in range(2,6):
        cases=[]
        for i,j in combinations_with_replacement(range(n//2+1),2):
            weights=[0]*(n+1)
            for k in (i,n-i,j,n-j):
                weights[k]+=1
            cases.append((weights,4))
        j=n//2+1
        weights=[0]*(n+1)
        weights[0],weights[j]=2*j-n,n
        cases.append((weights,2*j))
        for weights,den in cases:
            profile=monotone({'radius_den':2*n,'mass_den':den,
                              'atoms':[(2*k,w) for k,w in enumerate(weights) if w]})
            peak,_=score(profile)
            support=[(F(k,n),F(w,den)) for k,w in enumerate(weights) if w]
            for d in range(-4*n,4*n+1):
                t=F(d,2*n)
                exact=direct_profile(profile,t)
                mixture=sum(pa*pb*objective(a,b,t) for a,pa in support for b,pb in support)
                require(exact==mixture and exact<=peak,'signed radius identity or grid peak failed')
                checked+=1
    return checked


def tampered_controls():
    certificate=json.loads(Path(__file__).with_name('n48.json').read_bytes())
    raised=dict(certificate,lower='2/5')
    negative=deepcopy(certificate)
    negative['lagWeights'][0]=-1
    for test in (raised,negative):
        try:
            verify(test)
        except ValueError:
            continue
        raise ValueError('corrupted certificate passed')
    return 2


if __name__=='__main__':
    print(json.dumps({'interpolationLagChecks':interpolation_controls(),
                      'signedProfileChecks':profile_controls(),
                      'tamperedCertificatesRejected':tampered_controls()},separators=(',',':')))
