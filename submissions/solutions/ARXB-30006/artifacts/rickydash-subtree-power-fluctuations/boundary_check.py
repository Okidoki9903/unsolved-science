"""Independent finite joint laws and continuum integrals for the balance indices."""

import itertools
import json
import math
from fractions import Fraction as Q
from functools import cache

import mpmath as mp
import numpy as np


@cache
def topologies(n):
    if n == 1:
        return [(None,Q(1))]
    harmonic = sum(Q(1,i) for i in range(1,n))
    output = []
    for k in range(1,n):
        weight = Q(n,2*k*(n-k))/harmonic
        for (a,wa),(b,wb) in itertools.product(topologies(k),topologies(n-k)):
            output.append(((a,b),weight*wa*wb))
    return output


def direct_indices(tree):
    # Leaf paths give depths and pairwise common-prefix lengths directly.
    paths = []
    imbalances = []
    def descend(node,path):
        if node is None:
            paths.append(path)
            return 1
        i = descend(node[0],path+(0,))
        j = descend(node[1],path+(1,))
        imbalances.append(abs(i-j))
        return i+j
    descend(tree,())
    cophenetic = 0
    for a,b in itertools.combinations(paths,2):
        cophenetic += sum(1 for _ in itertools.takewhile(lambda z:z[0]==z[1],zip(a,b)))
    return sum(map(len,paths)),sum(imbalances),cophenetic


def finite_checks():
    mean = [(0,0,0),(0,0,0)]
    cov = [{},{}]
    pairs = list(itertools.combinations_with_replacement(range(3),2))
    cov[1] = {p:Q(0) for p in pairs}
    count = 0
    for n in range(2,10):
        h = sum(Q(1,i) for i in range(1,n))
        weights = [Q(n,2*i*(n-i))/h for i in range(1,n)]
        conditional = []
        for i in range(1,n):
            j = n-i
            toll = (n,abs(i-j),math.comb(i,2)+math.comb(j,2))
            conditional.append([a+b+c for a,b,c in zip(mean[i],mean[j],toll)])
        m = [sum(w*v[p] for w,v in zip(weights,conditional)) for p in range(3)]
        c = {(p,q):sum(weights[i-1]*(cov[i][p,q]+cov[n-i][p,q]+
                                     (conditional[i-1][p]-m[p])*(conditional[i-1][q]-m[q]))
                       for i in range(1,n)) for p,q in pairs}
        mean.append(m)
        cov.append(c)
        direct = [(direct_indices(t),w) for t,w in topologies(n)]
        assert all(sum(w*v[p] for v,w in direct)==m[p] for p in range(3))
        assert all(sum(w*(v[p]-m[p])*(v[q]-m[q]) for v,w in direct)==c[p,q] for p,q in pairs)
        count += len(direct)
    return count


def integrals():
    mp.mp.dps = 50
    def entropy(u):
        return -u*mp.log(u)-(1-u)*mp.log1p(-u)
    def integrate(f):
        return mp.quad(lambda u:f(u)/(u*(1-u)),[0,mp.mpf('0.1'),mp.mpf('0.5')])
    z = mp.zeta(2)
    assert abs(integrate(entropy)-z) < mp.mpf('1e-44')
    v = integrate(lambda u:entropy(u)**2)
    assert abs(v-(2*mp.zeta(3)-z)) < mp.mpf('1e-44')
    records = {}
    for label in ['1.25','2','3','3.75']:
        p = mp.mpf(label)
        numerator = integrate(lambda u:entropy(u)*(-mp.expm1(p*mp.log1p(-u))-u**p))
        closed = mp.polygamma(1,1)-mp.polygamma(1,1+p)+(mp.digamma(1)-mp.digamma(1+p))/p
        assert abs(numerator-closed) < mp.mpf('1e-44')
        k = lambda x:mp.digamma(x)-mp.digamma(1)
        cov = numerator/(z*k(p)*k(1+p))
        records[label] = mp.nstr(cov,24)
        if p == 2:
            assert abs(cov/2-1/mp.pi**2) < mp.mpf('1e-44')
    return dict(entropy_variance=mp.nstr(v/z**2,24),
                entropy_cophenetic_covariance=mp.nstr(1/mp.pi**2,24),power_covariances=records)


def large_examples():
    N = 2048
    m = np.zeros((3,N+1))
    c = np.zeros((3,3,N+1))
    result = []
    for n in range(2,N+1):
        i = np.arange(1,n,dtype=float)
        j = n-i
        w = 1/(i*j)
        w /= w.sum()
        toll = np.array([np.full(n-1,n),abs(i-j),(i*(i-1)+j*(j-1))/2])
        expr = toll+m[:,1:n]+m[:,n-1:0:-1]
        m[:,n] = expr@w
        dif = expr-m[:,n,None]
        c[:,:,n] = (c[:,:,1:n]+c[:,:,n-1:0:-1])@w+(dif*w)@dif.T
        if n in (128,512,2048):
            base = (n*math.log(n))**2
            result.append(dict(n=n,scaled_variance_of_centered_difference=round((c[0,0,n]+c[1,1,n]-2*c[0,1,n])/base,9),
                               scaled_sackin_cophenetic_covariance=round(c[0,2,n]/(n*base),9),
                               scaled_colless_cophenetic_covariance=round(c[1,2,n]/(n*base),9)))
    return result


if __name__ == '__main__':
    print(json.dumps(dict(exact_ordered_topologies=finite_checks(), continuum=integrals(),
                         finite_illustrations=large_examples()),indent=2))
