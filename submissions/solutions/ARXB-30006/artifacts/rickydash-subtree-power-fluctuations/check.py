"""Exact labelled, ordered-tree, and noninteger checks for subtree power limits."""

import itertools
import json
import math
from fractions import Fraction as Q
from functools import cache

import mpmath as mp
import numpy as np


@cache
def harmonic(n):
    return sum((Q(1,i) for i in range(1,n+1)),Q(0))


@cache
def beta(a,b):
    return Q(math.factorial(a-1)*math.factorial(b-1),math.factorial(a+b-1))


def covariance(p,q):
    a,b,c = harmonic(p-1),harmonic(q-1),harmonic(p+q-1)
    return (a+b-c+beta(p,q))/(a*b*c)


def tagged_covariance(p,q):
    # Enumerate every unordered first split of the p+q labelled points. Label
    # zero is kept in the first child to count each unordered split once.
    n = p+q
    group_a = (1<<p)-1
    full = (1<<n)-1
    group_b = full^group_a
    rate = survive_a = survive_b = survive_both = Q(0)
    for first in range(1,full,2):
        size = first.bit_count()
        density = beta(size,n-size)
        rate += density
        a = first & group_a in (0,group_a)
        b = first & group_b in (0,group_b)
        if a:
            survive_a += density
        if b:
            survive_b += density
        if a and b:
            survive_both += density
    hp,hq = harmonic(p-1),harmonic(q-1)
    assert rate == harmonic(n-1) and survive_both == beta(p,q)
    # If both groups survive the first split, they are in different children.
    # Their residual separation times are then independent exponentials.
    product = (2 + survive_a/hp + survive_b/hq)/rate**2 + survive_both/(rate*hp*hq)
    return product - 1/(hp*hq)


def polynomial_covariance(p,q):
    # 1-x**p-(1-x)**p is the sum of the interior binomial terms.
    bracket = sum(math.comb(p,i)*math.comb(q,j)*beta(i+j,p+q-i-j)
                  for i in range(1,p) for j in range(1,q))/2
    return bracket/(harmonic(p-1)*harmonic(q-1)*harmonic(p+q-1))


def split(n,i):
    return Q(n,2*i*(n-i))/harmonic(n-1)


@cache
def trees(n):
    # Each tuple retains one ordered topology, even if its statistics duplicate
    # another tuple's. The entries are its probability, S(2), and S(3).
    if n == 1:
        return [(Q(1),0,0)]
    result = []
    for i in range(1,n):
        root = split(n,i)
        for left,right in itertools.product(trees(i),trees(n-i)):
            result.append((root*left[0]*right[0],n**2+left[1]+right[1],n**3+left[2]+right[2]))
    return result


def exact_tree_checks(nmax):
    mean = {2:[0,Q(0)],3:[0,Q(0)]}
    pairs = [(2,2),(2,3),(3,3)]
    cov = {pair:[0,Q(0)] for pair in pairs}
    checked = 0
    for n in range(2,nmax+1):
        prob = [split(n,i) for i in range(1,n)]
        assert sum(prob) == 1
        conditional = {}
        for p,v in mean.items():
            conditional[p] = [v[i]+v[n-i]+n**p for i in range(1,n)]
            v.append(sum(w*x for w,x in zip(prob,conditional[p])))
        for p,q in pairs:
            v = cov[p,q]
            v.append(sum(w*(v[i]+v[n-i]+(conditional[p][i-1]-mean[p][n])*
                            (conditional[q][i-1]-mean[q][n])) for i,w in enumerate(prob,1)))
        shapes = trees(n)
        assert len(shapes) == math.comb(2*n-2,n-1)//n
        assert sum(t[0] for t in shapes) == 1
        for p in (2,3):
            assert sum(t[0]*t[p-1] for t in shapes) == mean[p][n]
        for p,q in pairs:
            assert sum(t[0]*(t[p-1]-mean[p][n])*(t[q-1]-mean[q][n]) for t in shapes) == cov[p,q][n]
        checked += len(shapes)
    return checked


def fractional_checks():
    mp.mp.dps = 50
    output = []
    for label_p,label_q in [('1.25','1.5'),('1.5','2.5'),('2.5','3.75')]:
        p,q = (mp.mpf(s) for s in (label_p,label_q))
        def hp(s):
            return mp.digamma(s)-mp.digamma(1)
        def loss(s,u):
            return -mp.expm1(s*mp.log1p(-u))-u**s
        cross = mp.quad(lambda u:loss(p,u)*loss(q,u)/(u*(1-u)),[0,mp.mpf('0.1'),mp.mpf('0.5')])
        rhs = hp(p)+hp(q)-hp(p+q)+mp.beta(p,q)
        assert abs(rhs-cross) < mp.mpf('1e-43')
        output.append(dict(p=label_p,q=label_q,covariance=mp.nstr(cross/(hp(p)*hp(q)*hp(p+q)),24)))
    return output


def discrete_examples():
    # The law of total covariance avoids subtracting two large raw moments.
    N = 2048
    powers = (2,3)
    pairs = ((2,2),(2,3),(3,3))
    means = {p:np.zeros(N+1) for p in powers}
    covs = {pair:np.zeros(N+1) for pair in pairs}
    examples = []
    for n in range(2,N+1):
        i = np.arange(1,n,dtype=float)
        w = 1/(i*(n-i))
        w /= w.sum()
        residuals = {}
        for p,v in means.items():
            sub = v[1:n]+v[n-1:0:-1]
            child_mean = w@sub
            v[n] = n**p+child_mean
            residuals[p] = sub-child_mean
        for (p,q),v in covs.items():
            v[n] = w@(v[1:n]+v[n-1:0:-1]+residuals[p]*residuals[q])
        if n in (128,512,2048):
            examples.append({'n':n, 'scaled_covariances':{
                f'{p},{q}':round(v[n]/(n**(p+q)*math.log(n)**2),9) for (p,q),v in covs.items()}})
    return examples


def main():
    checks = {}
    for p,q in itertools.product(range(2,7),repeat=2):
        c = covariance(p,q)
        assert tagged_covariance(p,q) == c == polynomial_covariance(p,q)
        if p in (2,3) and q in (2,3):
            checks[f'{p},{q}'] = str(c)
    determinant = covariance(2,2)*covariance(3,3)-covariance(2,3)**2
    assert determinant == Q(888,941875)
    return {'ordered_topologies_checked_at_2_through_9_leaves':exact_tree_checks(9),
            'integer_exponent_pairs_with_three_independent_evaluations':25,
            'quadratic_cubic_covariances':checks, 'determinant':str(determinant),
            'noninteger_cross_checks':fractional_checks(), 'finite_discrete_illustrations':discrete_examples()}


if __name__ == '__main__':
    print(json.dumps(main(),indent=2))
