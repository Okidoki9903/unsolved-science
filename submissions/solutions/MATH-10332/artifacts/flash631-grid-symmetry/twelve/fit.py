"""Fixed-size local fits with exact directed-lag replay."""

from argparse import ArgumentParser
from fractions import Fraction
import json
from math import floor
import os
from time import process_time

for variable in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[variable] = '1'

N, L, SCALE = 6, 12, 10**14


def replay(points, scale=SCALE):
    if (type(scale) is not int or scale < 1 or len(points) != L or sum(points) != N*scale or
            any(type(x) is not int or not 0 <= x <= scale for x in points)):
        raise ValueError('invalid balanced profile')
    signed = {d:sum(points[i]*(scale-points[j]) for i in range(L) for j in range(L) if j-i == d)
              for d in range(1-L,L)}
    largest = max(signed.values())
    return Fraction(largest,N*scale*scale), signed


def balanced_round(x, symmetric):
    target = (N//2 if symmetric else N)*SCALE
    p = [min(SCALE,max(0,floor(float(t)*SCALE))) for t in x]
    delta = target-sum(p)
    for j in sorted(range(len(p)),key=lambda i: abs(p[i]-SCALE/2)):
        inc = max(-p[j],min(delta,SCALE-p[j]))
        p[j] += inc
        delta -= inc
    if delta:
        raise ValueError('failed exact mass correction')
    return p+p[::-1] if symmetric else p


def one_search(symmetric, runs, seed):
    import numpy as np
    from scipy.optimize import minimize

    matrix = np.array([[[(j-i == d) for j in range(L)] for i in range(L)]
                       for d in range(1-L,L)],dtype=float)/N
    reverse = np.swapaxes(matrix,1,2)
    variables = N if symmetric else L
    lift = np.vstack((np.eye(N),np.eye(N)[::-1])) if symmetric else np.eye(L)
    mass = N/2 if symmetric else N
    rng = np.random.default_rng(seed)
    start = process_time()

    def residual(x):
        p = lift@x[:-1]
        return x[-1]-(matrix@(1-p))@p

    def derivative(x):
        p = lift@x[:-1]
        result = matrix@(1-p)-reverse@p
        return np.c_[-result@lift,np.ones(2*L-1)]

    constraints = [{'type':'eq','fun':lambda x: x[:-1].sum()-mass,
                    'jac':lambda x: np.r_[np.ones(variables),0.]},
                   {'type':'ineq','fun':residual,'jac':derivative}]
    gradient = np.r_[np.zeros(variables),1.]
    champions = {}
    for j in range(runs):
        x = rng.beta(.7,.7,size=variables)
        if x.sum() >= mass:
            x *= mass/x.sum()
        else:
            x += (1-x)*(mass-x.sum())/(variables-x.sum())
        f = minimize(lambda x:x[-1],np.r_[x,.6],jac=lambda x:gradient,
                     method='SLSQP',constraints=constraints,bounds=[(0.,1.)]*variables+[(0.,1.)],
                     options={'maxiter':180,'ftol':2e-13})
        exact = balanced_round(f.x[:-1],symmetric)
        peak, signed = replay(exact)
        key = round(float(peak),9)
        old = champions.get(key)
        if old is None or peak < Fraction(old['peak']):
            lies = sorted(d for d,h in signed.items() if max(signed.values())-h <= 10**20)
            champions[key] = dict(peak=str(peak),decimal=float(peak),profile=exact,
                                  nearActive=lies, fitSuccess=bool(f.success), restart=j)
    return dict(n=N,cells=L,symmetric=symmetric,runs=runs,seed=seed,scale=SCALE,
                cpuSeconds=round(process_time()-start,4),
                champions=sorted(champions.values(),key=lambda x:Fraction(x['peak'])))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--runs',type=int,default=80)
    options = parser.parse_args()
    for flag in (False,True):
        print(json.dumps(one_search(flag,options.runs,36006+int(flag)),separators=(',',':')),flush=True)
