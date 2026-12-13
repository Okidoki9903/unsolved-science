"""Rational certificates for the discrete trapezoidal relaxation."""

from argparse import ArgumentParser
from fractions import Fraction as F
from functools import lru_cache
import json
from math import ceil, floor, lcm
import os
from pathlib import Path

for name in ('OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'OMP_NUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[name] = '1'

DENOMINATOR = 10**12
BOX_SCALE = 10**18
HERE = Path(__file__).resolve().parent


def require(ok, message):
    if not ok:
        raise ValueError(message)


def atan_bounds(q):
    terms = 28
    lower = sum((-1)**j * q**(2*j+1)/(2*j+1) for j in range(terms))
    return lower, lower+q**(2*terms+1)/(2*terms+1)


al, au = atan_bounds(F(1,5))
bl, bu = atan_bounds(F(1,239))
PI_LOW, PI_HIGH = 16*al-4*bu, 16*au-4*bl


def sine_bounds(x):
    term, low = x, F(0)
    for j in range(18):
        low += term
        term *= -x*x/((2*j+2)*(2*j+3))
    return low, low+term


@lru_cache(maxsize=None)
def sin_pi(r):
    r %= 2
    if r > 1:
        a, b = sin_pi(r-1)
        return -b, -a
    r = min(r,1-r)
    if r == F(1,2):
        return F(1),F(1)
    if r == 0:
        return F(0),F(0)
    require(r*PI_HIGH < PI_LOW/2, 'sine interval crosses a turning point')
    return sine_bounds(r*PI_LOW)[0], sine_bounds(r*PI_HIGH)[1]


def kernel_coefficients(n):
    # Square the trigonometric Fejér polynomial, then normalize its mean.
    a = {k: n-abs(k) for k in range(1-n,n)}
    norm = sum(x*x for x in a.values())
    return [F(sum(v*a.get(k-j,0) for j,v in a.items()), norm) for k in range(2*n-1)]


@lru_cache(maxsize=None)
def box(n):
    coeff = kernel_coefficients(n)
    bound = []
    for j in range(4*n):
        low, high = F(0), F(0)
        for k in range(1,len(coeff),2):
            a,b = sin_pi(F(k*(2*j+1),4*n))
            low += coeff[k]*a/k
            high += coeff[k]*b/k
        scaled = [2*a/b for a in (low,high) for b in (PI_LOW,PI_HIGH)]
        low, high = F(1,2)+min(scaled), F(1,2)+max(scaled)
        bound.append((max(F(0),F(floor(low*BOX_SCALE),BOX_SCALE)),
                      min(F(1),F(ceil(high*BOX_SCALE),BOX_SCALE))))
    require(all(0 <= a <= b <= 1 for a,b in bound), 'bad kernel box')
    require(all(bound[j] == bound[(2*n-1-j)%(4*n)] for j in range(4*n)), 'reflection')
    require(all(bound[j] == (1-bound[j+2*n][1],1-bound[j+2*n][0]) for j in range(2*n)), 'half shift')
    require(sum(a for a,_ in bound) > n, 'rational feasible region too small')
    return tuple(bound)


def positive(matrix):
    # Fraction-free elimination checks all leading principal minors.
    matrix = [row.copy() for row in matrix]
    previous = 1
    for k in range(len(matrix)):
        pivot = matrix[k][k]
        require(pivot > 0, 'matrix has a nonpositive leading principal minor')
        for i in range(k+1,len(matrix)):
            for j in range(i,len(matrix)):
                numerator = pivot*matrix[i][j]-matrix[k][i]*matrix[k][j]
                matrix[i][j], remainder = divmod(numerator,previous)
                require(remainder == 0, 'nonintegral fraction-free division')
        previous = pivot


def lag_weights(groups):
    width = 2*(len(groups)-1)
    total = sum(groups)
    out = [F(0)]*width
    out[0], out[width//2] = F(groups[0],total), F(groups[-1],total)
    for k in range(1,width//2):
        out[k] = out[-k] = F(groups[k],2*total)
    return out


def check_lower(cert):
    n = cert['n']
    width = 4*n
    groups, diagonal, scale = cert['lagGroups'], cert['diag'], cert['scale']
    sets, costs = cert['sets'], cert['setCosts']
    require(len(groups) == 2*n+1 and len(diagonal) == width and len(sets) == len(costs), 'bad dimension')
    require(all(type(x) is int and x >= 0 for x in groups+diagonal+costs) and sum(groups) > 0, 'bad weight')
    require(type(scale) is int and scale > 0, 'bad denominator')
    require(all(s == sorted(set(s)) and set(s) <= set(range(width)) for s in sets), 'bad aggregate subset')
    w = lag_weights(groups)
    y = [F(x,scale) for x in diagonal]
    fixed = [F(x,scale) for x in costs]
    # Integer matrix for E^T(diag(y) + sum eta v v^T - W) E,
    # with E's columns given by coordinate vectors minus the last one.
    den = lcm(scale,2*sum(groups))
    mat = [[int(-den*w[(j-i)%width]) for j in range(width)] for i in range(width)]
    for i,d in enumerate(y):
        mat[i][i] += int(den*d)
    for s,v in zip(sets,fixed):
        mass = int(den*v)
        for i in s:
            for j in s:
                mat[i][j] += mass
    projected = [[mat[i][j]-mat[i][-1]-mat[-1][j]+mat[-1][-1] for j in range(width-1)]
                 for i in range(width-1)]
    positive(projected)
    low, high = zip(*box(n))
    lower = sum(w[k]*sum(low[j]*low[(j+k)%width] for j in range(width)) for k in range(width))
    lower -= sum(d*b*b for d,b in zip(y,high))
    for s,v in zip(sets,fixed):
        mass = sum(high[j] for j in s)
        lower -= v*min(mass,sum(high)-mass)**2
    return max(F(1,4),lower/(4*n))


def check_upper(candidate, n):
    width = 4*n
    scale = candidate['scale']
    low, high = zip(*box(n))
    require(type(scale) is int and scale > 0, 'bad candidate denominator')
    require(len(candidate['p']) == width and all(type(x) is int for x in candidate['p']), 'bad candidate samples')
    p = [F(x,scale) for x in candidate['p']]
    require(sum(p) == n and all(0 <= x <= b for x,b in zip(p,low)), 'upper candidate fails mass or box')
    return max(sum(p[j]*(high[(j+k)%width]-p[(j+k)%width]) for j in range(width))/n for k in range(width))


def subset_family(n):
    width = 4*n
    # Nested centered intervals and strips at the two support boundaries.
    intervals = [set((n-r+j)%width for j in range(2*r)) for r in range(1,2*n)]
    intervals += [set((left+j)%width for j in range(size)) for left in (0,n,2*n,3*n)
                  for size in (n,2*n) if left+size <= width]
    all_positions = set(range(width))
    canonical = {min(tuple(sorted(s)),tuple(sorted(all_positions-s))) for s in intervals}
    return [list(s) for s in sorted(canonical)]


def fit_lower(n, aggregate):
    import numpy as np
    from cvxopt import matrix, solvers
    from scipy.linalg import null_space

    width = 4*n
    low, high = zip(*box(n))
    b = np.array([float(a+c)*.5 for a,c in zip(low,high)])
    weights = []
    scores = []
    identity = np.eye(width)
    for k in range(2*n+1):
        w = .5*(np.roll(identity,k,axis=1)+np.roll(identity,-k,axis=1))
        weights.append(w)
        scores.append(float(b@w@b))
    sets = subset_family(n) if aggregate else []
    for i in range(width):
        weights.append(-np.outer(identity[i],identity[i]))
        scores.append(-b[i]**2)
    for s in sets:
        v = identity[s].sum(axis=0)
        weights.append(-np.outer(v,v))
        scores.append(-min(float(b@v),float(b.sum()-b@v))**2)
    subspace = null_space(np.ones((1,width)))
    gram = np.column_stack([np.ravel(subspace.T@w@subspace,order='F') for w in weights])
    count = len(weights)
    normalize = np.r_[np.ones(2*n+1),np.zeros(count-2*n-1)]
    solvers.options.update(show_progress=False,maxiters=100,abstol=1e-8,reltol=1e-8,feastol=1e-8)
    fit = solvers.sdp(matrix(-np.array(scores)),Gl=matrix(-np.eye(count)),hl=matrix(np.zeros(count)),
                      Gs=[matrix(gram)],hs=[matrix(0.0,(width-1,width-1))],
                      A=matrix(normalize.reshape(1,-1)),b=matrix([1.0]))
    require(fit['x'] is not None, 'no numerical lower proposal')
    entries = [max(0,round(float(x)*DENOMINATOR)) for x in fit['x']]
    groups, diagonal, tails = entries[:2*n+1], entries[2*n+1:6*n+1], entries[6*n+1:]
    nonzero = [(s,x) for s,x in zip(sets,tails) if x]
    for padding in (10,100,1000,10000,100000):
        cert = dict(n=n, lagGroups=groups, diag=[d+padding for d in diagonal], scale=DENOMINATOR,
                    sets=[s for s,_ in nonzero],setCosts=[x for _,x in nonzero],fitStatus=fit['status'])
        try:
            return cert,check_lower(cert)
        except ValueError:
            continue
    raise ValueError('could not verify the rounded lower proposal')


def feasible_upper(n):
    import numpy as np
    from scipy.optimize import minimize

    low,_ = zip(*box(n))
    width = 4*n
    b = np.array([float(x) for x in low])
    shifts = np.array([(np.arange(width)+k)%width for k in range(width)])
    reverse = np.array([(np.arange(width)-k)%width for k in range(width)])
    rng = np.random.default_rng(700+n)

    def overlaps(p):
        return ((b-p)[shifts]@p)/n

    def gradient(p):
        return ((b-p)[shifts]-p[reverse])/n

    def constraints(x):
        return x[-1]-overlaps(x[:-1])

    unit = np.r_[np.zeros(width),1.0]
    conditions = [{'type':'eq','fun':lambda x: x[:-1].sum()-n, 'jac':lambda x: np.r_[np.ones(width),0.]},
                  {'type':'ineq','fun':constraints,'jac':lambda x: np.c_[-gradient(x[:-1]),np.ones(width)]}]
    bints = [floor(x*DENOMINATOR) for x in low]
    best = None
    for start in range(7):
        p = b*n/b.sum()
        if start:
            perturbation = rng.random(width)*b
            p = .8*perturbation+.2*p
            # Restore exact sum before the local method, within the box.
            if p.sum() > n:
                p *= n/p.sum()
            else:
                p += (b-p)*(n-p.sum())/(b.sum()-p.sum())
        fit = minimize(lambda x:x[-1],np.r_[p,max(overlaps(p))],jac=lambda x:unit,
                       method='SLSQP',constraints=conditions,bounds=[(0,x) for x in b]+[(0,1)],
                       options={'maxiter':160,'ftol':1e-11})
        raw = [max(0,min(bound,floor(float(v)*DENOMINATOR))) for v,bound in zip(fit.x[:-1],bints)]
        difference = n*DENOMINATOR-sum(raw)
        for j in range(width):
            addition = min(difference,bints[j]-raw[j]) if difference >= 0 else max(difference,-raw[j])
            raw[j] += addition
            difference -= addition
        require(difference == 0, 'could not rationalize upper candidate')
        candidate = dict(scale=DENOMINATOR,p=raw,fitSuccess=bool(fit.success),start=start)
        height = check_upper(candidate,n)
        if best is None or height < best[1]:
            best = candidate,height
    return best


def report(entry):
    n = entry['n']
    lower = [check_lower(c) for c in entry['lowerCertificates']]
    upper = check_upper(entry['upperCandidate'],n)
    low,high = zip(*box(n))
    leakage = ((2*n-sum(high[:2*n]))/n,(2*n-sum(low[:2*n]))/n)
    require(max(lower) <= upper, 'independent feasible upper below global lower')
    return dict(n=n,globalLowerBasic=float(lower[0]),globalLowerAggregated=float(lower[-1]),
                feasibleUpper=float(upper),delta=[float(x) for x in leakage],
                exactLower=[str(x) for x in lower],exactUpper=str(upper),exactDelta=[str(x) for x in leakage])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--generate', action='store_true')
    parser.add_argument('--max-order', type=int, default=8)
    parser.add_argument('--output', type=Path, default=HERE/'certificates.json')
    opts = parser.parse_args()
    if opts.generate:
        records = []
        for n in range(2,opts.max_order+1):
            basic,_ = fit_lower(n,False)
            aggregate,_ = fit_lower(n,True)
            upper,_ = feasible_upper(n)
            record = dict(n=n,lowerCertificates=[basic,aggregate],upperCandidate=upper)
            records.append(record)
            print(json.dumps(report(record),separators=(',',':')),flush=True)
        opts.output.write_text(json.dumps(records,indent=2)+'\n',encoding='utf-8')
    else:
        entries = json.loads(opts.output.read_bytes())
        for record in entries:
            print(json.dumps(report(record),separators=(',',':')),flush=True)


if __name__ == '__main__':
    main()
