"""Rational certificate for an isolated strict local minimum on 12 cells."""

from argparse import ArgumentParser
from copy import deepcopy
from fractions import Fraction as F
from itertools import combinations
import json
from math import ceil, floor
from pathlib import Path
from random import Random

from stationary import (ACTIVE, FACE, FULL, G, SIGNED, actual_heights, affine_gradient, dot,
                        full_kkt, full_point, hessian, jacobian, quadratic, restricted, spin_forms, system)

HERE = Path(__file__).resolve().parent
PRIOR = HERE/'prior-upper.json'
DIM = 12


def require(value, message):
    if not value:
        raise ValueError(message)


class I:
    """Closed rational interval."""
    def __init__(self,x,hi=None):
        if isinstance(x,I):
            self.lo,self.hi = x.lo,x.hi
        else:
            self.lo = F(x)
            self.hi = F(x if hi is None else hi)

    def __add__(self,x):
        y = I(x)
        return I(self.lo+y.lo,self.hi+y.hi)
    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi,-self.lo)

    def __sub__(self,x):
        return self+-I(x)

    def __rsub__(self,x):
        return I(x)+-self

    def __mul__(self,x):
        y = I(x)
        values = [a*b for a in (self.lo,self.hi) for b in (y.lo,y.hi)]
        return I(min(values),max(values))
    __rmul__ = __mul__

    def __truediv__(self,x):
        y = I(x)
        require(y.lo>0 or y.hi<0,'interval division by zero')
        return self*I(1/y.hi,1/y.lo)


def literal_lags(p):
    require(len(p)==12 and sum(p)==6 and all(0<=v<=1 for v in p),'infeasible rational profile')
    return {d:sum(a*(1-b) for i,a in enumerate(p) for j,b in enumerate(p) if j-i==d)/6
            for d in range(-11,12)}


def witness_score(p):
    lag = literal_lags(p)
    peak = max(lag.values())
    return peak,[k for k,v in lag.items() if v==peak]


def orbit_check(p):
    word = tuple(p)
    reflected = word[::-1]
    complement = tuple(1-x for x in word)
    variants = (word,reflected,complement,complement[::-1])
    require(len(set(variants))==4,'unexpected witness orbit size')
    base = literal_lags(word)
    for transform,reverse in zip(variants,(False,True,True,False)):
        require(literal_lags(transform)=={d:base[-d if reverse else d] for d in base},'orbit changes a lag')
    return len(variants)


def solve(matrix,right,interval=False):
    cast = I if interval else F
    a = [list(map(cast,row))+[cast(x)] for row,x in zip(matrix,right)]
    n = len(a)
    volume = 1
    for k in range(n):
        if interval:
            choices = [j for j in range(k,n) if a[j][k].lo>0 or a[j][k].hi<0]
            require(choices,'cannot certify a tangent pivot')
            i = choices[0]
        else:
            i = max(range(k,n),key=lambda j:abs(a[j][k]))
            require(a[i][k]!=0,'singular rational matrix')
        if i!=k:
            a[i],a[k] = a[k],a[i]
            volume *= -1
        pivot = a[k][k]
        volume *= pivot
        a[k] = [v/pivot for v in a[k]]
        for j in range(n):
            if j==k:
                continue
            factor = a[j][k]
            a[j] = [v-factor*w for v,w in zip(a[j],a[k])]
    return [row[-1] for row in a],volume


def contraction(center,radius):
    j = jacobian(center)
    unit = [[int(i==a) for i in range(DIM)] for a in range(DIM)]
    inv = list(zip(*(solve(j,col)[0] for col in unit)))
    require([[dot(row,col) for col in zip(*j)] for row in inv]==unit,'bad exact inverse')
    j0 = jacobian([0]*DIM)
    # The Jacobian of the displayed quadratic system is affine in its variables.
    slopes = [jacobian(v) for v in unit]
    row_variation = [sum(abs(jk[a][b]-j0[a][b]) for jk in slopes for b in range(DIM)) for a in range(DIM)]
    contraction_bound = radius*max(dot(list(map(abs,row)),row_variation) for row in inv)
    offset = max(abs(dot(row,system(center))) for row in inv)
    require(contraction_bound < 1 and offset+radius*contraction_bound < radius,'root not enclosed by contraction')
    return contraction_bound,offset/radius


def tangent(x):
    g = [affine_gradient(row,x) for row in G]
    return [[a-b for a,b in zip(row,g[0])] for row in g[1:]]


def reduced(center,root):
    def restrict(A,indices):
        return [[row[i] for i in indices] for row in A]

    approx = tangent(center[:6])
    selected = []
    for piv in combinations(range(6),4):
        try:
            _, d = solve(restrict(approx,piv),[0]*4)
        except ValueError:
            continue
        selected.append((abs(d),piv))
    require(selected,'active differences have rank below four')
    _,piv = max(selected)
    free = [i for i in range(6) if i not in piv]
    A = tangent(root[:6])
    V = []
    for f in free:
        s,_ = solve(restrict(A,piv),[-row[f] for row in A],interval=True)
        v = [I(0) for _ in range(6)]
        v[f] = I(1)
        for j,w in zip(piv,s):
            v[j] = w
        V.append(v)
    H = hessian(root[7:])

    def form(u,v):
        return dot(u,[dot(row,v) for row in H])
    a,b,c = form(V[0],V[0]),form(V[0],V[1]),form(V[1],V[1])
    det = a*c-b*b
    require(a.lo>0 and det.lo>0,'reduced Hessian is not certified positive')
    return piv,free,a.lo,det.lo


def lifted_stationarity():
    for d in range(1,5):
        c,b,H = FULL[d]
        cn,bn,Hn = FULL[-d]
        require(c==cn and H==Hn and [u-v for u,v in zip(b,bn)]==[0]*5+[4]*d+[0]*(6-d),
                'wrong sign-prefix gradient identity')
        require(restricted(d)==restricted(-d),'opposite active shifts differ on face')
    # Check the rational lifting formulas away from stationary points. The
    # coefficient identity above supplies the symbolic cancellation.
    for s in range(6):
        z = [F((j+3*s)%11-5,17) for j in range(DIM)]
        sign,rims = full_kkt(z)
        full = full_gradient(full_point(z[:6]),sign,rims)
        require([full[j] for j in FACE]==system(z)[5:11] and
                all(v==0 for j,v in enumerate(full[:-1]) if j not in FACE) and
                full[-1]==-system(z)[-1],
                'full KKT lift fails')


def full_gradient(x,signed,rims):
    values = [dot(list(signed.values()),r) for r in zip(*(affine_gradient(FULL[d],x) for d in signed))]
    values[0] -= sum(rims)
    values[5] -= rims[0]-rims[1]
    return values+[1-sum(signed.values())]


def grid_decimal(value,digits,upper=False):
    scale = 10**digits
    n = (ceil if upper else floor)(value*scale)
    a,b = divmod(n,scale)
    return f'{a}.{b:0{digits}d}'


def verify(record):
    require(len(record['center'])==DIM and all(type(q) is int for q in record['center']) and
            type(record['scale']) is int and record['scale']>0 and
            type(record['radiusDenominator']) is int and record['radiusDenominator']>0,'invalid root description')
    center = [F(v,record['scale']) for v in record['center']]
    radius = F(1,record['radiusDenominator'])
    rho,fraction = contraction(center,radius)
    enclosure = [I(v-radius,v+radius) for v in center]
    require(enclosure[4].hi<0,'wrong orientation for the odd branch')
    x = full_point(enclosure[:6])
    require(all(sum(row)==0 for row in zip(*spin_forms())),'the spin forms do not preserve balance')
    heights = actual_heights(x)
    require(all(a.lo>0 and a.hi<1 for a in heights[1:-1]),'interior height bounds')
    require(all(a.lo==a.hi==0 for a in (heights[0],heights[-1])),'the lifted rims do not vanish')
    inactive = [enclosure[6].lo-quadratic(FULL[d],x).hi for d in range(-11,12) if d not in SIGNED]
    require(min(inactive)>0,'inactive lag separation')
    lifted_stationarity()
    weights,rims = full_kkt(enclosure)
    require(min(a.lo for a in weights.values())>0 and min(a.lo for a in rims)>0,'nonpositive KKT multiplier')
    active = [quadratic(FULL[d],x)-enclosure[6] for d in SIGNED]
    stationarity = full_gradient(x,weights,rims)
    require(all(v.lo<=0<=v.hi for v in active+stationarity),'an exact residual escapes zero')
    primal_resid = max(max(abs(v.lo),abs(v.hi)) for v in active)
    residual = max(max(abs(v.lo),abs(v.hi)) for v in stationarity)
    # Increasing e0 raises both active lower-box heights. Raising t by 32
    # makes all active signed-lag inequalities strictly decrease as well.
    mfcq_slack = min(F(1),*(32-affine_gradient(FULL[d],x)[0].hi for d in SIGNED))
    require(mfcq_slack>0,'constraint qualification direction failed')
    piv,free,first,det = reduced(center,enclosure)

    archived = json.loads(PRIOR.read_bytes())
    original,_ = witness_score([F(a,archived['denominator']) for a in archived['heights']])
    scale = 10**15
    rounded = [F(round(v*scale),scale) for v in center[:6]]
    p = actual_heights(full_point(rounded))
    peak,lags = witness_score(p)
    orbit_size = orbit_check(p)
    require(peak<original,'rational witness does not improve the archived upper')
    max_den = 2*scale
    require(all((v*max_den).denominator==1 for v in p),'rational height denominator')
    return dict(rootInterval=[grid_decimal(enclosure[6].lo/24,32),grid_decimal(enclosure[6].hi/24,32,True)],
                radius=str(radius), contractionNormUpper=grid_decimal(rho,30,True),
                centerOffsetRadiusFractionUpper=grid_decimal(fraction,12,True),
                activeResidualUpper=grid_decimal(primal_resid,37,True),
                fullKKTResidualUpper=grid_decimal(residual,37,True),
                mfcqStrictDescentLower=grid_decimal(mfcq_slack,8),activeConstraintRank=10,
                minSignedMultiplierLower=grid_decimal(min(v.lo for v in weights.values()),8),
                minRimMultiplierLower=grid_decimal(min(v.lo for v in rims),8),
                scaledInactiveGapLower=grid_decimal(min(inactive),8),
                pivotCoordinates=piv,freeCoordinates=free,
                reducedHessianFirstPivotLower=grid_decimal(first,8),reducedHessianDetLower=grid_decimal(det,8),
                distinctOrbitSize=orbit_size,
                improvedRational=dict(denominator=max_den,heights=[int(v*max_den) for v in p],peak=str(peak),
                                      peakCeiling=grid_decimal(peak,18,True),exactMaximizers=lags,
                                      improvement=str(original-peak)))


def generate():
    import mpmath as mp

    mp.mp.dps = 95
    initial = [-.24269611,-.05642389,.10313086,.38281177,-.05975557,.14187908,
               9.17313936,.10002857,.3375288,.3637898,.18669499,.01195784]
    root = mp.findroot(lambda *z:system(z),initial,J=lambda *z:mp.matrix(jacobian(z)),tol=mp.mpf('1e-80'))
    scale = 10**43
    return dict(center=[int(mp.nint(v*scale)) for v in root],scale=scale,radiusDenominator=10**39)


def controls(record):
    rng = Random(12006)
    count = 0
    for _ in range(12):
        x = [F(rng.randrange(-2,3),11) for _ in range(11)]
        p = actual_heights(x)
        for d in FULL:
            literal = 4*sum(a*(1-b) for i,a in enumerate(p) for j,b in enumerate(p) if j-i==d)
            require(literal==quadratic(FULL[d],x),'literal signed lag mismatch')
            count += 1
    reduced_count = 0
    for s in range(6):
        z = [F((j+2*s)%7-3,13) for j in range(6)]
        u,v = z[4:]
        odd_changes = [v*v-2*u*v,2*u*v,u*u,F(0),-2*u]
        for d,expected in zip(ACTIVE,odd_changes):
            require(quadratic(FULL[d],full_point(z))-quadratic(FULL[d],full_point(z[:4]+[0,0]))==expected,
                    'equation on the even-odd branch differs')
            reduced_count += 1
    bad = deepcopy(record)
    bad['center'][0] += bad['scale']//100
    try:
        verify(bad)
    except ValueError:
        pass
    else:
        raise ValueError('corrupt center accepted')
    return dict(literalSignedLagChecks=count,activeBranchFormulaChecks=reduced_count,tamperedCentersRejected=1)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--generate',action='store_true')
    args = parser.parse_args()
    path = HERE/'branch-root.json'
    record = generate() if args.generate else json.loads(path.read_bytes())
    result = verify(record)
    if args.generate:
        path.write_text(json.dumps(record,separators=(',',':'))+'\n',encoding='utf-8')
    print(json.dumps(result|controls(record),separators=(',',':')))
