"""Audit the sine-window and the saved least Toeplitz leakage intervals."""

from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path

from flint import arb, ctx
from transfer_bounds import require

ctx.prec = 128
ctx.threads = 1
PI = arb.pi()
DATA = Path(__file__).resolve().parent.parent/'kernel'/'kernel_vectors.json'


def real(x):
    x = F(x)
    return arb(x.numerator)/x.denominator


def bins(n):
    return [(F(j,n),real(max(F(0),F(2*j-1,2*n))),real(min(F(2),F(2*j+1,2*n))))
            for j in range(2*n+1)]


def direct_staircase(k,intervals):
    if k == 0:
        return sum(real(j)*(hi-lo)/2 for j,lo,hi in intervals)
    return sum(real(j)*((k*PI*hi/2).sin()-(k*PI*lo/2).sin())/(k*PI) for j,lo,hi in intervals)


def off_diagonal(n,k):
    return 1/(n*k*PI*(k*PI/(4*n)).sin()) if k%2 else arb(0)


def sine_window(n):
    length = 2*n
    theta = PI/(length+1)
    vec = [((j+1)*theta).sin() for j in range(length)]
    norm = sum(v*v for v in vec)
    require(all(v > 0 for v in vec) and norm.overlaps(real(F(length+1,2))), 'sine normalization')
    autocorr = [sum(a*b for a,b in zip(vec,vec[k:]))/norm for k in range(length)]
    require(all(a>0 for a in autocorr) and autocorr[1].overlaps(theta.cos()), 'sine autocorrelation')
    require(((1-autocorr[1])/2).overlaps((theta/2).sin()**2), 'quadratic sine moment')
    intervals = bins(n)
    direct = direct_staircase(0,intervals)
    for k in range(1,length):
        entry = direct_staircase(k,intervals)
        require(entry.overlaps(-off_diagonal(n,k)), 'direct staircase Fourier entry')
        direct += 2*autocorr[k]*entry
    by_formula = 1-2*sum(autocorr[k]*off_diagonal(n,k) for k in range(1,length,2))
    mean_abs = 1-sum(8*autocorr[k]/(PI*k)**2 for k in range(1,length,2))
    analytic = (2+PI*(PI/2-1)/(length+1))/(length+1)
    require(direct.overlaps(by_formula), 'direct and closed sine leakage disagree')
    require(0 < by_formula and by_formula < mean_abs and mean_abs < analytic and analytic < real(F(1,n)),
            'sine-window inequality')
    return dict(n=n,delta=str(by_formula),expectedAbs=str(mean_abs),analyticUpper=str(analytic))


def least_interval(row):
    n = row['n']
    integer = row['half_vector']
    require(len(integer) == n and all(type(x) is int and x > 0 for x in integer), 'invalid positive test vector')
    v = integer+integer[::-1]
    weight = [off_diagonal(n,k) for k in range(2*n)]
    # Work with every row. The row-sum bound after positive diagonal
    # similarity supplies one side; Rayleigh's quotient supplies the other.
    products = [sum(weight[abs(i-j)]*v[j] for j in range(2*n)) for i in range(2*n)]
    maximum_ratio = max((p/x).upper() for p,x in zip(products,v))
    rayleigh = sum(x*p for x,p in zip(v,products))/sum(x*x for x in v)
    lo, hi = row['interval_1e12']
    require(hi-lo == 1, 'saved interval is not one unit wide')
    require(real(F(lo,10**12)) < 1-maximum_ratio and 1-rayleigh < real(F(hi,10**12)),
            f'failed saved interval for n={n}')
    return n


if __name__ == '__main__':
    sine = [sine_window(n) for n in (1,2,3,4,5,6,7,8,16,34)]
    orders = [least_interval(row) for row in json.loads(DATA.read_bytes())]
    print(json.dumps(dict(sine=sine, checkedSavedOptima=orders, widths='1e-12',
                          kernelVectorHash=sha256(DATA.read_bytes()).hexdigest()),separators=(',',':')))
