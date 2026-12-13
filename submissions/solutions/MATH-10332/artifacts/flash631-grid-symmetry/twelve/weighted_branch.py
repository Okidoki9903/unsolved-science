"""Certify the original unrestricted lower bound and localize possible improvements."""

from argparse import ArgumentParser
from fractions import Fraction as F
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path

from fit import replay

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent/'small'/'weighted-bounded-6.json'
N, L, UNIT = 6, 12, 10**12


def require(ok, message):
    if not ok:
        raise ValueError(message)


def vectors(n):
    return [tuple(int(i==j) for j in range(n)) for i in range(n)]


EVEN_HALF = vectors(N-1)+[(-1,)*(N-1)]
ODD_HALF = vectors(N)
E = EVEN_HALF+EVEN_HALF[::-1]
Y = ODD_HALF+[tuple(-x for x in r) for r in ODD_HALF[::-1]]


def add_outer(g,a,b,weight):
    for i in range(len(a)):
        for j in range(len(a)):
            g[i][j] += weight*(a[i]*b[j]+a[j]*b[i])/2


def matrices(cert):
    w, t, B = (cert[k] for k in ('weights','penalties','B'))
    require(len(w)==L and len(t)==N and len(B)==N and all(len(row)==N for row in B),'dimensions')
    require(all(a>=0 for a in w+t) and sum(w)==1,'lag or box weight')
    bands = [2*sum(w[d] for d in range(1,L) if min(d,L-d)==h) for h in range(1,N+1)]
    margins = [cap-sum(abs(x) for x in row) for row,cap in zip(B,bands)]
    require(all(m>=0 for m in margins),'odd prefix price overspent')
    output = []
    for basis in (E,Y):
        size = len(basis[0])
        G = [[F(0)]*size for _ in range(size)]
        for a,value in zip(basis[:N],t):
            add_outer(G,a,a,value)
        for d,value in enumerate(w):
            for a,b in zip(basis,basis[d:]):
                add_outer(G,a,b,-value)
        output.append(G)
    for h,row in enumerate(B,1):
        add_outer(output[1],tuple(int(i<h) for i in range(N)),row,F(1))
    return output,margins


def eliminate(matrix,basis=None):
    a = [row.copy() for row in matrix]
    if basis is None:
        basis = [F(0)]*len(a)
    b = list(map(F,basis))
    for i in range(len(a)):
        require(a[i][i]>0,'nonpositive elimination pivot')
        for j in range(i+1,len(a)):
            ratio = a[j][i]/a[i][i]
            for k in range(i+1,len(a)):
                a[j][k] -= ratio*a[i][k]
            b[j] -= ratio*b[i]
    answer = [F(0)]*len(a)
    for j in range(len(a)-1,-1,-1):
        answer[j] = (b[j]-sum(a[j][i]*answer[i] for i in range(j+1,len(a))))/a[j][j]
    return answer


def sqrt_upper(x,scale=10**6):
    r = isqrt(x.numerator*scale**2//x.denominator)
    if F(r*r,scale**2)<x:
        r += 1
    return F(r,scale)


def verify(record,incumbent):
    cert = {k:([list(map(F,r)) for r in record[k]] if k=='B' else list(map(F,record[k])))
            for k in ('B','weights','penalties')}
    (G,H),margins = matrices(cert)
    eliminate(G)
    eliminate(H)
    lower = (L-sum(d*w for d,w in enumerate(cert['weights']))-sum(cert['penalties']))/(4*N)
    gap = 4*N*(incumbent-lower)
    require(gap>=0 and cert['penalties'][0]>0,'wrong gap or first penalty')
    partial = []
    for h,m in enumerate(margins,1):
        u = [int(i<h) for i in range(N)]
        a = sum(x*y for x,y in zip(u,eliminate(H,u)))
        value = sqrt_upper(gap*a)
        partial.append(min(value,gap/m) if m>0 else value)
    rim_mass = 1-gap/cert['penalties'][0]
    rim_square = rim_mass-partial[0]**2
    require(rim_square >= F(197,200)**2,'does not imply preliminary .985 radius')
    radius = F(493,500)
    require(radius**2+(1-radius)**2 < rim_mass,'does not imply refined .986 radius')
    partial[0] = min(partial[0],1-radius)
    odd = [partial[0]]+[min(F(1),u+v) for u,v in zip(partial,partial[1:])]
    for i,unit in enumerate(vectors(N)):
        odd[i] = min(odd[i],sqrt_upper(gap*eliminate(H,unit)[i]))
    return dict(exactLower=str(lower),lower=float(lower),upper=float(incumbent),
                gapTimes24=float(gap),prefixLimits=list(map(float,partial)),oddLimits=list(map(float,odd)),
                exactPrefixLimits=list(map(str,partial)),exactOddLimits=list(map(str,odd)),
                rimMagnitudeLower=str(radius),exactRimSumOfSquaresLower=str(rim_mass))


def generate(incumbent):
    raw = json.loads(SOURCE.read_bytes(),parse_float=F)
    scaled = [max(0,round(x*UNIT)) for x in raw['weights']]
    w = [F(x,sum(scaled)) for x in scaled]
    cap = [2*sum(w[d] for d in range(1,L) if min(d,L-d)==h) for h in range(1,N+1)]
    B = []
    for coefficients,value in zip(raw['B'],cap):
        row = [F(round(x*UNIT),UNIT) for x in coefficients]
        cost = sum(abs(x) for x in row)
        if cost>value:
            row = [x*value/cost for x in row]
        B.append(list(map(str,row)))
    for pad in (10,100,1000,10000):
        t = [F(max(0,round(x*UNIT))+pad,UNIT) for x in raw['penalties']]
        record = dict(sourceHash=sha256(SOURCE.read_bytes()).hexdigest(), B=B,weights=list(map(str,w)),
                      penalties=list(map(str,t)))
        try:
            verify(record,incumbent)
            return record
        except ValueError:
            continue
    raise ValueError('no exact rounded majorant found')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--generate',action='store_true')
    opt = parser.parse_args()
    fit = json.loads((HERE/'fits.jsonl').read_bytes().splitlines()[0])
    upper, _ = replay(fit['champions'][0]['profile'],fit['scale'])
    storage = HERE/'weighted-certificate.json'
    if opt.generate:
        result = generate(upper)
        storage.write_text(json.dumps(result,separators=(',',':'))+'\n',encoding='utf-8')
    else:
        result = json.loads(storage.read_bytes())
    print(json.dumps(verify(result,upper),separators=(',',':')))
