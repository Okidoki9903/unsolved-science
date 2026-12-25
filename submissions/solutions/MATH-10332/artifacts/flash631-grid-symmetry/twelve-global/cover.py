"""Unrestricted twelve-cell finite quadratic certificates with a rectangular cover."""

import argparse
import json
import os
import sys
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from time import monotonic

for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[var] = "1"

import numpy as np
from flint import fmpq_mat, fmpq, ctx

ctx.threads = 1
HERE = Path(__file__).resolve().parent
OTHER = HERE.parent / "twelve"
M = 1_000_000
UNIT = 10**12
D = 12
I = np.eye(D, dtype=np.int64)
T = I[0]
T2 = np.outer(T, T)
E = list(I[1:6]) + [-sum(I[1:6])]
Y = list(I[6:12])
P = [sum(Y[:h]) for h in range(1, 7)]
COORD = E + Y
PREFIX = [14000, 24554, 35556, 51003, 167896, 1731241]
ODD = [14000, 38554, 60109, 86559, 218898, M]
ROOT = [(986000, M)] + [(-M, M)] * 5 + [
    (0 if i == 4 else -a, a) for i, a in enumerate(ODD)
]
TRI = np.triu_indices(D)
MULT = np.where(TRI[0] == TRI[1], 1., 2.)


def prod(a, b):
    return np.outer(a, b) + np.outer(b, a)


def polynomials(box, extra_forms=()):
    """Each matrix pair (A,b) denotes z^T A z / b, using integers."""
    full_e = E + E[::-1]
    full_y = Y + [-v for v in Y[::-1]]
    bounds = list(zip(COORD, box)) + list(zip(P, [(-v, v) for v in PREFIX]))
    lags = []
    for d in range(7):
        base = 2 * (12 - d) * T2
        for seq in (full_e, full_y):
            for a, b in zip(seq, seq[d:]):
                base -= prod(a, b)
        if d == 0:
            lags.append((base, 2))
            continue
        prefix = P[d-1]
        for sign in (-1, 1):
            lags.append((base + sign * 2 * prod(prefix, T), 2))
        # If |v|<=1 then 2vS<=2|S|. Use selected affine forms v.
        for v, (lo, hi) in [bounds[6+i] for i in (4, 5)] + [bounds[12+d-1]]:
            for sign in (-1, 1):
                numerator = 2*M*v - (lo+hi)*T
                width = hi-lo
                lags.append((base*width + sign*2*prod(prefix, numerator), 2*width))

    forms = [M*T]
    for v, (lo, hi) in bounds:
        forms.extend([M*v-lo*T, hi*T-M*v])
    for e, y in zip(E, Y):
        for i in (-1, 1):
            for j in (-1, 1):
                forms.append(M*(T+i*e+j*y))
    for form in extra_forms:
        if len(form) != D or any(not isinstance(x,(int,np.integer)) for x in form):
            raise ValueError("a halfspace must have twelve homogeneous integer coefficients")
        # prod forms before normalization; keep each doubled entry in signed 64 bits.
        if max(abs(int(x)) for x in form) > 2_000_000_000:
            raise ValueError("integer halfspace coefficients exceed the product range")
        forms.append(np.asarray(form,dtype=np.int64))
    # The first prefix equals y0 and repeated forms do not change feasibility.
    unique = list(dict.fromkeys(tuple(map(int, u)) for u in forms))
    forms = [np.array(u, dtype=np.int64) for u in unique]
    rlt = [(prod(a, b), 2*M*M) for a, b in combinations(forms, 2)]
    return lags, rlt


def check_localization():
    sys.path.insert(0, str(OTHER))
    from weighted_branch import verify
    from fit import replay
    fit = json.loads((OTHER/"fits.jsonl").read_bytes().splitlines()[0])
    upper, _ = replay(fit["champions"][0]["profile"], fit["scale"])
    loc = verify(json.loads((OTHER/"weighted-certificate.json").read_bytes()), upper)
    assert F(loc["rimMagnitudeLower"]) >= F(ROOT[0][0], M)
    assert all(F(a) <= F(b, M) for a, b in zip(loc["exactOddLimits"], ODD))
    assert all(F(a) <= F(b, M) for a, b in zip(loc["exactPrefixLimits"], PREFIX))
    return upper


def fit(box, target, extra_forms=()):
    from cvxopt import matrix, solvers
    lags, rlt = polynomials(box, extra_forms)
    L = np.stack([a[TRI] * MULT / den for a, den in lags])
    R = np.stack([a[TRI] * MULT / den for a, den in rlt])
    scales = np.maximum(np.max(np.abs(R), axis=1), .0001)
    A = np.vstack([np.column_stack([L, -np.ones(len(L))]),
                   np.column_stack([-R/scales[:,None], np.zeros(len(R))])])
    count = len(TRI[0]) + 1
    Psd = np.zeros((D*D, count))
    for j, (a, b) in enumerate(zip(*TRI)):
        Psd[a+D*b,j] = Psd[b+D*a,j] = -1
    equality = np.zeros((1,count)); equality[0,0] = 1
    obj = np.zeros(count); obj[-1] = 1
    solvers.options.update(show_progress=False, maxiters=70, abstol=1e-8, reltol=1e-9, feastol=1e-8)
    out = solvers.sdp(matrix(obj), Gl=matrix(A), hl=matrix(0.,(len(A),1)),
                      Gs=[matrix(Psd)], hs=[matrix(0.,(D,D))],
                      A=matrix(equality), b=matrix([1.]))
    if out["x"] is None:
        return None, None, None
    x = np.asarray(out["x"]).ravel()
    z = np.asarray(out["zl"]).ravel()
    lam = z[:len(L)]; rho = z[len(L):]/scales
    sparse = lambda vals: [[i,round(float(t)*UNIT)] for i,t in enumerate(vals) if t>1e-10]
    cert = {"lag":sparse(lam), "rlt":sparse(rho)}
    gram = np.zeros((D,D)); gram[TRI] = x[:-1]; gram[(TRI[1],TRI[0])] = x[:-1]
    if x[-1] / 24 > float(target):
        for pad in (1, 30, 1000, 30000, 1000000):
            cert["pad"] = pad
            if check_leaf(lags, rlt, cert, target):
                return x[-1] / 24, cert, gram
    return x[-1] / 24, None, gram


def check_leaf(lags, rlt, cert, target):
    def fq(x):
        return fmpq(x.numerator,x.denominator)
    def collect(family, sparse, divisor, sign):
        assert divisor > 0 and len({i for i,v in sparse}) == len(sparse)
        for i,v in sparse:
            assert type(i) is int and 0<=i<len(family) and type(v) is int and v>0
            numerator, den = family[i]
            fac = fmpq(sign*v,divisor*den)
            for j,k in zip(*TRI):
                acc[int(j)][int(k)] += int(numerator[j,k])*fac
    acc = [[fmpq(0) for _ in range(D)] for _ in range(D)]
    weights = cert["lag"]
    collect(lags,weights,sum(v for i,v in weights),1)
    collect(rlt,cert["rlt"],UNIT,-1)
    pad = cert["pad"]
    assert type(pad) is int and pad>=0
    # Every free coordinate is in [-1,1], so the added term is nonpositive.
    acc[0][0] -= 24*fq(target) + fmpq((D-1)*pad,UNIT)
    for j in range(1,D):
        acc[j][j] += fmpq(pad,UNIT)
    for i in range(D):
        for j in range(i):
            acc[i][j]=acc[j][i]
    # All eigenvalues of the real symmetric Gram are real.
    return all(v>0 for v in (-fmpq_mat(acc)).charpoly().coeffs())


def split(box, gram):
    if gram is None:
        j=max(range(len(box)), key=lambda i:box[i][1]-box[i][0])
        return j, sum(box[j])//2
    vec=np.array(COORD)
    means=vec@gram[:,0]/gram[0,0]
    variances=np.diag(vec@gram@vec.T)/gram[0,0]-means**2
    j=max(range(len(box)),key=lambda i:min(variances[i],((box[i][1]-box[i][0])/M)**2/4))
    lo,hi=box[j]
    return j,max((3*lo+hi)//4,min(round(means[j]*M),(lo+3*hi)//4))


def children(box,j,mid):
    lo,hi=box[j]
    assert lo<mid<hi
    return [box[:j]+[(lo,mid)]+box[j+1:],box[:j]+[(mid,hi)]+box[j+1:]]


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("file",type=Path)
    ap.add_argument("--target",type=F,default=F(38218,100000))
    ap.add_argument("--nodes",type=int,default=0)
    ap.add_argument("--seconds",type=int,default=15)
    ap.add_argument("--resume",action="store_true")
    args=ap.parse_args()
    upper=check_localization()
    start=monotonic(); used=0
    if args.nodes:
        saved=json.loads(args.file.read_text()) if args.resume else {"target":str(args.target),"tree":{}}
        assert F(saved["target"])==args.target<=upper
        def grow(node, box, depth=0):
            nonlocal used
            if "cert" in node or used>=args.nodes or monotonic()-start>=args.seconds:
                return
            if "split" not in node:
                used+=1
                try:
                    score,cert,gram=fit(box,args.target)
                except (ValueError,ArithmeticError):
                    score,cert,gram=None,None,None
                node["proposal"]=score
                if cert:
                    node["cert"]=cert
                else:
                    node["split"]=list(split(box,gram)); node["children"]=[{},{}]
                print(used,depth,score,"C" if cert else node["split"],flush=True)
            if "split" in node:
                for c,b in zip(node["children"],children(box,*node["split"])):
                    grow(c,b,depth+1)
        grow(saved["tree"],ROOT)
        args.file.write_text(json.dumps(saved,separators=(",",":"))+"\n")
    else:
        saved=json.loads(args.file.read_text())
    target=F(saved["target"]); assert target<=upper
    def audit(node,box):
        if "cert" in node:
            assert check_leaf(*polynomials(box),node["cert"],target)
            return 1,0
        if "split" not in node:
            return 0,1
        assert len(node["children"])==2
        counts=[audit(c,b) for c,b in zip(node["children"],children(box,*node["split"]))]
        return tuple(map(sum,zip(*counts)))
    closed,open_=audit(saved["tree"],ROOT)
    print(json.dumps({"target":str(target),"closed":closed,"open":open_,"status":"PARTIAL" if open_ else "CERTIFIED","seconds":round(monotonic()-start,3)}))


if __name__=="__main__":
    main()
