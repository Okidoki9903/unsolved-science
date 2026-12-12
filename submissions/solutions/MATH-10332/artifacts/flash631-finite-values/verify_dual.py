"""Verify finite quadratic bounds and reconstruct their integer path budgets."""

from fractions import Fraction
from collections import Counter
from argparse import ArgumentParser
import json
from math import ceil, floor, lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent


def require(ok, message):
    if not ok:
        raise ValueError(message)


def positive_definite(matrix):
    """Bareiss elimination checks the signs of all leading principal minors."""
    a = [row.copy() for row in matrix]
    previous = 1
    for k in range(len(a)):
        pivot = a[k][k]
        require(pivot > 0, f"nonpositive leading minor at {k+1}")
        for i in range(k+1,len(a)):
            for j in range(i,len(a)):
                val, rem = divmod(pivot*a[i][j] - a[k][i]*a[k][j],previous)
                require(rem == 0,"inexact Bareiss step")
                a[i][j] = val
        previous = pivot


def verify(cert, N):
    L = 2 * N
    weights, diag, multipliers = (cert[k] for k in ("weights","diagonal","multipliers"))
    lo, hi = map(Fraction,cert["interval"])
    require(len(weights) == 2*(L-1) and len(diag) == N+1 and len(multipliers) == 3,"dimensions")
    require(all(type(x) is int for x in weights+diag+multipliers),"noninteger coefficient")
    require(all(x >= 0 for x in weights+multipliers) and sum(weights)>0,"weight sign")
    require(0 <= lo < hi <= 1,"invalid moment interval")
    den = lcm(2*N*N,lo.denominator,hi.denominator)
    scale = 2*den**2
    matrix = [[0]*(L+1) for _ in range(L+1)]
    for distance in range(1,L):
        p, q = weights[2*distance-2:2*distance]
        both, signed = p+q, p-q
        matrix[0][0] += scale*(L-distance)*both
        for t in range(distance):
            matrix[0][L-t] += den**2*signed
            matrix[0][1+t] -= den**2*signed
        for i in range(1,L-distance+1):
            matrix[i][i+distance] -= den**2*both
    matrix[0][0] -= scale*diag[0]
    for i in range(L):
        matrix[i+1][i+1] -= scale*diag[1+min(i,L-1-i)]
    one = [den]+[0]*L
    H = [0]+[(2*i+1-L)*(den//(2*N*N)) for i in range(L)]
    A = H.copy()
    A[0] -= int(lo*den)
    B = [-x for x in H]
    B[0] += int(hi*den)
    for x,y,mult in zip((A,one,one),(B,A,B),multipliers):
        for i in range(L+1):
            for j in range(i,L+1):
                matrix[i][j] -= mult*(x[i]*y[j]+y[i]*x[j])
    for i in range(L+1):
        for j in range(i):
            matrix[i][j] = matrix[j][i]
    # These rational bases span all balanced vectors, including the constant coordinate.
    even = [{i+1:1,L-i:1,N:-1,N+1:-1} for i in range(N-1)]
    odd = [{0:1}]+[{i+1:1,L-i:-1} for i in range(N)]
    def product(u,v):
        return sum(a*b*matrix[i][j] for i,a in u.items() for j,b in v.items())
    require(all(product(x,y)==0 for x in even for y in odd),"off-block term")
    for basis in (even,odd):
        positive_definite([[product(x,y) for y in basis] for x in basis])
    # The checked quadratic inequality is 4 sum(weights*overlaps) >= bound4.
    return diag[0]+2*sum(diag[1:])


def enumeration_input(cert,bound4,N,CAP):
    L = 2 * N
    lo,hi = map(Fraction,cert["interval"])
    w = cert["weights"]
    def signed(j):
        return w[2*(abs(j)-1)+(j<0)]
    slack4 = 4*sum(signed(j)*min(CAP,L-abs(j)) for j in range(1-L,L) if j)-bound4
    if slack4 < 0:
        return None
    require(slack4 > 0,"zero slack requires direct equality treatment")
    scale=1024
    def cost(numerator):
        return 4*scale*numerator//slack4
    return dict(pos=[cost(sum(signed(j) for j in {d,L-d})) for d in range(1,N+1)],
                neg=[cost(sum(signed(-j) for j in {d,L-d})) for d in range(1,N+1)],
                lag_pos=[cost(signed(d)) for d in range(1,L)],
                lag_neg=[cost(signed(-d)) for d in range(1,L)],
                moment_min=ceil(N*N*lo),moment_max=floor(N*N*hi),scale=scale,leaf=0)


def check_all(certs, N, CAP):
    rows = []
    next_lo = Fraction(0)
    for cert in certs:
        lo,hi = map(Fraction,cert["interval"])
        require(lo==next_lo,"moment intervals must cover [0,1]")
        next_lo=hi
        bound4=verify(cert,N)
        row=enumeration_input(cert,bound4,N,CAP)
        lower=Fraction(bound4,4*sum(cert["weights"]))
        print(f"[{lo}, {hi}] lower bound {lower} (approximately {float(lower):.9f})")
        if row is not None:
            row["leaf"]=len(rows)
            rows.append(row)
    require(next_lo==1,"incomplete moment coverage")
    return rows


def check_directory(directory, N, CAP):
    require(N > 0 and 0 <= CAP < N, 'invalid order or cap')
    witness=json.loads((directory/"upper.json").read_text(encoding="utf-8"))
    word=witness["word"]
    require(len(word)==2*N and set(word)=={"0","1"} and word.count("1")==N,"invalid partition")
    counts=Counter(i-j for i,a in enumerate(word) if a=="1"
                   for j,b in enumerate(word) if b=="0")
    require(sum(counts.values())==N*N and max(counts.values())==CAP+1,"invalid upper bound")
    print(f"Upper bound {CAP+1} verified on all {N*N:,} ordered pairs.")
    certs=json.loads((directory/"coefficients.json").read_text(encoding="utf-8"))
    rows=check_all(certs,N,CAP)
    recorded=json.loads((directory/"paths.json").read_text(encoding="utf-8"))
    require(rows==recorded,"enumeration input does not match the certified bounds")
    print(f"Checked {len(certs)} rational certificates and {len(rows)} enumeration inputs.")


if __name__=="__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path, nargs='?', default=HERE)
    parser.add_argument('--order', type=int, default=42)
    parser.add_argument('--cap', type=int, default=16)
    opts = parser.parse_args()
    check_directory(opts.directory, opts.order, opts.cap)
