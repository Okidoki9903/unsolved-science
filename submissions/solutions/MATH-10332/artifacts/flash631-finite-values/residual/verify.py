"""Verify a finite upper word, rational duals, integer square factors and search inputs."""

from fractions import Fraction
from collections import Counter
import json
from math import ceil, floor, lcm
from pathlib import Path
import sys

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


def verify(cert,N):
    L=2*N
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
    blocks = [[[product(x,y) for y in basis] for x in basis] for basis in (even,odd)]
    return blocks, scale, diag[0]+2*sum(diag[1:])


def check_all(folder,N,CAP):
    L=2*N
    word = json.loads((folder / "upper.json").read_bytes())["word"]
    require(len(word)==L and set(word)=={"0","1"} and word.count("1")==N, "invalid word")
    counts = Counter(i-j for i,a in enumerate(word) if a=="1"
                     for j,b in enumerate(word) if b=="0")
    require(sum(counts.values())==N*N and max(counts.values())==CAP+1, "invalid upper bound")
    print(f"Upper bound checked on all {N*N:,} ordered pairs.")

    certs = json.loads((folder / "coefficients.json").read_bytes())
    intervals = [list(map(Fraction,c["interval"])) for c in certs]
    require(intervals and intervals[0][0]==0 and intervals[-1][1]==1
            and all(a[1]==b[0] for a,b in zip(intervals,intervals[1:])), "moment coverage")
    expected_rows=set()
    for j,cert in enumerate(certs):
        blocks,scale,bound4 = verify(cert,N)
        W = cert["weights"]
        slack = 4*sum(w*min(CAP,L-1-i//2) for i,w in enumerate(W))-bound4
        lower = Fraction(bound4,4*sum(W))
        print("Interval",intervals[j],"weighted lower bound",lower)
        if slack<0:
            for block in blocks:
                positive_definite(block)
            continue
        name=f"row-{j}.json"
        expected_rows.add(name)
        inputs=json.loads((folder/name).read_bytes())
        require(slack>0, "expected positive search budget")
        Q, factor_scale = 2**24, 2**33
        charge = lambda weight: 4*Q*weight//slack
        pos = [charge(sum(W[2*(d-1)] for d in {i,L-i})) for i in range(1,N+1)]
        neg = [charge(sum(W[2*(d-1)+1] for d in {i,L-i})) for i in range(1,N+1)]
        lag = [charge(W[i]+W[i+1]) for i in range(0,len(W),2)]
        derived = dict(n=N,cap=CAP,Q=Q,qshift=42,pos=pos,neg=neg,lag=lag,
                       moment=floor(N*N*intervals[j][1]))
        require(all(inputs.get(k)==v for k,v in derived.items()), "enumerator inputs")
        require(inputs.get("momentMin",0)==ceil(N*N*intervals[j][0]), "invalid lower moment cutoff")
        require(2**derived["qshift"]*Q==factor_scale**2, "inconsistent square scaling")
        for block,key in zip(blocks,("e","o")):
            T = inputs[key]
            m = len(block)
            require(len(T)==m and all(len(r)==m for r in T), "factor dimensions")
            require(all(type(T[i][j]) is int and (j<=i or T[i][j]==0)
                        for i in range(m) for j in range(m)), "factor triangularity")
            # Search sums and its squared charges must fit Int64 after the indicated shift.
            for row in T:
                largest = sum(map(abs,row))
                require(largest<2**63 and (largest**2>>derived["qshift"])<2**60,
                        "factor exceeds search integer range")
            residual = [[factor_scale**2*block[i][j]-scale*slack*
                         sum(T[k][i]*T[k][j] for k in range(max(i,j),m))
                         for j in range(m)] for i in range(m)]
            positive_definite(residual)
        print("Both triangular residual bounds and the integer search inputs verified.")
    require(expected_rows=={p.name for p in folder.glob("row-*.json")}, "search-row inventory")


def endpoint_census(row, depth):
    # Direct dot products provide an independent check on the incremental C# updates.
    Q,shift=row["Q"],row["qshift"]
    e,o=row["e"],row["o"]
    states=[((),(),0,o[0][0]**2>>shift)]
    counts=[]
    for i in range(depth):
        next_states=[]
        for E,Y,p,spent in states:
            for v,z in ((1,0),(-1,0),(0,1),(0,-1)):
                if v==-1 and not any(E):
                    continue
                E1,Y1=E+(v,),Y+(z,)
                p1=p+z
                even=sum(a*b for a,b in zip(e[i],E1))
                odd=sum(a*b for a,b in zip(o[i+1],(1,)+Y1))
                cost=(spent+(even**2>>shift)+(odd**2>>shift)
                      +abs(p1)*(row["pos"] if p1>=0 else row["neg"])[i])
                if cost<=Q:
                    next_states.append((E1,Y1,p1,cost))
        states=next_states
        counts.append(len(states))
        if row["n"]==63 and i==8:
            require(len(states)==1 and states[0][:2]==((1,)*9,(0,)*9), "nine fixed pairs")
    return counts


if __name__=="__main__":
    n=int(sys.argv[1])
    cap={34:13,63:24}[n]
    folder=HERE/f"order{n}"
    check_all(folder,n,cap)
    if n==63:
        row=json.loads((folder/"row-0.json").read_bytes())
        counts=endpoint_census(row,16)
        require(counts[-1]==53,"unexpected prefix count")
        print("Direct endpoint-prefix census at depths 1 through 16:",counts)
