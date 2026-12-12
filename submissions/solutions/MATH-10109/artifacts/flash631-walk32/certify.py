"""Exact one-sided scores on a ternary cap-set construction."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import isqrt

ROWS = (209,57,85,177,29,109,205,229,233,173,99,139,39,120,75,135,
        180,216,116,236,226,18,156,198,170,46,78)
N = 32
DIM = 36*N - 8
S = 10**16
AUX = F(22296,10000)
T = F(1000001,1000000)
B = {144:328092514121, 182:328035264355, 183:328032524173,
     252:327984670844, 641:327904358794}


def require(value):
    if not value:
        raise AssertionError("certificate check failed")


def prices(seed, data):
    s,v,p,q = (F(k,10**14) for k in data)
    require(seed > 1 and min(s,v,p,q) > 0)
    beta = F(seed)/3
    eta = F(313436531305,10**12)

    def lower(b, mass, h):
        require(h > 0 and h*(h-beta*eta*mass) < beta**2*eta*F(B[b],10**12))

    D = 12 + 44*s
    lower(252, F(251,22), s**251)
    lower(641, 640/D, v**640)
    M = 48 + 2*D*v
    x, y = (4+4*seed)/M, F(1,16)
    U = beta*eta*(3*x+180*y)
    R = beta*F(B[183],10**12)/U
    lower(144, 137*x+6*y, p**137*q**6)
    lower(182, 3*R+178*y, p**9*q**718/U**3)
    return M*p, 128*q


def bit(r,j):
    return (r >> j) & 1


def src(r):
    return bit(r,0)


def dst(r):
    return 1-bit(r,1)


def score(r):
    return 1-src(r)-int(r.bit_count() != 4)


def threshold(r):
    if src(r) != dst(r):
        return 2*src(r)-1
    return int(r.bit_count() != 4)


def check_rows():
    require(all(0 <= r < 256 for r in ROWS))
    require(len({r >> 2 for r in ROWS}) == len(ROWS) == 27)
    counts = Counter()
    for triple in combinations_with_replacement(ROWS,3):
        if len(set(triple)) == 1:
            continue
        witnesses = [j for j in range(8) if sum(bit(r,j) for r in triple) == 2]
        require(witnesses)
        if max(witnesses) >= 2:
            continue
        s = sum(map(src,triple))
        if s != sum(map(dst,triple)) or s not in (1,2):
            continue
        counts[s] += 1
        require(236 not in triple)
        if s == 2:
            g = sum(map(score,triple))
            require(g <= 0 and g < sum(map(threshold,triple)))
    require(counts == {1:30,2:30})


def transitions(t,X,Y,up):
    # A class of rows with the same transition may share a rounded weight.
    tab = defaultdict(F)
    for r in ROWS:
        w = F(1)
        for j in range(2,8):
            if (t,j) in ((0,4),(16,5)):
                continue
            if j == 4:
                w *= (2-bit(r,j))/AUX
            else:
                w *= (X if bit(r,j) else 64+Y)/AUX**7
        label = 1-bit(r,4) if t == 0 else bit(r,5) if t == 16 else -1
        gain = score(r) - (threshold(r) if t == 0 else 0)
        tab[src(r),dst(r),label,gain,r==236] += w
    out = [[],[]]
    for (i,j,c,g,block),v in tab.items():
        k = -((-v*S)//1) if up else (v*S)//1
        out[i].append((j,c,g,block,k))
    return out


def matrix(X,Y,up):
    table = {t:transitions(t,X,Y,up) for t in (0,1,16)}
    cur = {(i,i,-1,-1,0,0):1 for i in (0,1)}
    for t in range(N):
        nxt = defaultdict(int)
        for (start,i,a,b,u,v),w in cur.items():
            for j,c,g,block,k in table.get(t,table[1])[i]:
                U,V = (-1,0) if block or u < 0 else (u+1-i,v+g)
                key = (start,j,c if t==0 else a,c if t==16 else b,U,V)
                nxt[key] += w*k
        cur = nxt
    M = [0]*4
    for (start,end,a,b,u,v),w in cur.items():
        if start == end and (u < 0 or (u <= 21 and v >= 0)):
            M[2*a+b] += w
    return M


def round_check(seed, data, goal):
    X,Y = prices(seed,data)
    a,b,c,d = matrix(X,Y,False)
    require(min(a,b,c,d) > 0)
    J = (a+d+isqrt((a-d)**2 + 4*b*c))//2
    require(J > max(a,d) and (J-a)*(J-d) <= b*c)
    for i,j in ((-718,9),(6,-137)):
        e,f,g,h = matrix(X*T**i,Y*T**j,True)
        require(J > max(e,h) and (J-e)*(J-h) > f*g)
    ratio = goal/AUX
    require(J*ratio.denominator**DIM > S**N*ratio.numerator**DIM)
    print("Seed",seed,"target",goal,"scaled radius floor",J*10**18//S**N)
    return J

# Each row gives the next strict lower bound and the four price witnesses
# s, v, p, q for the previous bound, multiplied by 10^14.
ROUNDS = (
    ("2.2292", (100349905862159,100136922663506,100569128039271,100481409256865)),
    ("2.229656", (100393291823449,100153847397321,100697308231111,100541175579505)),
    ("2.22965686", (100393373632724,100153879306662,100697551946095,100541288324612)),
    ("2.22965686416", (100393373786998,100153879366836,100697552405693,100541288537224)),
)


if __name__ == "__main__":
    check_rows()
    z = F(2)
    for target,witness in ROUNDS:
        new = F(target)
        require(new > z)
        round_check(z,witness,new)
        z = new
    print("PASS  Growth constant strictly above",target)
