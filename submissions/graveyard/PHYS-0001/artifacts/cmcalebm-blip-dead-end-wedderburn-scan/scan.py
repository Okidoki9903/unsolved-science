"""Exact scalar 2BGA scan for F2[C_q semidirect C_3]. Python 3.9+, no dependencies."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product


def binary_rank(rows):
    pivots = {}
    for x in rows:
        while x:
            p = x.bit_length()
            if p not in pivots:
                pivots[p] = x
                break
            x ^= pivots[p]
    return len(pivots)


def scan(q):
    h = next(u for u in range(2, q) if pow(u, 3, q) == 1)
    # An irreducible factor of Phi_q: Phi_q itself for 13 and 19.
    modulus = 0b100101 if q == 31 else (1 << q) - 1
    degree = modulus.bit_length() - 1

    @lru_cache(None)
    def mul(x, y):
        z = 0
        while y:
            if y & 1:
                z ^= x
            y >>= 1
            x <<= 1
            if x >> degree:
                x ^= modulus
        return z

    roots = [1]
    for _ in range(q):
        roots.append(mul(roots[-1], 2))
    assert roots[-1] == 1 and len(set(roots[:-1])) == q
    reps = sorted({min(j, j*h % q, j*h*h % q) for j in range(1, q)})
    group = list(product(range(q), range(3)))
    index = {g:i for i,g in enumerate(group)}

    def times(x, y):
        return ((x[0]+pow(h,x[1],q)*y[0]) % q, (x[1]+y[1]) % 3)

    def nullity(u, v, j):
        # rho(r) diagonal with entries zeta^(j h^i); rho(s)e_i=e_(i-1).
        m = [[int(i == k) for k in range(3)] for i in range(3)]
        for a,b in (u,v):
            for col in range(3):
                row = (col-b) % 3
                m[row][col] ^= roots[(j*pow(h,row,q)*a) % q]
        det = 0
        for x,y,z in permutations(range(3)):
            det ^= mul(m[0][x],mul(m[1][y],m[2][z]))
        if det:
            return 0
        for i,k in combinations(range(3),2):
            for a,b in combinations(range(3),2):
                if mul(m[i][a],m[k][b]) != mul(m[i][b],m[k][a]):
                    return 1
        return 2 if any(any(row) for row in m) else 3

    profiles = defaultdict(list)
    for u,v in combinations(group[1:],2):
        if times(u,v) == times(v,u):
            continue  # every proper subgroup has prime order or is trivial
        quotient = int({u[1],v[1]} == {1,2})
        profile = (quotient,quotient) + tuple(nullity(u,v,j) for j in reps)
        # Independent binary regular-action check for every support individually.
        columns = [sum(1 << index[times(w,g)] for w in ((0,0),u,v)) for g in group]
        assert len(group) - binary_rank(columns) == sum(profile[:2]) + 3*sum(profile[2:])
        profiles[profile].append((u,v))
    # Both nontrivial C3 characters included individually, trivial block always invertible.
    def kvalue(x,y):
        return 2*sum(a*b for a,b in zip(x,y))

    def binary_k(A,B):
        left, right = [], []
        for g in group:
            left.append(sum(1 << index[times(u,g)] for u in ((0,0),)+A))
            right.append(sum(1 << index[times(g,v)] for v in ((0,0),)+B))
        def transpose(cols):
            return [sum(((x>>i)&1)<<j for j,x in enumerate(cols)) for i in range(len(cols))]
        size = len(group)
        rx = binary_rank(a | b<<size for a,b in zip(transpose(left),transpose(right)))
        rz = binary_rank(b | a<<size for a,b in zip(left,right))
        return 2*size-rx-rz

    histogram = Counter()
    maxima = []
    for x,As in profiles.items():
        for y,Bs in profiles.items():
            k = kvalue(x,y)
            assert binary_k(As[0],Bs[0]) == k
            histogram[k] += len(As)*len(Bs)
            maxima.append((k,As[0],Bs[0]))
    assert sum(map(len,profiles.values())) == 4*q*(q-1)
    n = 6*q
    print(dict(q=q,h=h,n=n,supports=sum(map(len,profiles.values())),profiles=len(profiles),
               histogram=dict(sorted(histogram.items())),maximum_witness=max(maxima),
               passing=sum(count for k,count in histogram.items() if 20*k>=3*n)))
    return profiles

if __name__ == '__main__':
    for prime in (13,19,31):
        scan(prime)
