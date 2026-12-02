"""Wilf partitions as rook placements: a Wilf partition of n is a finite set S of pairs (p, m) (part p with
multiplicity m), all p distinct and all m distinct, with sum p*m = n. R_k(n) = number with exactly k blocks.
Prints f(n) = sum_k R_k(n), checks f nondecreasing, and lists where each R_k decreases. Standard library only."""
import sys
from functools import lru_cache
N = int(sys.argv[1]) if len(sys.argv) > 1 else 60
@lru_cache(maxsize=None)
def R(n, k, minp, used):
    # number of ways to pick k more blocks with parts >= minp, multiplicities not in `used` (bitmask), weight n
    if k == 0: return 1 if n == 0 else 0
    tot = 0
    p = minp
    while p * 1 <= n:
        m = 1
        while p * m <= n:
            if not (used >> m) & 1:
                tot += R(n - p * m, k - 1, p + 1, used | (1 << m))
            m += 1
        p += 1
    return tot
f = []; Rk = {}
for n in range(N + 1):
    row = []
    k = 0
    while True:
        r = R(n, k, 1, 0)
        if k > 0 and r == 0 and k * (k + 1) * (k + 1) > 6 * n + 6: break
        row.append(r); k += 1
    Rk[n] = row; f.append(sum(row))
print('f(n), n=0..%d:' % N, f)
print('f nondecreasing for n <= %d:' % N, all(f[n] <= f[n + 1] for n in range(1, N)))
for k in range(1, 6):
    dec = [n for n in range(1, N) if (Rk[n][k] if k < len(Rk[n]) else 0) > (Rk[n + 1][k] if k < len(Rk[n + 1]) else 0)]
    print('k=%d blocks: R_k(n) > R_k(n+1) at %d values of n <= %d, e.g. n = %s' % (k, len(dec), N, dec[:8]))
