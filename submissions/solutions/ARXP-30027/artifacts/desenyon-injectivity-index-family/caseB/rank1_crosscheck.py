"""Cross-checks for rank1_auto.py (usage: rank1_crosscheck.py D trials):
(1) s_b = y^T A1^b e_0 equals the series of f = N/chit, N = trunc_D(chit * f) has degree <= D (any y);
(2) general span shift: (comp(c) + tau e_0 y^T, e_0 y^T) has the same index as (comp(c'), e_0 y'^T) with
    chit' = chit - tau N and y' = (s'_0, ..., s'_{D-1}) the first coefficients of N/chit'  (case-B y, any m >= 3);
(3) random normal case-B instances (y supported on positions km - 1): index (mod-p rank; certifies i <= n for
    integer instances) never exceeds D^2 - D + 1."""
import random, sys
from fractions import Fraction as Fr
D = int(sys.argv[1]); TR = int(sys.argv[2]); P = 1000003
def comp(c):
    A = [[0] * D for _ in range(D)]
    for a in range(D - 1): A[a + 1][a] = 1
    for k in range(D): A[k][D - 1] = -c[k]
    return A
def mv(A, v): return [sum(A[i][j] * v[j] for j in range(D)) for i in range(D)]
def mm(A, B): return [[sum(A[i][k] * B[k][j] for k in range(D)) % P for j in range(D)] for i in range(D)]
def svec(c, y, L):
    A = comp(c); u = [1] + [0] * (D - 1); out = []
    for _ in range(L): out.append(sum(a * b for a, b in zip(y, u))); u = mv(A, u)
    return out
def chit_of(c): return [1] + [c[D - k] for k in range(1, D + 1)]
def series_div(N, ch, L):
    inv = [Fr(0)] * L; inv[0] = Fr(1)
    for k in range(1, L): inv[k] = -sum(ch[i] * inv[k - i] for i in range(1, min(k, D) + 1))
    return [sum(N[i] * inv[g - i] for i in range(min(g, len(N) - 1) + 1)) for g in range(L)]
def rank_mod(vecs):
    basis = []
    for v in vecs:
        v = [int(x) % P if not isinstance(x, Fr) else x.numerator * pow(x.denominator, P - 2, P) % P for x in v]
        for b, pc in basis:
            if v[pc]: f = v[pc]; v = [(x - f * y) % P for x, y in zip(v, b)]
        pc = next((i for i, x in enumerate(v) if x), None)
        if pc is None: continue
        inv = pow(v[pc], P - 2, P); basis.append(([x * inv % P for x in v], pc))
    return [b for b, _ in basis]
def index(As, nmax):
    S = rank_mod([sum(A, []) for A in As])
    for n in range(1, nmax + 1):
        if len(S) == D * D: return n
        S = rank_mod([sum(mm([b[i * D:(i + 1) * D] for i in range(D)], [[int(x) % P if not isinstance(x, Fr) else x.numerator * pow(x.denominator, P - 2, P) % P for x in row] for row in A]), []) for b in S for A in As])
    return None
def caseB_y(m, rng):
    y = [0] * D
    for k in range(1, D // m + 1): y[k * m - 1] = rng.randint(-2, 2)
    y[m - 1] = rng.choice([-2, -1, 1, 2])
    return y
rng = random.Random(11); bad1 = bad2 = 0; mx = {}
for _ in range(TR):
    m = rng.randint(3, D); c = [rng.randint(-2, 2) for _ in range(D)]; y = caseB_y(m, rng); tau = rng.randint(-2, 2)
    s = svec(c, y, 3 * D); ch = chit_of(c)
    f = [0] + s                                  # coefficient of z^g is s_{g-1}
    N = [sum(ch[i] * f[g - i] for i in range(min(g, D) + 1)) for g in range(D + 1)]
    if series_div(N, ch, 3 * D)[:3 * D] != [Fr(x) for x in f[:3 * D]]: bad1 += 1
    ch2 = [ch[i] - tau * N[i] for i in range(D + 1)]
    c2 = [ch2[D - k] for k in range(D)]
    s2 = series_div(N, ch2, D + 1)[1:D + 1]
    A2 = [[y[j] if i == 0 else 0 for j in range(D)] for i in range(D)]
    B = [[comp(c)[i][j] + tau * A2[i][j] for j in range(D)] for i in range(D)]
    A2b = [[s2[j] if i == 0 else 0 for j in range(D)] for i in range(D)]
    i1 = index([B, A2], D * D + 3); i2 = index([comp(c2), A2b], D * D + 3)
    if i1 != i2: bad2 += 1; print("mismatch", m, c, y, tau, i1, i2)
    i0 = index([comp(c), A2], D * D + 3)
    if i0 is not None: mx[m] = max(mx.get(m, 0), i0)
print(f"D {D}: (1) series mismatches {bad1}; (2) general shift mismatches {bad2} / {TR}; (3) max index by m {dict(sorted(mx.items()))} (bound {D*D-D+1})")
