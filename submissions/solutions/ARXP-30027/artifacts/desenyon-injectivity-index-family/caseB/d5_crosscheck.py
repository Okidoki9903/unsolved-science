"""Cross-checks for d5_strata.py / d5_complete.py:
(1) the formula f = z^m q(z)/chit(z) (q = 1 + c_{D-1} z + ... + c_m z^{D-m}) against s_b = (A1^b e_0)_{m-1};
(2) the span-shift normal form: A1 + tau e_0 e_{m-1}^T has the same index as comp(c') with c'_{D-m} = c_{D-m} - tau,
    c'_{D-m-j} = c_{D-m-j} - tau c_{D-j} (j >= 1);
(3) random integer case-B instances (D = 5, m = 3, 4, 5, arbitrary c): index (mod-p rank, a lower bound for the
    rank over Q, so 'full at n' certifies i <= n for integer instances) never exceeds 21."""
import random
from fractions import Fraction as Fr
D = 5; P = 1000003
def comp(c):
    A = [[0] * D for _ in range(D)]
    for a in range(D - 1): A[a + 1][a] = 1
    for k in range(D): A[k][D - 1] = -c[k]
    return A
def mv(A, v): return [sum(A[i][j] * v[j] for j in range(D)) for i in range(D)]
def mm(A, B): return [[sum(A[i][k] * B[k][j] for k in range(D)) % P for j in range(D)] for i in range(D)]
def series_f(c, m, L):
    chit = [1] + [c[D - k] for k in range(1, D + 1)]
    q = [1] + [c[D - k] for k in range(1, D - m + 1)]
    num = [0] * m + q
    out = []
    inv = [Fr(0)] * L; inv[0] = Fr(1)
    for k in range(1, L): inv[k] = -sum(chit[i] * inv[k - i] for i in range(1, min(k, D) + 1))
    for g in range(L): out.append(sum(num[i] * inv[g - i] for i in range(min(g, len(num) - 1) + 1)))
    return out   # coefficient of z^g
def rank_mod(vecs):
    basis = []
    for v in vecs:
        v = [x % P for x in v]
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
        S = rank_mod([sum(mm([b[i * D:(i + 1) * D] for i in range(D)], A), []) for b in S for A in As])
    return None
rng = random.Random(3); bad = 0
for _ in range(200):
    m = rng.choice([3, 4, 5]); c = [rng.randint(-3, 3) for _ in range(D)]
    A = comp(c); u = [1, 0, 0, 0, 0]; s = []
    for b in range(30): s.append(u[m - 1]); u = mv(A, u)
    fs = series_f(c, m, 31)
    if any(fs[b + 1] != s[b] for b in range(30)) or fs[0] != 0: bad += 1
print("(1) formula mismatches:", bad)
bad = 0
for _ in range(60):
    m = rng.choice([3, 4, 5]); c = [rng.randint(-2, 2) for _ in range(D)]; tau = rng.randint(-2, 2)
    A1 = comp(c); A2 = [[1 if (i == 0 and j == m - 1) else 0 for j in range(D)] for i in range(D)]
    B = [[A1[i][j] + tau * A2[i][j] for j in range(D)] for i in range(D)]
    c2 = c[:]; c2[D - m] -= tau
    for j in range(1, D - m + 1): c2[D - m - j] -= tau * c[D - j]
    i1 = index([B, A2], 40); i2 = index([comp(c2), A2], 40)
    if i1 != i2: bad += 1
print("(2) shift normal-form mismatches:", bad)
mx = {3: 0, 4: 0, 5: 0}; cnt = 0
for _ in range(4000):
    m = rng.choice([3, 4, 5]); c = [rng.randint(-3, 3) for _ in range(D)]
    A2 = [[1 if (i == 0 and j == m - 1) else 0 for j in range(D)] for i in range(D)]
    n = index([comp(c), A2], 40)
    if n is not None: mx[m] = max(mx[m], n); cnt += 1
print("(3) normal random instances", cnt, "max index by m:", mx, "(bound 21)")
