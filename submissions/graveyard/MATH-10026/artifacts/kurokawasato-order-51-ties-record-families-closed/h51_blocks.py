"""Ehlich block-form Gram targets for order 51, G = 48 I + 4 blockdiag(J) - J, tested one-sidedly: only the row Gram
has block form, the columns are free.

  lists               every block-size list with a square determinant within 0.02 of the record, with the
                      Hasse-Minkowski verdict (rational congruence to I)
  onesided L1 L2 ...  column-type test: if A A^T = 48 I + W C W^T (C = 4I - J, W block indicators) then
                      A^T A = 48 I + Y^T K Y with Y = W^T A and K = C (48 I + D C)^-1. Every column's block-sum
                      vector y needs y^T K y = 3 (y_k = r_k mod 2, |y_k| <= r_k), any two columns need y^T K y' odd,
                      and sum y y^T = 48 D + D C D. The last is solved as a small integer program on each maximal
                      set of mutually compatible types; no solution means no such matrix exists.
"""
import itertools, math, sys
from fractions import Fraction as F
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from h51_forms import congruent_to_identity, is_square

N = 51
RECORD = 43.34108292115729


def det_gram(p):
    v, t = F(N - 3) ** (N - len(p)), F(1)
    for r in p:
        v *= N - 3 + 4 * r
        t -= F(r, N - 3 + 4 * r)
    return v * t


def partitions(n, k, mx):
    if k == 1:
        if 0 < n <= mx:
            yield (n,)
        return
    for a in range(min(n - k + 1, mx), 0, -1):
        if a * k < n:
            break
        for q in partitions(n - a, k - 1, a):
            yield (a,) + q


def diagonal_form(p):
    """G restricted to each block's sum-zero part is 48 times the A_{r-1} form, rationally <1*2, 2*3, ...>; on the
    span of block indicators it is congruent to diag(4(12+r)/r) - J, diagonalised by the running sums t_k."""
    d = [48 * j * (j + 1) for r in p for j in range(1, r)]
    a = [F(4 * (12 + r), r) for r in p]
    t_prev = F(1)
    for ak in a:
        t = t_prev - 1 / ak
        d.append(ak * t * t_prev)
        t_prev = t
    return d


def lists(margin=0.02):
    rows = []
    for s in range(1, 10):
        for p in partitions(N, s, N):
            d = det_gram(p)
            if d > 0 and d.denominator == 1 and is_square(d.numerator) and math.log10(d) / 2 > RECORD - margin:
                rows.append((math.log10(d) / 2, p))
    rows.sort(reverse=True)
    for l10, p in rows:
        ok, q = congruent_to_identity(diagonal_form(p))
        print(f"{l10:.8f} {'ABOVE' if l10 > RECORD + 1e-9 else 'below'} {','.join(map(str, p))} "
              f"{'HM pass' if ok else 'HM fail at %d' % q}")


def column_types(p):
    s = len(p)
    C = [[F(4 * (i == j) - 1) for j in range(s)] for i in range(s)]
    M = [[F(48 * (i == j)) + C[i][j] * p[j] for j in range(s)] + [F(int(i == j)) for j in range(s)] for i in range(s)]
    for k in range(s):
        piv = next(r for r in range(k, s) if M[r][k] != 0)
        M[k], M[piv] = M[piv], M[k]
        M[k] = [x / M[k][k] for x in M[k]]
        for r in range(s):
            if r != k and M[r][k]:
                M[r] = [x - M[r][k] * y for x, y in zip(M[r], M[k])]
    Mi = [row[s:] for row in M]
    K = [[sum(Mi[i][k] * C[k][j] for k in range(s)) for j in range(s)] for i in range(s)]
    den = math.lcm(*[K[i][j].denominator for i in range(s) for j in range(s)])
    Ki = np.array([[int(K[i][j] * den) for j in range(s)] for i in range(s)], dtype=np.int64)
    types = set()
    head = [range(-r, r + 1, 2) for r in p[:-2]]
    tail = np.array(list(itertools.product(*[range(-r, r + 1, 2) for r in p[-2:]])), dtype=np.int64)
    for y0 in itertools.product(*head):
        Y = np.hstack([np.tile(np.array(y0, dtype=np.int64), (len(tail), 1)), tail])
        hit = np.einsum("ni,ij,nj->n", Y, Ki, Y) == 3 * den
        for y in map(tuple, Y[hit].tolist()):
            types.add(max(y, tuple(-v for v in y)))
    target = [[48 * p[i] * (i == j) + p[i] * C[i][j] * p[j] for j in range(s)] for i in range(s)]
    return sorted(types), K, target


def maximal_cliques(adj, nodes, cap=10**6):
    out = []
    def bk(R, P, X):
        if len(out) > cap:
            return
        if not P and not X:
            out.append(R)
            return
        u = max(P | X, key=lambda v: len(adj[v] & P))
        for v in list(P - adj[u]):
            bk(R | {v}, P & adj[v], X & adj[v])
            P, X = P - {v}, X | {v}
    bk(set(), set(nodes), set())
    return out


def onesided(p):
    types, K, T = column_types(p)
    s, n = len(p), len(types)
    adj = {i: set() for i in range(n)}
    for i in range(n):
        for j in range(i + 1, n):
            q = sum(types[i][a] * K[a][b] * types[j][b] for a in range(s) for b in range(s))
            if q.denominator == 1 and q.numerator % 2:
                adj[i].add(j)
                adj[j].add(i)
    idx = [(i, j) for i in range(s) for j in range(i, s)]
    beq = np.array([float(T[i][j]) for i, j in idx] + [float(N)])
    feasible = []
    cliques = maximal_cliques(adj, range(n))
    for c in map(sorted, cliques):
        Aeq = np.array([[types[t][i] * types[t][j] for t in c] for i, j in idx] + [[1] * len(c)], float)
        res = milp(np.zeros(len(c)), constraints=LinearConstraint(Aeq, beq, beq), integrality=np.ones(len(c)),
                   bounds=Bounds(0, N))
        if res.status == 0:
            feasible.append({types[t]: int(round(x)) for t, x in zip(c, res.x) if round(x) > 0})
    verdict = "FEASIBLE" if feasible else "infeasible"
    print(f"{','.join(map(str, p))}: {n} column types, {len(cliques)} compatible sets, {verdict}"
          + (f", e.g. {feasible[0]}" if feasible else ""))
    sys.stdout.flush()
    return feasible


if __name__ == "__main__":
    if sys.argv[1:2] == ["lists"]:
        lists()
    elif sys.argv[1:2] == ["onesided"]:
        for a in sys.argv[2:]:
            onesided(tuple(int(x) for x in a.split(",")))
    else:
        print(__doc__)
