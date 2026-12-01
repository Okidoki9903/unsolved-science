"""Extract the rank-one element u v^T of S_{n-1}^perp (n = D^2-D+1) and verify INDEPENDENTLY by iterating the channel
X -> A1 X A1^T + A2 X A2^T on v v^T exactly: rank T^{n-1}(vv^T) < D and rank T^n(vv^T) = D."""
import sys, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from fractions import Fraction as Fr
import verify_family as V, exact_primitivity as E, verify_primitivity as P

def witness(D):
    A1, A2 = V.family(D); As = [A1, A2]
    basis = V.rref([[v for row in A for v in row] for A in As])
    target = D * D - D          # n - 1
    for n in range(1, target + 1):
        if n == target:
            perp = [E.mat(v, D) for v in E.nullspace([list(b) for b in basis], D * D)]
            assert len(perp) == 1 and E.rank(perp[0]) == 1, (len(perp), E.rank(perp[0]))
            Y = perp[0]
            v = next(row for row in Y if any(row))      # rows of u v^T are multiples of v^T
            return v
        nxt = []
        for A in As:
            for b in basis:
                W = E.mat(b, D)
                nxt.append([sum(A[i][k] * W[k][j] for k in range(D)) for i in range(D) for j in range(D)])
        basis = V.rref(nxt)

for D in map(int, sys.argv[1:]):
    v = witness(D); A1, A2 = V.family(D)
    den = 1
    for x in v: den = den * Fr(x).denominator // __import__("math").gcd(den, Fr(x).denominator)
    vi = [int(Fr(x) * den) for x in v]
    X = [[Fr(vi[i] * vi[j]) for j in range(D)] for i in range(D)]
    ranks = []
    for k in range(D * D + 1):
        r = P.rank(X); ranks.append(r)
        if r == D: break
        X = [[a + b for a, b in zip(ra, rb)] for ra, rb in zip(P.mat_mul(P.mat_mul(A1, X), P.transpose(A1)), P.mat_mul(P.mat_mul(A2, X), P.transpose(A2)))]
    n = len(ranks) - 1
    print(f"D={D}: witness v = {vi};  T^k(vv^T) first full rank at k = {n}  => p(T) >= {n}  (D^2-D+1 = {D*D-D+1})")
