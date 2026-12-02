"""Sub-conjecture (S1): K x_i = x_{i+1} (i<D-1), K x_{D-1} = q; A = {K diag(a) : a in Lambda}, dim Lambda >= 2.
If A is primitive then A^n x_0 = C^D for n = D^2 - D + 1. Random search (mod-p ranks) for the largest first n
with dim A^n x_0 = D among primitive instances. Also records the largest primitivity-relevant value seen."""
import random, sys
P = 1000003
def rref_mod(vecs, n):
    basis = []
    for v in vecs:
        v = [x % P for x in v]
        for b, pc in basis:
            if v[pc]:
                f = v[pc]; v = [(x - f * y) % P for x, y in zip(v, b)]
        pc = next((i for i, x in enumerate(v) if x), None)
        if pc is None: continue
        inv = pow(v[pc], P - 2, P); v = [x * inv % P for x in v]
        for k, (b, bp) in enumerate(basis):
            if b[pc]:
                f = b[pc]; basis[k] = ([(x - f * y) % P for x, y in zip(b, v)], bp)
        basis.append((v, pc))
        if len(basis) == n: break
    return [b for b, _ in basis]
def mats(D, q, letters):
    Ms = []
    for a in letters:
        M = [[0] * D for _ in range(D)]
        for i in range(D - 1): M[i + 1][i] = a[i]
        for j in range(D): M[j][D - 1] = a[D - 1] * q[j]
        Ms.append(M)
    return Ms
def apply(M, v, D): return [sum(M[i][j] * v[j] for j in range(D)) for i in range(D)]
def mm(A, B, D): return [[sum(A[i][k] * B[k][j] for k in range(D)) % P for j in range(D)] for i in range(D)]
def primitive(Ms, D):
    basis = rref_mod([sum(M, []) for M in Ms], D * D); prev = 0
    for n in range(4 * D * D):
        if len(basis) == D * D: return True
        new = [sum(mm([b[i * D:(i + 1) * D] for i in range(D)], M, D), []) for b in basis for M in Ms]
        basis = rref_mod(new, D * D)
        if n > 2 * D * D and len(basis) == prev: return False
        prev = len(basis)
    return False
def first_full(Ms, D, nmax):
    U = rref_mod([[1] + [0] * (D - 1)], D)
    for n in range(1, nmax + 1):
        U = rref_mod([apply(M, u, D) for u in U for M in Ms], D)
        if len(U) == D: return n
    return None
def main(D, trials, seed, m=2, lo=-2, hi=2):
    rng = random.Random(seed); best = 0; ex = None; cnt = 0
    for _ in range(trials):
        q = [1] + [rng.randint(0, 1) for _ in range(D - 1)]
        if sum(q) < 2: continue
        letters = [[rng.randint(lo, hi) for _ in range(D)] for _ in range(m)]
        Ms = mats(D, q, letters)
        n = first_full(Ms, D, 3 * D * D)
        if n is None or n <= best: continue
        if primitive(Ms, D):
            cnt += 1; best = n; ex = (q, letters)
            print(f"D={D} new best first-full n = {n} (D^2-D+1 = {D*D-D+1}) q={q} letters={letters}", flush=True)
    print("D", D, "best", best, ex)
if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]) if len(sys.argv) > 4 else 2)
