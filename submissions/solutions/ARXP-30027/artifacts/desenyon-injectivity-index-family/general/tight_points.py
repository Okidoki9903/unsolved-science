"""Case A, tight point orbits. Basis x_0..x_{D-1} = K-orbit, K x_i = x_{i+1}, K x_{D-1} = sum c_i x_i,
N = D_tau (diagonal, constant on the classes of tau). A = K * D_tau. Count s = number of consecutive tight points
x_0, x_1, ... (single-class support), pairwise distinct. Primitivity of A checked by dim S_n -> D^2 mod a prime."""
import itertools, sys
P = 1000003
def partitions(n):
    if n == 0: yield []; return
    for p in partitions(n - 1):
        for i in range(len(p)): yield p[:i] + [p[i] + [n - 1]] + p[i + 1:]
        yield p + [[n - 1]]
def rank_mod(rows):
    rows = [r[:] for r in rows]; rk = 0; ncol = len(rows[0]) if rows else 0; piv_rows = []
    basis = []
    for r in rows:
        r = [v % P for v in r]
        for b, pc in basis:
            if r[pc]: f = r[pc]; r = [(a - f * c) % P for a, c in zip(r, b)]
        pc = next((i for i, v in enumerate(r) if v), None)
        if pc is None: continue
        inv = pow(r[pc], P - 2, P); r = [v * inv % P for v in r]
        basis.append((r, pc))
    return basis
def mm(A, B, D): return [[sum(A[i][k] * B[k][j] for k in range(D)) % P for j in range(D)] for i in range(D)]
def primitive(As, D):
    basis = rank_mod([sum(A, []) for A in As])
    for n in range(D * D + 2):
        if len(basis) == D * D: return True
        new = [sum(mm([b[i * D:(i + 1) * D] for i in range(D)], A, D), []) for b, _ in basis for A in As]
        nb = rank_mod(new)
        if len(nb) <= len(basis) and n > 0: return False
        basis = nb
    return False
def run(D, rng=(-2, 2)):
    best = 0; ex = None
    for part in partitions(D):
        if len(part) < 2: continue
        cls = [0] * D
        for k, blk in enumerate(part):
            for i in blk: cls[i] = k
        for c in itertools.product(range(rng[0], rng[1] + 1), repeat=D):
            if c[0] == 0: continue
            K = [[0] * D for _ in range(D)]
            for i in range(D - 1): K[i + 1][i] = 1
            for i in range(D): K[i][D - 1] = c[i]
            # orbit
            x = [1] + [0] * (D - 1); pts = []; s = 0
            for t in range(5 * D):
                supp = {cls[i] for i in range(D) if x[i]}
                # distinct from previous (projective)
                for y in pts:
                    if all(x[i] * y[j] == x[j] * y[i] for i in range(D) for j in range(D)): supp = None; break
                if supp is None: s = None; break
                pts.append(x)
                if len(supp) != 1: break
                s += 1
                x = [sum(K[i][j] * x[j] for j in range(D)) for i in range(D)]
            if s is None or s <= best: continue
            As = []
            for blk in part:
                Dm = [[1 if (i == j and i in blk) else 0 for j in range(D)] for i in range(D)]
                As.append([[sum(K[i][k] * Dm[k][j] for k in range(D)) for j in range(D)] for i in range(D)])
            if primitive(As, D):
                best = s; ex = (part, c)
    return best, ex
for D in map(int, sys.argv[1:]):
    print(D, run(D), flush=True)
