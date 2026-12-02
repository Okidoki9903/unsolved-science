import random, sys
from s1_search import rref_mod, mats, apply, primitive
def dims_chain(Ms, D, nmax):
    U = rref_mod([[1] + [0] * (D - 1)], D); ds = [1]
    for n in range(1, nmax + 1):
        U = rref_mod([apply(M, u, D) for u in U for M in Ms], D); ds.append(len(U))
        if len(U) == D: return ds
    return None
def runs(ds):
    out = {}
    for d in ds[:-1]: out[d] = out.get(d, 0) + 1
    return out
D, trials, seed, m = map(int, sys.argv[1:5])
rng = random.Random(seed); worst = {}; ex = {}
for _ in range(trials):
    q = [1] + [rng.randint(0, 1) for _ in range(D - 1)]
    if sum(q) < 2: continue
    letters = [[rng.choice([-2, -1, 0, 0, 1, 2]) for _ in range(D)] for _ in range(m)]
    Ms = mats(D, q, letters)
    ds = dims_chain(Ms, D, 3 * D * D)
    if ds is None: continue
    if any(ds[i + 1] < ds[i] for i in range(len(ds) - 1)): continue  # not case A-like (dimension drop)
    r = runs(ds)
    upd = [k for k, v in r.items() if v > worst.get(k, 0)]
    if upd and primitive(Ms, D):
        for k in upd:
            worst[k] = r[k]; ex[k] = (q, letters, ds)
print("D", D, "m", m, "max run length per dimension:", dict(sorted(worst.items())))
for k in sorted(ex):
    if k >= 2: print(k, ex[k][0], ex[k][1], ex[k][2])
