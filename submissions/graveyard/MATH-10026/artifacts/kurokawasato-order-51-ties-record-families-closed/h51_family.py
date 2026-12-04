"""Gram targets for order-51 sign matrices invariant under a cyclic group Z_m acting on rows and columns with orbits of
sizes a_1, ..., a_r (sum 51, m = lcm; size-1 orbits are fixed border rows). Rows of one orbit have inner product g_k(s)
at shift s, rows of different orbits a constant c (so they are orthogonal at every nonzero frequency), and then
    det G = det(N0)^2 * prod_k prod_{chi != 1 of Z_{a_k}} mu_k(chi),   mu_k(chi) = sum_s g_k(s) chi(s).
kgrey's 43.34108 record is the shape 17,17,17 with g = 3 at shifts +-4, +-5, +-8 and -1 elsewhere, c = -1.

N0 is the frequency-0 block in the orthonormal orbit-indicator basis. Block (k,l) repeats a pattern of length
g = gcd(a_k, a_l) along each row, so N0[k][l] = sigma sqrt(a_k a_l) / g with sigma in {-g, -g+2, ..., g}, and
(N0 N0^T)[k][l] = c_kl sqrt(a_k a_l). The search enumerates integer N0 first (det G0 is then a square by
construction), orbit by orbit with a Gram-Schmidt volume bound, requires every normalised Gram entry = 3 mod 4, then
gives each orbit a -1/3 profile. A Z_m-invariant matrix splits over Q into one block per order c of the characters,
so prod_{k: c | a_k} N_c(g_k) must be a square for every c; the survivors get the Hasse-Minkowski test on the whole
51 x 51 Gram. Targets of bordered shape (b orbits of m, f fixed) are written as specs for engines/realise.c.
usage: h51_family.py a1,a2,...,ar [record]
"""
import itertools, math, os, sys
from fractions import Fraction as Fr
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from h51_forms import bareiss, gram_test, is_square

RECORD = 43.34108292115729
RUNS = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "runs")
CROSS = (-5, -1, 3, 7)


def profiles(m, keep):
    """Per row-sum class mu0 = sum_s g(s), the best `keep` symmetric -1/3 profiles by sum over chi != 1 of log mu."""
    if m == 1:
        return {51: [(0.0, (51,))]}
    h, out = m // 2, {}
    W = np.array([[math.cos(2 * math.pi * w * s / m) for s in range(m)] for w in range(1, m)])
    for mask in range(1 << h):
        g = [51] + [0] * (m - 1)
        for s in range(1, h + 1):
            g[s] = g[m - s] = 3 if (mask >> (s - 1)) & 1 else -1
        mu = W @ np.array(g, float)
        if mu.min() > 1e-9:
            out.setdefault(sum(g), []).append((float(np.log(mu).sum()), tuple(g)))
    return {k: sorted(v, reverse=True)[:keep] for k, v in out.items()}


def class_norms(g, m):
    """N_c(g) = product of mu(chi) over the characters of exact order c, from folded circulant determinants."""
    divs = [d for d in range(1, m + 1) if m % d == 0]
    Fd = {}
    for e in divs:
        ge = [sum(g[j] for j in range(m) if j % e == s) for s in range(e)]
        Fd[e] = bareiss([[ge[(q - p) % e] for q in range(e)] for p in range(e)])
    def mobius(n):
        r, p = 1, 2
        while p * p <= n:
            if n % p == 0:
                n //= p
                if n % p == 0:
                    return 0
                r = -r
            p += 1
        return -r if n > 1 else r
    out = {}
    for c in divs[1:]:
        num = den = 1
        for e in divs:
            if c % e == 0:
                mu = mobius(c // e)
                if mu == 1:
                    num *= Fd[e]
                elif mu == -1:
                    den *= Fd[e]
        out[c] = num // den
    return out


def full_gram(sizes, gs, c):
    off = [sum(sizes[:k]) for k in range(len(sizes))]
    G = [[0] * sum(sizes) for _ in range(sum(sizes))]
    for k, a in enumerate(sizes):
        for l, a2 in enumerate(sizes):
            for p in range(a):
                for q in range(a2):
                    G[off[k] + p][off[l] + q] = gs[k][(q - p) % a] if k == l else c[k][l]
    return G


def search(sizes, record=RECORD, keep=8, limit=3000):
    sizes = sorted(sizes)       # small orbits first: they carry the tightest constraints, which prunes far more
    r = len(sizes)
    assert sum(sizes) == 51
    prof = {a: profiles(a, keep) for a in set(sizes)}
    bestP = {a: {mu: v[0][0] for mu, v in prof[a].items()} for a in prof}
    gcd = [[math.gcd(a, b) for b in sizes] for a in sizes]
    opts = []
    for k, a in enumerate(sizes):
        if k and a == sizes[k - 1]:
            opts.append(opts[-1])
            continue
        scale = [Fr(a * sizes[l], gcd[k][l] ** 2) for l in range(r)]
        o = []
        for sig in itertools.product(*[range(-gcd[k][l], gcd[k][l] + 1, 2) for l in range(r)]):
            nrm = sum(s * s * sc for s, sc in zip(sig, scale))
            if nrm.denominator == 1 and int(nrm) in bestP[a]:
                vec = [s * math.sqrt(a * sizes[l]) / gcd[k][l] for l, s in enumerate(sig)]
                o.append((bestP[a][int(nrm)] + math.log(int(nrm)), int(nrm), sig, vec))
        opts.append(sorted(o, key=lambda t: -t[0]))
    if not all(opts):
        print(f"orbits {sizes}: some orbit has no frequency-0 row with an admissible norm")
        return []
    gains = [o[0][0] for o in opts]
    thr = 2 * math.log(10) * record
    S = [np.array([t[2] for t in o], dtype=np.int64) for o in opts]
    V = [np.array([t[3] for t in o]) for o in opts]
    gain = [np.array([t[0] for t in o]) for o in opts]
    bp = [np.array([bestP[sizes[k]][t[1]] for t in opts[k]]) for k in range(r)]
    weights = {}
    for k in range(r):
        for kk in range(k):
            w = [Fr(sizes[l], gcd[k][l] * gcd[kk][l]) for l in range(r)]
            D = math.lcm(*[x.denominator for x in w])
            weights[k, kk] = (np.array([int(x * D) for x in w], dtype=np.int64), D)
    cross = np.array(CROSS)
    # column orbits may be negated and same-size ones permuted without changing A A^T: the first row is taken in
    # canonical form (nonnegative, non-increasing inside each size group); later rows of its size are ordered among
    # themselves only
    groups = [[l for l in range(r) if sizes[l] == a] for a in sorted(set(sizes), reverse=True)]
    canon = np.array([i for i, sg in enumerate(S[0]) if (sg >= 0).all()
                      and all(all(sg[g[j]] >= sg[g[j + 1]] for j in range(len(g) - 1)) for g in groups)], dtype=np.int64)
    blocks = []
    def rec(k, chosen, basis, acc):
        if k == r:
            blocks.append((acc / 2 / math.log(10), list(chosen)))
            return
        rest = sum(gains[k + 1:])
        idx = np.arange(chosen[-1] if k > 1 and sizes[k] == sizes[k - 1] else 0, len(opts[k])) if k else canon
        idx = idx[acc + gain[k][idx] + rest >= thr]
        for kk, j in enumerate(chosen):
            w, D = weights[k, kk]
            cv = S[k][idx] @ (S[kk][j] * w)
            idx = idx[(cv % D == 0) & np.isin(cv // D, cross)]
        if not len(idx):
            return
        X = V[k][idx]
        nr = (X * X).sum(axis=1) - (((X @ np.array(basis).T) ** 2).sum(axis=1) if basis else 0)
        a2 = acc + np.log(np.maximum(nr, 1e-300)) + bp[k][idx]
        for i, val in zip(idx[(nr > 1e-9) & (a2 + rest >= thr)], a2[(nr > 1e-9) & (a2 + rest >= thr)]):
            v = V[k][i].copy()
            for e in basis:
                v -= (v @ e) * e
            rec(k + 1, chosen + [int(i)], basis + [v / math.sqrt(v @ v)], float(val))
    rec(0, [], [], 0.0)
    blocks.sort(key=lambda t: -t[0])
    print(f"orbits {sizes}: {len(blocks)} integer frequency-0 blocks with bound above {record:.8f}")
    m = math.lcm(*sizes)
    norms, targets = {}, []
    for _, chosen in blocks[:limit]:
        sig = [opts[k][i][2] for k, i in enumerate(chosen)]
        mu0 = [opts[k][i][1] for k, i in enumerate(chosen)]
        c = [[0 if k == kk else int(sum(Fr(s * t * sizes[l], gcd[k][l] * gcd[kk][l])
                                        for l, (s, t) in enumerate(zip(sig[k], sig[kk])))) for kk in range(r)]
             for k in range(r)]
        ld0 = 2 * math.log(abs(np.linalg.det(np.array([opts[k][i][3] for k, i in enumerate(chosen)]))))
        lists = [prof[sizes[k]][mu0[k]] for k in range(r)]
        picks = []
        for pick in itertools.product(*[range(len(x)) for x in lists]):
            gs = [lists[k][j][1] for k, j in enumerate(pick)]
            l10 = (ld0 + sum(lists[k][j][0] for k, j in enumerate(pick))) / 2 / math.log(10)
            if l10 <= record + 1e-9:
                continue
            ok = True
            for order in (d for d in range(2, m + 1) if m % d == 0):
                prod = 1
                for k, g in enumerate(gs):
                    if sizes[k] % order == 0:
                        norms.setdefault((sizes[k], g), class_norms(list(g), sizes[k]))
                        prod *= norms[sizes[k], g][order]
                if not is_square(prod):
                    ok = False
                    break
            if ok:
                picks.append((l10, gs))
        for l10, gs in sorted(picks, reverse=True)[:3]:
            t = gram_test(full_gram(sizes, gs, c))
            if t and t[1] and t[2]:
                targets.append(dict(value=l10, sizes=sizes, g=[list(g) for g in gs], sigma=[list(s) for s in sig], c=c))
                print("  target", targets[-1])
                sys.stdout.flush()
    print(f"orbits {sizes}: {len(targets)} targets pass every test")
    return targets


def write_spec(t, path):
    """Input for engines/realise.c; bordered shapes only (b orbits of one size, then fixed rows)."""
    order = sorted(range(len(t["sizes"])), key=lambda k: -t["sizes"][k])
    sizes = [t["sizes"][k] for k in order]
    m, b = sizes[0], sizes.count(sizes[0])
    f = len(sizes) - b
    assert sizes[b:] == [1] * f
    sig = [[t["sigma"][k][l] for l in order] for k in order]
    t = dict(t, g=[t["g"][k] for k in order])
    rows = [f"{b} {m} {f}"] + [" ".join(map(str, g)) for g in t["g"][:b]]
    rows += [" ".join(map(str, sig[k][:b])) for k in range(b)]
    rows += [" ".join(map(str, sig[k][b:])) for k in range(b) if f]
    rows += [" ".join(map(str, sig[b + s][:b])) for s in range(f)]
    rows += [" ".join(map(str, sig[b + s][b:])) for s in range(f)]
    open(path, "w").write("\n".join(rows) + "\n")


if __name__ == "__main__":
    if len(sys.argv) < 2:
        print(__doc__)
        sys.exit()
    shape = [int(x) for x in sys.argv[1].split(",")]
    record = float(sys.argv[2]) if len(sys.argv) > 2 else RECORD
    for i, t in enumerate(search(shape, record)):
        if len(set(t["sizes"]) - {1}) == 1:
            write_spec(t, os.path.join(RUNS, f"h51-spec-{sys.argv[1].replace(',', '-')}-{i}.txt"))
