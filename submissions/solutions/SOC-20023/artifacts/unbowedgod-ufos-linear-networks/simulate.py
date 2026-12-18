"""Numerical cross-check (not part of the proof). Usage: python simulate.py [size]
1. Linear network: simulate UFOS with real job sizes; compare E(Tot) with the HGI goal on the same
   sample path, and check that the workload equals the minimum workload at every event.
2. C3LN of Figure 3: estimate the HGI goal (printed in Table 3 as 8.80, 16.00, 33.29)."""
import random, sys


def linear(I, lam0, lam, horizon, seed):
    r = random.Random(seed)
    S0, S, w = [], [[] for _ in range(I)], [0.0] * I
    Lam, t, tot, hgi, dev = lam0 + sum(lam), 0.0, 0.0, 0.0, 0.0
    nxt = r.expovariate(Lam)
    while t < horizon:
        if all(S):
            q = S
        elif S0:
            q = [S0]
        else:
            q = [x for x in S if x]
        d = min([nxt - t] + [x[0] for x in q])
        tot += d * (len(S0) + sum(map(len, S)))
        cuts = sorted({0.0, d} | {x for x in w if 0 < x < d})
        for a, b in zip(cuts, cuts[1:]):
            for s in (a, b):
                v = [max(x - s, 0.0) for x in w]
                hgi += (b - a) / 2 * (sum(v) - (I - 1) * min(v))
        w = [max(x - d, 0.0) for x in w]
        t += d
        for x in q:
            x[0] -= d
            if x[0] <= 1e-12:
                x.pop(0)
        if t >= nxt - 1e-12:
            s = r.expovariate(1)
            k = r.choices(range(I + 1), [lam0] + list(lam))[0]
            if k == 0:
                S0.append(s)
                w = [x + s for x in w]
            else:
                S[k - 1].append(s)
                w[k - 1] += s
            nxt = t + r.expovariate(Lam)
        dev = max(dev, max(abs(w[i] - sum(S0) - sum(S[i])) for i in range(I)))
    return tot / t, hgi / t, dev


def c3ln(rho, n, seed):
    types = [((0,), .4), ((1,), .2), ((2,), .5), ((0, 1), .3), ((1, 2), .2), ((0, 1, 2), .3)]
    f = lambda x: sum(x) - min(x[0] + x[2], x[1] + x[0], x[1] + x[2], 2 * x[1])
    r, w, T, F = random.Random(seed), [0.0] * 3, 0.0, 0.0
    p = [q * rho for _, q in types]
    for _ in range(n):
        s = r.expovariate(1)
        for i in r.choices(types, p)[0][0]:
            w[i] += s
        d = r.expovariate(sum(p))
        cuts = sorted({0.0, d} | {x for x in w if 0 < x < d})
        for a, b in zip(cuts, cuts[1:]):
            F += (b - a) / 2 * sum(f([max(x - c, 0.0) for x in w]) for c in (a, b))
        T += d
        w = [max(x - d, 0.0) for x in w]
    return F / T


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    for I, l0, l in [(2, .4, [.4] * 2), (3, .4, [.4] * 3), (3, .45, [.45] * 3), (3, .3, [.2, .4, .6])]:
        tot, hgi, dev = linear(I, l0, l, n, 1)
        bound = (I - 1) * max(l) / (1 - max(l))
        print(f"I={I} lam0={l0} lam={l}: E(Tot)={tot:.3f} HGI={hgi:.3f} gap={tot-hgi:.3f} bound={bound:.3f} max|w-w*|={dev:.1e}")
        assert dev < 1e-6 and 0 <= tot - hgi <= bound
    for rho in (.8, .9, .95):
        print(f"C3LN rho={rho}: HGI ~ {sum(c3ln(rho, 4 * n, s) for s in range(4)) / 4:.2f}")
