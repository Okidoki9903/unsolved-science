"""ARXB-30006 (Aldous, arXiv:2303.02529v3, Section 4.6): probability S(n) that two independent DTCS(n)
trees have the same (unordered) shape. DTCS split law q(n,i) = n/(2 h_{n-1}) * 1/(i(n-i)).
For k >= 1 let S_k(n) = sum over shapes t of P(t)^k (S_2 = S). Recursion over the root split {i, n-i}:
  i < n-i : (2q)^k S_k(i) S_k(n-i)
  i = n-i = m : (2q)^k (S_k(m)^2 - S_2k(m))/2 + q^k S_2k(m)
Checked against brute-force enumeration (exact fractions) for n <= 13; then computed in log space
(mpmath, 60 digits) up to N."""
import sys, json, math
from fractions import Fraction as Fr
from functools import lru_cache
import mpmath as mp

# ---------- brute force: exact distribution over unordered shapes ----------
def h(m): return sum(Fr(1, j) for j in range(1, m + 1))
def q(n, i): return Fr(n, 2) / h(n - 1) / (i * (n - i))

@lru_cache(None)
def shapes(n):  # dict canonical-shape -> probability
    if n == 1: return {"L": Fr(1)}
    out = {}
    for i in range(1, n):
        for a, pa in shapes(i).items():
            for b, pb in shapes(n - i).items():
                key = "(" + ",".join(sorted([a, b])) + ")"
                out[key] = out.get(key, 0) + q(n, i) * pa * pb
    return out

def brute(n): return sum(p * p for p in shapes(n).values())

# ---------- recursion ----------
def exact_S(N):
    @lru_cache(None)
    def S(k, n):
        if n == 1: return Fr(1)
        tot = Fr(0)
        for i in range(1, (n - 1) // 2 + 1):
            tot += (2 * q(n, i)) ** k * S(k, i) * S(k, n - i)
        if n % 2 == 0:
            m = n // 2; qq = q(n, m)
            tot += (2 * qq) ** k * (S(k, m) ** 2 - S(2 * k, m)) / 2 + qq ** k * S(2 * k, m)
        return tot
    return [S(2, n) for n in range(1, N + 1)]

def float_S(N, dps=60):
    mp.mp.dps = dps
    H = [mp.mpf(0)]
    for j in range(1, N + 1): H.append(H[-1] + mp.mpf(1) / j)
    qf = lambda n, i: mp.mpf(n) / (2 * H[n - 1] * i * (n - i))
    ks = []; k = 2
    while (N >> (len(ks))) >= 1: ks.append(k); k *= 2
    table = {}
    for j, k in reversed(list(enumerate(ks))):  # S_k needed for n <= N / 2^j
        lim = N >> j
        Sk = [None, mp.mpf(1)]
        for n in range(2, lim + 1):
            tot = mp.mpf(0)
            for i in range(1, (n - 1) // 2 + 1):
                tot += (2 * qf(n, i)) ** k * Sk[i] * Sk[n - i]
            if n % 2 == 0:
                m = n // 2; qq = qf(n, m); S2k = table[2 * k][m]
                tot += (2 * qq) ** k * (Sk[m] ** 2 - S2k) / 2 + qq ** k * S2k
            Sk.append(tot)
        table[k] = Sk
    return table[2]

def analyse(S, N):
    import numpy as _np; _np.seterr(all="ignore")  # silence spurious macOS Accelerate FP warnings
    """Extrapolate rho = lim S(n+1)/S(n) by least squares ratio(n) = rho + a/n + b/n^2 on n in [N/3, N];
    rigorous lower bound: S(2n) >= q(2n,n)^2 S(n)^2 with q(2n,n) = 1/(n h_{2n-1}) gives, with f = -ln S,
    f(2^j m)/(2^j m) <= f(m)/m + sum_{i>=1} 2 ln(2^{i-1} m h_{2^i m - 1}) / (2^i m), so
    rho >= S(m)^{1/m} exp(-sum ...)  (rho exists by de Bruijn-Erdos, see proof.md)."""
    import numpy as np
    ns = np.arange(N // 3, N + 1)
    r = np.array([float(S[n] / S[n - 1]) for n in ns])
    A = np.vstack([np.ones_like(ns, dtype=float), 1.0 / ns, 1.0 / ns ** 2]).T
    coef, *_ = np.linalg.lstsq(A, r, rcond=None)
    resid = float(np.max(np.abs(A @ coef - r)))
    m = N
    tail = mp.mpf(0)
    for i in range(1, 200):
        M = 2 ** i * m
        hM = mp.log(M - 1) + 1                               # h_{M-1} <= ln(M-1) + 1 (rigorous)
        tail += 2 * mp.log(2 ** (i - 1) * m * hM) / M
    lb = S[m] ** (mp.mpf(1) / m) * mp.e ** (-tail)
    # S(n) ~ C n^alpha rho^n: ratio = rho (1 + alpha/n + ...)  => alpha = a / rho
    return dict(rho_fit=float(coef[0]), a=float(coef[1]), b=float(coef[2]), fit_max_resid=resid,
                alpha_fit=float(coef[1] / coef[0]), rho_rigorous_lower_bound=float(lb), m=m,
                S_m_pow_1m=float(S[m] ** (mp.mpf(1) / m)))

if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
    ok = True
    bf = [brute(n) for n in range(1, 14)]
    ex = exact_S(13)
    ok &= bf == ex
    print("brute force == recursion (exact) for n <= 13:", bf == ex, [str(x) for x in ex[:6]])
    S = float_S(N)
    ok &= all(abs(mp.mpf(ex[n - 1].numerator) / ex[n - 1].denominator - S[n]) < mp.mpf(10) ** -40 for n in range(1, 14))
    rows = []
    for n in [10, 20, 50, 100, 200, 300, 500, 700, 1000, 1500, 2000, 3000, 4000]:
        if n > N: break
        r = S[n] / S[n - 1]
        L = mp.log(n)
        rows.append(dict(n=n, log10_S=float(mp.log10(S[n])), S_pow_1n=float(S[n] ** (mp.mpf(1) / n)),
                         ratio=float(r), ratio_times_log2n=float(r * L * L)))
        print(rows[-1], flush=True)
    json.dump(dict(ok=ok, small_exact=[str(x) for x in ex], rows=rows), open(f"same_shape_{N}.json", "w"), indent=1)
    import json as _j
    res = analyse(S, N); print(res)
    d = _j.load(open(f"same_shape_{N}.json")); d["analysis"] = res
    d["ok"] = d["ok"] and res["rho_rigorous_lower_bound"] < res["rho_fit"] < res["S_m_pow_1m"]
    _j.dump(d, open(f"same_shape_{N}.json", "w"), indent=1)
    sys.exit(0 if d["ok"] else 1)
