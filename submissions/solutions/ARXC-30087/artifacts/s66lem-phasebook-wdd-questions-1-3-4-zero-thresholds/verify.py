r"""Standalone verifier for Strike #U45 (ARXC-30087, Phasebook 2025 WDD Zero-Coefficient Threshold).

Verifies Lemmas 1-2 and Theorems 1-4 from scratch/strike_u45_gemini/NOTES.md
using the exact conventions of ARXC-30087 (arXiv:2505.15351v1, notation.tex):
  - Unitary DFT: F[v]_k = (1 / sqrt(n)) * sum_{j=0}^{n-1} v_j * exp(-2*pi*i*k*j / n)
  - Right circular shift: (S_r v)_j = v_{(j - r) mod n}
  - STFT intensities: I[xi, x] = |F[f o S_x w]_xi|^2

Run cleanly under strict flags:
    python -O -W error scratch/strike_u45_gemini/verify.py
"""

from collections import deque
import cmath
import math
import random


def require(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def lpf(m):
    require(m > 1, f"lpf expects m > 1, got {m}")
    d = 2
    while d * d <= m:
        if m % d == 0:
            return d
        d += 1
    return m


def dft(v):
    n = len(v)
    inv_sqrt = 1.0 / math.sqrt(n)
    w = cmath.exp(-2j * math.pi / n)
    out = [0j] * n
    for k in range(n):
        wk = w ** k
        acc = 0j
        p = 1.0 + 0j
        for j in range(n):
            acc += v[j] * p
            p *= wk
        out[k] = acc * inv_sqrt
    return out


def idft(v):
    n = len(v)
    inv_sqrt = 1.0 / math.sqrt(n)
    w = cmath.exp(2j * math.pi / n)
    out = [0j] * n
    for j in range(n):
        wj = w ** j
        acc = 0j
        p = 1.0 + 0j
        for k in range(n):
            acc += v[k] * p
            p *= wj
        out[j] = acc * inv_sqrt
    return out


def shift(v, r):
    n = len(v)
    return [v[(j - r) % n] for j in range(n)]


def hadamard(a, b):
    return [x * y for x, y in zip(a, b)]


def conj_vec(v):
    return [x.conjugate() for x in v]


def stft_intensities(f, w):
    n = len(f)
    I = [[0.0] * n for _ in range(n)]
    for x in range(n):
        sw = shift(w, x)
        Fprod = dft(hadamard(f, sw))
        for xi in range(n):
            I[xi][x] = abs(Fprod[xi]) ** 2
    return I


def wdd_transform(I):
    """Compute (F^{-1} I F)_{xi, x}."""
    n = len(I)
    # First apply F to each row (right multiplication by F, since F is symmetric!)
    tmp = [dft(row) for row in I]
    # Then apply F^{-1} to each column
    out = [[0j] * n for _ in range(n)]
    for x in range(n):
        col = [tmp[k][x] for k in range(n)]
        icol = idft(col)
        for xi in range(n):
            out[xi][x] = icol[xi]
    return out


def window_ambiguity(w):
    """Return matrix A[xi][x] = F[conj(w) o S_xi w]_x for all xi, x in [n]."""
    n = len(w)
    wbar = conj_vec(w)
    return [dft(hadamard(wbar, shift(w, xi))) for xi in range(n)]


def phase_align_error(f, g):
    """Minimum ||f - e^{i theta} g||_inf over theta in R."""
    inner = sum(x * y.conjugate() for x, y in zip(f, g))
    if abs(inner) < 1e-15:
        phase = 1.0 + 0j
    else:
        phase = inner / abs(inner)
    return max(abs(x - phase * y) for x, y in zip(f, g))


def is_equivalent(f, g, tol=1e-9):
    return phase_align_error(f, g) < tol


def recover_from_full_diagonals(n, diags):
    """Constructive Lemma 2 recovery of f in (C^*)^n from full diagonals {xi: f o S_xi conj(f)}.

    Assumes gcd({n} U keys) == 1 and (n is odd or some key is even).
    """
    keys = sorted(diags.keys())
    g = n
    for xi in keys:
        g = math.gcd(g, xi)
    require(g == 1, f"Lag set {keys} does not generate Z_{n}")
    require((n % 2 == 1) or any(xi % 2 == 0 for xi in keys),
            f"Lag set {keys} is bipartite on even Z_{n}")

    # Build adjacency list: edge (u -> v) with label (phase_diff, log_sum)
    # where d^{(xi)}_j = f_j * conj(f_{j - xi}) => arg(f_j) - arg(f_{j-xi}) = arg(d^{(xi)}_j),
    # log|f_j| + log|f_{j-xi}| = log|d^{(xi)}_j|.
    adj = [[] for _ in range(n)]
    for xi in keys:
        dvec = diags[xi]
        for j in range(n):
            u = j
            v = (j - xi) % n
            val = dvec[j]
            require(abs(val) > 1e-12, f"Zero entry in diagonal xi={xi}, j={j}")
            ang = cmath.phase(val)
            lsum = math.log(abs(val))
            # f_u * conj(f_v) = val => theta_u - theta_v = ang => theta_v = theta_u - ang
            adj[u].append((v, -ang, lsum))
            adj[v].append((u, ang, lsum))

    # BFS from 0: express log|f_u| = sign[u] * L0 + offset[u], and theta_u = theta[u] (with theta_0 = 0)
    theta = [None] * n
    sign = [None] * n
    offset = [None] * n
    theta[0] = 0.0
    sign[0] = 1
    offset[0] = 0.0
    L0 = None
    q = deque([0])
    while q:
        u = q.popleft()
        for v, dang, lsum in adj[u]:
            # log|f_v| = lsum - log|f_u| = (-sign[u]) * L0 + (lsum - offset[u])
            nsign = -sign[u]
            noff = lsum - offset[u]
            if sign[v] is None:
                theta[v] = theta[u] + dang
                sign[v] = nsign
                offset[v] = noff
                q.append(v)
            elif L0 is None and sign[v] != nsign:
                # sign[v] * L0 + offset[v] == nsign * L0 + noff
                # => (sign[v] - nsign) * L0 == noff - offset[v]
                L0 = (noff - offset[v]) / (sign[v] - nsign)

    require(L0 is not None, "Failed to find odd cycle to fix magnitude scale")
    f_rec = [0j] * n
    for u in range(n):
        mag = math.exp(sign[u] * L0 + offset[u])
        f_rec[u] = mag * cmath.exp(1j * theta[u])
    return f_rec


def build_symmetric_window(n, delta):
    """Deterministic generic real symmetric window with supp(w) = [delta]."""
    m = (delta + 1) // 2
    u = [1.0 + 0.37 * (k + 1) ** 2 + 0.113 * (k + 1) ** 3 + 0.019 * (k + 1) ** 4 for k in range(m)]
    w = [0j] * n
    for j in range(delta):
        w[j] = complex(u[min(j, delta - 1 - j)], 0.0)
    return w


def build_blaschke_chirp_window(n, delta, p, beta=0.08, eps=0.2):
    """Explicit Blaschke-flipped Fejer-Riesz chirped window from Theorem 1(2) Regime 3."""
    require((delta - 1) % p == 0 and n % p == 0 and p >= 3 and p % 2 == 1,
            f"Invalid odd-prime parameters (n={n}, delta={delta}, p={p})")
    k = (delta - 1) // p
    P1 = [0.0] * (p + 1)
    P1[0] = -(beta ** (p - 1))
    for j in range(1, p):
        P1[j] = (beta * beta - 1.0) * (beta ** (p - 1 - j))
    P1[p] = beta
    r = [0.0] * delta
    for m in range(k):
        am = eps ** m
        for j in range(p + 1):
            r[m * p + j] += am * P1[j]
    zp = cmath.exp(2j * math.pi / p)
    w = [0j] * n
    for j in range(delta):
        w[j] = r[j] * (zp ** ((-(j * (j - 1) // 2)) % p))
    return w, r


def z_star_plus(n, delta):
    if n % 2 == 0:
        return delta // 2
    g = math.gcd(delta - 1, n)
    if g == 1:
        return None  # infinity
    p = lpf(g)
    return (p - 1) * (delta - 1) // p


def z_star_act(n, delta):
    if n % 2 == 0:
        return delta - 1
    g = math.gcd(delta - 1, n)
    if g == 1:
        return None  # infinity
    p = lpf(g)
    return 2 * (p - 1) * (delta - 1) // p


def test_lemma1():
    rng = random.Random(202505)
    for n, delta in [(7, 3), (8, 3), (10, 4), (11, 5), (12, 5)]:
        f = [complex(rng.uniform(-2, 2), rng.uniform(-2, 2)) for _ in range(n)]
        w = [complex(rng.uniform(0.5, 2), rng.uniform(-1, 1)) if j < delta else 0j for j in range(n)]
        I = stft_intensities(f, w)
        W = wdd_transform(I)
        Aw = window_ambiguity(w)
        # Check exact WDD identity
        for xi in range(n):
            Af_xi = dft(hadamard(f, shift(conj_vec(f), xi)))
            for x in range(n):
                rhs = Af_xi[x] * Aw[xi][x].conjugate()
                require(abs(W[xi][x] - rhs) < 1e-10,
                        f"WDD identity mismatch at n={n}, xi={xi}, x={x}: {abs(W[xi][x]-rhs)}")
        # Check Hermitian symmetry of Aw
        omega = cmath.exp(2j * math.pi / n)
        for xi in range(n):
            for x in range(n):
                lhs = Aw[(-xi) % n][x]
                rhs = (omega ** (x * xi)) * Aw[xi][(-x) % n].conjugate()
                require(abs(lhs - rhs) < 1e-10,
                        f"Hermitian symmetry failed at n={n}, xi={xi}, x={x}")
        # Check top lag xi = delta - 1 has no zeros
        expected_mag = abs(w[delta - 1].conjugate() * w[0]) / math.sqrt(n)
        for x in range(n):
            require(abs(abs(Aw[delta - 1][x]) - expected_mag) < 1e-10 and expected_mag > 1e-6,
                    f"Top lag xi={delta-1} nonzero check failed")
    print("[PASS] Lemma 1: Exact discrete WDD identity, Hermitian symmetry, and top-lag non-vanishing.")


def test_theorem1_uniqueness_and_recovery():
    rng = random.Random(42)
    # 1. Odd n with gcd(delta-1, n) == 1: recover from xi = delta - 1 ALONE!
    for n, delta in [(5, 2), (7, 3), (9, 3), (11, 4), (13, 5), (15, 3), (15, 5)]:
        require(n % 2 == 1 and math.gcd(delta - 1, n) == 1, "Expected coprime odd case")
        f = [cmath.exp(1j * rng.uniform(0, 2 * math.pi)) * rng.uniform(0.4, 2.5) for _ in range(n)]
        w = [complex(rng.uniform(0.5, 2.0), rng.uniform(-1.0, 1.0)) if j < delta else 0j for j in range(n)]
        I = stft_intensities(f, w)
        W = wdd_transform(I)
        Aw = window_ambiguity(w)
        # Use ONLY xi = delta - 1 (even if every other lag had arbitrarily many zeros!)
        xi = delta - 1
        Af_xi = [W[xi][x] / Aw[xi][x].conjugate() for x in range(n)]
        d_xi = idft(Af_xi)
        f_rec = recover_from_full_diagonals(n, {xi: d_xi})
        err = phase_align_error(f, f_rec)
        require(err < 1e-10, f"Single-diagonal recovery failed for (n={n}, delta={delta}): err={err}")

    # 2. General (n, delta) with arbitrary missing zero sets of size < z*_+(n, delta)
    for n, delta in [(8, 4), (10, 5), (12, 6), (9, 4), (15, 7), (15, 6)]:
        zstar = z_star_plus(n, delta)
        require(zstar is not None, "Expected finite z*")
        f = [cmath.exp(1j * rng.uniform(0, 2 * math.pi)) * rng.uniform(0.4, 2.5) for _ in range(n)]
        w = [complex(rng.uniform(0.5, 2.0), rng.uniform(-1.0, 1.0)) if j < delta else 0j for j in range(n)]
        I = stft_intensities(f, w)
        W = wdd_transform(I)
        Aw = window_ambiguity(w)
        # Adversarially pick zstar - 1 distinct missing lags in [delta - 1]
        for _ in range(5):
            masked_lags = set(rng.sample(range(delta - 1), zstar - 1))
            diags = {}
            for xi in range(delta):
                if xi not in masked_lags:
                    Af_xi = [W[xi][x] / Aw[xi][x].conjugate() for x in range(n)]
                    diags[xi] = idft(Af_xi)
            f_rec = recover_from_full_diagonals(n, diags)
            err = phase_align_error(f, f_rec)
            require(err < 1e-10, f"Sub-threshold recovery failed for (n={n}, delta={delta}): err={err}")
    print("[PASS] Theorem 1(1): Constructive recovery below z*_+(n, delta) across coprime-odd, even, and composite-odd regimes.")


def test_theorem1_sharpness():
    # Regime 1: n even, delta >= 3 odd
    for n, delta in [(8, 3), (10, 3), (12, 5), (14, 5), (16, 7), (20, 9)]:
        w = build_symmetric_window(n, delta)
        require(all(abs(w[j]) > 1e-6 for j in range(delta)) and all(w[j] == 0j for j in range(delta, n)),
                f"Support mismatch for (n={n}, delta={delta})")
        Aw = window_ambiguity(w)
        z_plus = [(xi, x) for xi in range(delta) for x in range(n) if abs(Aw[xi][x]) < 1e-10]
        act_lags = sorted({xi % n for xi in range(-(delta - 1), delta)})
        z_act = [(xi, x) for xi in act_lags for x in range(n) if abs(Aw[xi][x]) < 1e-10]
        exp_plus = z_star_plus(n, delta)
        exp_act = z_star_act(n, delta)
        require(len(z_plus) == exp_plus, f"Regime 1 |Z_+|={len(z_plus)} != {exp_plus} at (n={n}, delta={delta})")
        require(len(z_act) == exp_act, f"Regime 1 |Z_act|={len(z_act)} != {exp_act} at (n={n}, delta={delta})")
        f = [1.0 + 0j if j % 2 == 0 else 1j for j in range(n)]
        g = [1.0 + 0j if j % 2 == 0 else -1j for j in range(n)]
        require(not is_equivalent(f, g), "Expected inequivalent signals")
        If, Ig = stft_intensities(f, w), stft_intensities(g, w)
        diff = max(abs(If[i][j] - Ig[i][j]) for i in range(n) for j in range(n))
        require(diff < 1e-10, f"Regime 1 STFT diff={diff} at (n={n}, delta={delta})")

    # Regime 2: n even, delta >= 2 even
    for n, delta in [(6, 2), (8, 2), (10, 4), (12, 4), (14, 6), (18, 8)]:
        w = build_symmetric_window(n, delta)
        require(all(abs(w[j]) > 1e-6 for j in range(delta)) and all(w[j] == 0j for j in range(delta, n)),
                f"Support mismatch for (n={n}, delta={delta})")
        Aw = window_ambiguity(w)
        z_plus = [(xi, x) for xi in range(delta) for x in range(n) if abs(Aw[xi][x]) < 1e-10]
        act_lags = sorted({xi % n for xi in range(-(delta - 1), delta)})
        z_act = [(xi, x) for xi in act_lags for x in range(n) if abs(Aw[xi][x]) < 1e-10]
        exp_plus = z_star_plus(n, delta)
        exp_act = z_star_act(n, delta)
        require(len(z_plus) == exp_plus, f"Regime 2 |Z_+|={len(z_plus)} != {exp_plus} at (n={n}, delta={delta})")
        require(len(z_act) == exp_act, f"Regime 2 |Z_act|={len(z_act)} != {exp_act} at (n={n}, delta={delta})")
        f = [2.0 + 0j if j % 2 == 0 else 1.0 + 0j for j in range(n)]
        g = [1.0 + 0j if j % 2 == 0 else 2.0 + 0j for j in range(n)]
        require(not is_equivalent(f, g), "Expected inequivalent signals")
        If, Ig = stft_intensities(f, w), stft_intensities(g, w)
        diff = max(abs(If[i][j] - Ig[i][j]) for i in range(n) for j in range(n))
        require(diff < 1e-10, f"Regime 2 STFT diff={diff} at (n={n}, delta={delta})")

    # Regime 3: n odd, gcd(delta - 1, n) > 1 (Blaschke-flipped Fejer-Riesz chirped windows)
    for n, delta, p in [(9, 4, 3), (15, 7, 3), (21, 10, 3), (15, 6, 5), (25, 11, 5), (21, 8, 7), (35, 16, 5), (45, 16, 3)]:
        require(lpf(math.gcd(delta - 1, n)) == p, f"Wrong smallest prime for (n={n}, delta={delta})")
        w, r = build_blaschke_chirp_window(n, delta, p, beta=0.08, eps=0.2)
        require(all(abs(r[j]) > 1e-10 for j in range(delta)), f"Zero entry in support at (n={n}, delta={delta})")
        # Verify exact aperiodic autocorrelation vanishing for all p \nmid xi
        for xi in range(1, delta):
            if xi % p != 0:
                R_xi = sum(r[m] * r[m + xi] for m in range(delta - xi))
                require(abs(R_xi) < 1e-14, f"Blaschke autocorrelation nonzero: R({xi})={R_xi}")
        Aw = window_ambiguity(w)
        z_plus = [(xi, x) for xi in range(delta) for x in range(n) if abs(Aw[xi][x]) < 1e-11]
        act_lags = sorted({xi % n for xi in range(-(delta - 1), delta)})
        z_act = [(xi, x) for xi in act_lags for x in range(n) if abs(Aw[xi][x]) < 1e-11]
        exp_plus = z_star_plus(n, delta)
        exp_act = z_star_act(n, delta)
        require(len(z_plus) == exp_plus, f"Regime 3 |Z_+|={len(z_plus)} != {exp_plus} at (n={n}, delta={delta})")
        require(len(z_act) == exp_act, f"Regime 3 |Z_act|={len(z_act)} != {exp_act} at (n={n}, delta={delta})")
        # Check exact zero set Z^(p)
        exp_set = {(xi, (xi * (n // p)) % n) for xi in range(delta) if xi % p != 0}
        require(set(z_plus) == exp_set, f"Zero set mismatch at (n={n}, delta={delta})")
        # Check explicit ambiguity pair f, g
        zp = cmath.exp(2j * math.pi / p)
        f = [zp ** (((j * (j - 1) // 2)) % p) for j in range(n)]
        g = [zp ** (((j * (j + 1) // 2)) % p) for j in range(n)]
        require(not is_equivalent(f, g), "Expected inequivalent chirp pair")
        If, Ig = stft_intensities(f, w), stft_intensities(g, w)
        diff = max(abs(If[i][j] - Ig[i][j]) for i in range(n) for j in range(n))
        require(diff < 1e-10, f"Regime 3 STFT diff={diff} at (n={n}, delta={delta})")
    print("[PASS] Theorem 1(2): Exact realizable sharpness across all 3 regimes (even-odd, even-even, odd-composite).")


def test_theorem2_full_support():
    for n in [3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 25]:
        p = lpf(n)
        m = n // p
        c = [math.sqrt(2.0) if t == 0 else 1.0 for t in range(m)]
        r_hat = [
            c[k % m] * cmath.exp(1j * (0.71 * k * k + 0.13 * k * k * k + 0.29 * k))
            for k in range(n)
        ]
        r = idft(r_hat)
        if p == 2:
            w = r
            f = [1.0 + 0j for _ in range(n)]
            g = [1.0 + 0j if j % 2 == 0 else -1.0 + 0j for j in range(n)]
            exp_set = {(xi, 0) for xi in range(n) if xi % 2 != 0}
        else:
            zp = cmath.exp(2j * math.pi / p)
            w = [r[j] * (zp ** ((-(j * (j - 1) // 2)) % p)) for j in range(n)]
            f = [zp ** (((j * (j - 1) // 2)) % p) for j in range(n)]
            g = [zp ** (((j * (j + 1) // 2)) % p) for j in range(n)]
            exp_set = {(xi, (xi * m) % n) for xi in range(n) if xi % p != 0}
        Aw = window_ambiguity(w)
        z_all = {(xi, x) for xi in range(n) for x in range(n) if abs(Aw[xi][x]) < 1e-10}
        exp_cnt = (p - 1) * n // p
        require(len(z_all) == exp_cnt and z_all == exp_set,
                f"Theorem 2 zero set mismatch at n={n} (p={p}): got {len(z_all)}, exp {exp_cnt}")
        require(not is_equivalent(f, g), "Expected inequivalent pair for Theorem 2")
        If, Ig = stft_intensities(f, w), stft_intensities(g, w)
        diff = max(abs(If[i][j] - Ig[i][j]) for i in range(n) for j in range(n))
        require(diff < 1e-10, f"Theorem 2 STFT diff={diff} at n={n}")
    print("[PASS] Theorem 2: Exact full-support threshold z*_all(n) = (p-1)/p * n verified for n in {3..25}.")


def recover_symmetric_window(n, delta, w, I):
    """Closed-form recovery of generic f in (C^*)^n from a generic symmetric window (Theorem 3)."""
    W = wdd_transform(I)
    Aw = window_ambiguity(w)

    def partial_diag(xi):
        # Set missing x = n/2 mode to 0, recover diagonal up to c * (-1)^j
        Af = [0j if x == n // 2 else W[xi][x] / Aw[xi][x].conjugate() for x in range(n)]
        return idft(Af)

    def full_diag(xi):
        Af = [W[xi][x] / Aw[xi][x].conjugate() for x in range(n)]
        return idft(Af)

    if delta % 2 == 1:
        # delta >= 3 odd: xi = 0 and xi = 2 are full; xi = 1 misses only x = n/2
        d0 = full_diag(0)
        d2 = full_diag(2)
        d1_part = partial_diag(1)
        mags = [math.sqrt(max(0.0, d0[j].real)) for j in range(n)]
        # Reconstruct even phases (starting at j=0) and odd phases (starting at j=1)
        f_tilde = [0j] * n
        f_tilde[0] = complex(mags[0], 0.0)
        f_tilde[1] = complex(mags[1], 0.0)
        for k in range(1, n // 2):
            # d2[2k] = f[2k] * conj(f[2k - 2]) => f[2k] = d2[2k] / conj(f[2k - 2])
            f_tilde[2 * k] = d2[2 * k] / f_tilde[2 * k - 2].conjugate()
            f_tilde[2 * k + 1] = d2[2 * k + 1] / f_tilde[2 * k - 1].conjugate()
        # Now true f has f[2k] = f_tilde[2k], f[2k+1] = e^{i phi} f_tilde[2k+1]
        # On xi = 1: d1[2k] = e^{-i phi} u_k, d1[2k+1] = e^{+i phi} v_k
        u = [f_tilde[2 * k] * f_tilde[(2 * k - 1) % n].conjugate() for k in range(n // 2)]
        v = [f_tilde[2 * k + 1] * f_tilde[2 * k].conjugate() for k in range(n // 2)]
        # Find pair with largest |u[k] - u[k']| or |v[k] - v[k']|
        best_u = max(((abs(u[a] - u[b]), a, b) for a in range(n // 2) for b in range(a + 1, n // 2)), default=(0.0, 0, 0))
        best_v = max(((abs(v[a] - v[b]), a, b) for a in range(n // 2) for b in range(a + 1, n // 2)), default=(0.0, 0, 0))
        if best_u[0] >= best_v[0] and best_u[0] > 1e-10:
            _, a, b = best_u
            emiphi = (d1_part[2 * a] - d1_part[2 * b]) / (u[a] - u[b])
            ephi = emiphi.conjugate() / abs(emiphi)
        else:
            require(best_v[0] > 1e-10, "Signal lies on exceptional locus (constant u and v)")
            _, a, b = best_v
            ephi = (d1_part[2 * a + 1] - d1_part[2 * b + 1]) / (v[a] - v[b])
            ephi = ephi / abs(ephi)
        return [f_tilde[j] if j % 2 == 0 else ephi * f_tilde[j] for j in range(n)]
    else:
        # delta >= 2 even: xi = 1 is full; xi = 0 misses only x = n/2
        d1 = full_diag(1)
        d0_part = partial_diag(0)
        # Fix f_tilde[0] = 1.0, propagate via d1[j] = f[j] * conj(f[j - 1])
        f_tilde = [0j] * n
        f_tilde[0] = 1.0 + 0j
        for j in range(1, n):
            f_tilde[j] = d1[j] / f_tilde[j - 1].conjugate()
        # True f has f[2k] = t * f_tilde[2k], f[2k+1] = t^{-1} * f_tilde[2k+1]
        r2_even = [abs(f_tilde[2 * k]) ** 2 for k in range(n // 2)]
        r2_odd = [abs(f_tilde[2 * k + 1]) ** 2 for k in range(n // 2)]
        best_e = max(((abs(r2_even[a] - r2_even[b]), a, b) for a in range(n // 2) for b in range(a + 1, n // 2)), default=(0.0, 0, 0))
        best_o = max(((abs(r2_odd[a] - r2_odd[b]), a, b) for a in range(n // 2) for b in range(a + 1, n // 2)), default=(0.0, 0, 0))
        if best_e[0] >= best_o[0] and best_e[0] > 1e-10:
            _, a, b = best_e
            t2 = ((d0_part[2 * a] - d0_part[2 * b]).real) / (r2_even[a] - r2_even[b])
            t = math.sqrt(t2)
        else:
            require(best_o[0] > 1e-10, "Signal lies on constant-alternating-amplitude locus")
            _, a, b = best_o
            tm2 = ((d0_part[2 * a + 1] - d0_part[2 * b + 1]).real) / (r2_odd[a] - r2_odd[b])
            t = 1.0 / math.sqrt(tm2)
        return [t * f_tilde[j] if j % 2 == 0 else (1.0 / t) * f_tilde[j] for j in range(n)]


def test_theorem3_symmetric_classification():
    rng = random.Random(31415)
    # 1. Generic non-vanishing signals recovered cleanly in closed form for symmetric windows
    for n, delta in [(8, 2), (8, 3), (10, 4), (12, 5), (14, 6), (16, 7)]:
        w = build_symmetric_window(n, delta)
        f = [cmath.exp(1j * rng.uniform(0, 2 * math.pi)) * rng.uniform(0.5, 2.5) for _ in range(n)]
        I = stft_intensities(f, w)
        f_rec = recover_symmetric_window(n, delta, w, I)
        err = phase_align_error(f, f_rec)
        require(err < 1e-10, f"Theorem 3 recovery failed at (n={n}, delta={delta}): err={err}")

    # 2. General 2-alternating exponential ambiguities for delta >= 3 odd
    n, delta = 12, 5
    w = build_symmetric_window(n, delta)
    A, B, g0, g1, m = 1.7, 0.9, 0.3, 1.1, 2
    alpha = 4.0 * math.pi * m / n
    f = [
        A * cmath.exp(1j * (g0 + alpha * (j // 2))) if j % 2 == 0
        else B * cmath.exp(1j * (g1 + alpha * (j // 2)))
        for j in range(n)
    ]
    ephi = cmath.exp(1j * (2 * g0 - 2 * g1 + alpha))
    require(abs(ephi - 1.0) > 1e-3, "Expected nontrivial phase")
    g = [f[j] if j % 2 == 0 else ephi * f[j] for j in range(n)]
    require(not is_equivalent(f, g), "Expected inequivalent odd-delta 2-alt pair")
    If, Ig = stft_intensities(f, w), stft_intensities(g, w)
    require(max(abs(If[i][j] - Ig[i][j]) for i in range(n) for j in range(n)) < 1e-10,
            "Odd-delta 2-alt ambiguity failed")
    Ff = dft(f)
    supp_f = {k for k in range(n) if abs(Ff[k]) > 1e-10}
    require(supp_f == {m, m + n // 2}, f"Expected antipodal support {{{m},{m+n//2}}}, got {supp_f}")

    # 3. General 2-alternating exponential ambiguities for delta >= 4 even
    n, delta = 12, 4
    w = build_symmetric_window(n, delta)
    g_even = [(B / A) * f[j] if j % 2 == 0 else (A / B) * f[j] for j in range(n)]
    require(not is_equivalent(f, g_even), "Expected inequivalent even-delta 2-alt pair")
    If, Ig = stft_intensities(f, w), stft_intensities(g_even, w)
    require(max(abs(If[i][j] - Ig[i][j]) for i in range(n) for j in range(n)) < 1e-10,
            "Even-delta 2-alt ambiguity failed")

    # 4. Subtle delta = 2 vs delta = 4 split: constant alternating amplitudes with ARBITRARY phases!
    n = 10
    A, B = 2.3, 0.8
    f_arb = [
        (A if j % 2 == 0 else B) * cmath.exp(1j * rng.uniform(0, 2 * math.pi))
        for j in range(n)
    ]
    g_arb = [(B / A) * f_arb[j] if j % 2 == 0 else (A / B) * f_arb[j] for j in range(n)]
    require(not is_equivalent(f_arb, g_arb), "Expected inequivalent delta=2 pair")
    w2 = build_symmetric_window(n, 2)
    If2, Ig2 = stft_intensities(f_arb, w2), stft_intensities(g_arb, w2)
    diff2 = max(abs(If2[i][j] - Ig2[i][j]) for i in range(n) for j in range(n))
    require(diff2 < 1e-10, f"delta=2 arbitrary-phase ambiguity failed: diff={diff2}")
    # Confirm delta = 4 distinguishes the exact same pair!
    w4 = build_symmetric_window(n, 4)
    If4, Ig4 = stft_intensities(f_arb, w4), stft_intensities(g_arb, w4)
    diff4 = max(abs(If4[i][j] - Ig4[i][j]) for i in range(n) for j in range(n))
    require(diff4 > 1e-2, f"Expected delta=4 to distinguish non-exponential pair, diff={diff4}")
    print("[PASS] Theorem 3: Symmetric-window classification, closed-form SC recovery, and delta=2 vs delta>=4 split.")


def test_theorem4_bandlimit():
    rng = random.Random(271828)
    for n, delta in [(8, 2), (8, 3), (10, 4), (12, 5), (14, 6)]:
        w = build_symmetric_window(n, delta)
        # B = n // 2: antipodal-free frequency support [0, ..., n/2 - 1]
        B = n // 2
        f_hat = [complex(rng.uniform(-2, 2), rng.uniform(-2, 2)) if k < B else 0j for k in range(n)]
        # Add DC offset to ensure f is non-vanishing
        f = idft(f_hat)
        shift_c = max(abs(x) for x in f) + 1.5
        f_hat[0] += shift_c * math.sqrt(n)
        f = idft(f_hat)
        require(all(abs(x) > 0.4 for x in f), "Band-limited signal should be non-vanishing")

        # Verify Perlmutter's duality identity and exact vanishing of F[f o S_xi conj(f)]_{n/2}
        omega = cmath.exp(2j * math.pi / n)
        for xi in range(n):
            Af = dft(hadamard(f, shift(conj_vec(f), xi)))
            require(abs(Af[n // 2]) < 1e-10,
                    f"Expected zero Nyquist ambiguity mode for B=n/2 at (n={n}, xi={xi}): {abs(Af[n//2])}")
            for x in range(n):
                dual = (1.0 / math.sqrt(n)) * sum(
                    f_hat[(k + x) % n] * f_hat[k].conjugate() * (omega ** (k * xi))
                    for k in range(n)
                )
                require(abs(Af[x] - dual) < 1e-10, f"Perlmutter duality mismatch at (n={n}, xi={xi}, x={x})")

        # Recover f directly via WDD setting missing x = n/2 mode to 0!
        I = stft_intensities(f, w)
        W = wdd_transform(I)
        Aw = window_ambiguity(w)
        diags = {}
        for xi in range(delta):
            Af_xi = [0j if abs(Aw[xi][x]) < 1e-10 else W[xi][x] / Aw[xi][x].conjugate() for x in range(n)]
            diags[xi] = idft(Af_xi)
        f_rec = recover_from_full_diagonals(n, diags)
        err = phase_align_error(f, f_rec)
        require(err < 1e-10, f"Band-limited WDD recovery failed at (n={n}, delta={delta}): err={err}")

        # Sharpness at B = n // 2 + 1: antipodal pair {0, n/2} fails uniqueness!
        if delta % 2 == 1:
            f_bad = [1.0 + 0j if j % 2 == 0 else 1j for j in range(n)]
            g_bad = [1.0 + 0j if j % 2 == 0 else -1j for j in range(n)]
        else:
            f_bad = [2.0 + 0j if j % 2 == 0 else 1.0 + 0j for j in range(n)]
            g_bad = [1.0 + 0j if j % 2 == 0 else 2.0 + 0j for j in range(n)]
        Ff_bad = dft(f_bad)
        Fg_bad = dft(g_bad)
        require(all(abs(Ff_bad[k]) < 1e-10 and abs(Fg_bad[k]) < 1e-10 for k in range(n // 2 + 1, n)),
                "Counterexample not (n/2 + 1)-band-limited")
        If_b, Ig_b = stft_intensities(f_bad, w), stft_intensities(g_bad, w)
        diff_b = max(abs(If_b[i][j] - Ig_b[i][j]) for i in range(n) for j in range(n))
        require(diff_b < 1e-10 and not is_equivalent(f_bad, g_bad),
                f"Sharpness at B=n/2+1 failed for (n={n}, delta={delta})")
    print("[PASS] Theorem 4: Perlmutter duality, unique recovery for B <= n/2, and sharp ambiguity at B = n/2 + 1.")


def main():
    test_lemma1()
    test_theorem1_uniqueness_and_recovery()
    test_theorem1_sharpness()
    test_theorem2_full_support()
    test_theorem3_symmetric_classification()
    test_theorem4_bandlimit()
    print("ALL VERIFICATION CHECKS PASSED (EXIT 0).")


if __name__ == "__main__":
    main()
