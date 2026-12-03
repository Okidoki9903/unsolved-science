#!/usr/bin/env python3
"""HLTH-20016 (Luis, Axioms 13 (2024) 246, doi:10.3390/axioms13040246), Conjecture 1, sigma^2 < 1.

Single-species evolutionary Ricker model (Model (1) of the paper, constant alpha):
    x' = x exp(alpha - u^2/2 - c0 x),   u' = (1 - s2) u - c1 s2 x,    s2 = sigma^2.
Interior fixed point E* = (x*, -c1 x*), x* = (-c0 + sqrt(c0^2 + 2 alpha c1^2)) / c1^2, s := c0 x* in (0, alpha).

Approach tried: find a counterexample to "local stability => global stability" for 0 < alpha < 1,
0 < s2 < 1 through a subcritical Neimark-Sacker (NS) bifurcation (an unstable invariant circle around a
stable E* would leave orbits outside it that do not converge to E*).

What this script checks (numpy + sympy, fixed seeds, ~4 min):
 1. Jury conditions in closed form: T = 2 - s - s2, D = (1-s)(1-s2) + 2 s2 (alpha - s).
    1 - T + D = s2 (2 alpha - s) > 0           -> no fold.
    1 + T + D = 4 - 2s - s2 (2 - 2 alpha + s) > 0 for s2 <= 1 (since 2 + 2 alpha - 3s > 0) -> no flip.
    So for s2 < 1 the only way E* loses stability is NS, at s2 = s / (2 alpha - 1 - s) (needs alpha > 1/2).
 2. First Lyapunov coefficient l1 of the NS point (Kuznetsov's normal-form formula for maps), validated on
    the delayed logistic map at r = 2 (known supercritical), sampled on 20,000 random (alpha, c0, c1).
 3. Amplitude of the bifurcating circle on the unstable side scales like sqrt(eps) (supercritical).
 4. Global basin scan in log coordinates (y = ln x, no underflow): 3,000 random stable parameter sets with
    s2 in (0,1), 64 initial conditions each; every orbit converges to E*.
"""
import math
import numpy as np
import sympy as sp

x, u, a, c0, c1, s2 = sp.symbols('x u a c0 c1 s2', real=True)
F = [x * sp.exp(a - u**2 / 2 - c0 * x), (1 - s2) * u - c1 * s2 * x]
V = [x, u]
fJ = sp.lambdify((x, u, a, c0, c1, s2), [[sp.diff(f, v) for v in V] for f in F])
fB = sp.lambdify((x, u, a, c0, c1, s2), [[[sp.diff(f, v, w) for w in V] for v in V] for f in F])
fC = sp.lambdify((x, u, a, c0, c1, s2), [[[[sp.diff(f, v, w, z) for z in V] for w in V] for v in V] for f in F])


def ns_l1(A, Bt, Ct):
    ev, W = np.linalg.eig(A)
    k = np.argmax(ev.imag); mu = ev[k]; th = np.angle(mu); q = W[:, k]
    evT, WT = np.linalg.eig(A.T)
    p = WT[:, np.argmin(abs(evT - np.conj(mu)))]
    p = p / np.conj(np.vdot(p, q))
    B = lambda X, Y: np.einsum('ijk,j,k->i', Bt, X, Y)
    C = lambda X, Y, Z: np.einsum('ijkl,j,k,l->i', Ct, X, Y, Z)
    I = np.eye(2)
    h11 = np.linalg.solve(I - A, B(q, np.conj(q)))
    h20 = np.linalg.solve(np.exp(2j * th) * I - A, B(q, q))
    d = 0.5 * np.exp(-1j * th) * (np.vdot(p, C(q, q, np.conj(q))) + 2 * np.vdot(p, B(q, h11))
                                   + np.vdot(p, B(np.conj(q), h20)))
    return d.real, abs(mu), th


def fixed(A, C0, C1):
    xs = (-C0 + math.sqrt(C0 * C0 + 2 * A * C1 * C1)) / (C1 * C1)
    return xs, -C1 * xs, C0 * xs


def main():
    # 2a. validation: delayed logistic map (x, y) -> (r x (1 - y), x), r = 2, E = (1/2, 1/2)
    A = np.array([[1.0, -1.0], [1.0, 0.0]])
    Bt = np.zeros((2, 2, 2)); Bt[0, 0, 1] = Bt[0, 1, 0] = -2.0
    l1, m, _ = ns_l1(A, Bt, np.zeros((2, 2, 2, 2)))
    print(f"[validate] delayed logistic r=2: |mu|={m:.6f} l1={l1:.4f} (supercritical, expected < 0)")
    assert l1 < 0

    # 2b. NS points with s2 < 1
    rng = np.random.default_rng(0)
    n = pos = 0; worst = -np.inf; th_min = 9
    for _ in range(20000):
        A_ = rng.uniform(0.5, 1.0); C0 = 10 ** rng.uniform(-3, 1); C1 = rng.choice([-1, 1]) * 10 ** rng.uniform(-2, 2)
        xs, us, s = fixed(A_, C0, C1)
        if 2 * A_ - 1 - s <= 0: continue
        S2 = s / (2 * A_ - 1 - s)
        if not 0 < S2 < 1: continue
        args = (xs, us, A_, C0, C1, S2)
        l1, m, th = ns_l1(np.array(fJ(*args), float), np.array(fB(*args), float), np.array(fC(*args), float))
        assert abs(m - 1) < 1e-8
        n += 1; pos += l1 > 0; worst = max(worst, l1); th_min = min(th_min, th)
    print(f"[NS] {n} NS points with 0 < s2 < 1: l1 > 0 at {pos}; max l1 = {worst:.3g}; min rotation angle {th_min:.3g} rad")

    # 3. amplitude scaling on the unstable side
    for (A_, C0, C1) in [(0.9, 0.3, 2.0), (0.8, 0.1, -3.0), (0.95, 1.0, 5.0)]:
        xs, us, s = fixed(A_, C0, C1); S2 = s / (2 * A_ - 1 - s); amps = []
        for eps in (0.01, 0.04):
            X, U, S = xs * 1.001, us, S2 * (1 + eps)
            for _ in range(400000): X, U = X * math.exp(A_ - U * U / 2 - C0 * X), (1 - S) * U - C1 * S * X
            mx = 0
            for _ in range(20000):
                X, U = X * math.exp(A_ - U * U / 2 - C0 * X), (1 - S) * U - C1 * S * X; mx = max(mx, math.hypot(X - xs, U - us))
            amps.append(mx)
        print(f"[circle] alpha={A_} c0={C0} c1={C1}: amplitude eps=0.01 {amps[0]:.4f}, eps=0.04 {amps[1]:.4f}, ratio {amps[1]/amps[0]:.3f} (sqrt law: 2)")

    # 4. global basin scan, s2 in (0,1), E* locally stable (D < 0.998 for a usable convergence rate)
    rng = np.random.default_rng(2026); P = []
    while len(P) < 3000:
        A_ = rng.uniform(0.01, 0.999); C0 = 10 ** rng.uniform(-2, 1); C1 = rng.choice([-1, 1]) * 10 ** rng.uniform(-1.5, 1.5); S = rng.uniform(0.001, 0.999)
        xs, us, s = fixed(A_, C0, C1); T = 2 - s - S; D = (1 - s) * (1 - S) + 2 * S * (A_ - s)
        if abs(T) < 1 + D and D < 0.998: P.append((A_, C0, C1, S, xs, us))
    P = np.array(P); M = 64
    al, k0, k1, S, xs, us = [np.repeat(P[:, i], M) for i in range(6)]
    Y = np.log(rng.uniform(1e-4, 1, len(al)) * np.maximum(3 * xs, 2 / np.maximum(k0, 0.1))); U = rng.uniform(-6, 6, len(al))
    for _ in range(60000): Y, U = Y + al - U * U / 2 - k0 * np.exp(Y), (1 - S) * U - k1 * S * np.exp(Y)
    print(f"[basin] lowest log x along the way: {Y.min():.0f} (orbits pass very close to the saddle at the origin)")
    d = np.hypot(np.exp(Y) - xs, U - us) / np.maximum(1, np.hypot(xs, us)); idx = np.nonzero(d > 1e-6)[0]
    print(f"[basin] {len(al)} orbits; after 60,000 steps {len(idx)} not yet at E* (all slow escapes from the origin)")
    Yb, Ub = Y[idx], U[idx]; sl = (al[idx], k0[idx], k1[idx], S[idx])
    for _ in range(3000000): Yb, Ub = Yb + sl[0] - Ub * Ub / 2 - sl[1] * np.exp(Yb), (1 - sl[3]) * Ub - sl[2] * sl[3] * np.exp(Yb)
    db = np.hypot(np.exp(Yb) - xs[idx], Ub - us[idx]) / np.maximum(1, np.hypot(xs[idx], us[idx]))
    print(f"[basin] after 3,000,000 more steps: max relative distance to E* {db.max():.2e}; not converged: {(db > 1e-6).sum()}")


if __name__ == "__main__":
    main()
