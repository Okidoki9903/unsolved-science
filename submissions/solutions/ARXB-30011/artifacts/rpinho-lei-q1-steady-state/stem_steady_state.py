"""ARXB-30011, Question 1 (Lei 2019, arXiv:1908.07048, Section 5.1): existence and
uniqueness of the positive steady state of the heterogeneous stem cell model (18),
finite-state version, with proliferation rate beta(Qhat, x) that depends on the
epigenetic state x.

Model (n epigenetic states, delay omitted as in (18)):
    dQ_i/dt = -(beta_i(s) + kappa_i) Q_i + 2 sum_j p_ij e_j beta_j(s) Q_j,
    s = Qhat = sum_j zeta_j Q_j,   e_j = exp(-mu_j),   sum_i p_ij = 1.

Theorem checked here (proof in proof.md): put
    T(s)_ij = 2 p_ij e_j beta_j(s) / (beta_j(s) + kappa_j).
A nonzero steady state with Qhat = s exists iff rho(T(s)) = 1 (u = (beta+kappa) Q is
its Perron vector). If P is irreducible and each beta_j is nonincreasing in s, every
entry of T(s) is nonincreasing, so rho(T(s)) is nonincreasing (strictly, if some
beta_j with kappa_j > 0 is strictly decreasing). Hence at most one positive steady
state, and one exists iff rho(T(0)) > 1 > lim_{s->inf} rho(T(s)).

The script asserts (exit 0 = every check passes):
  A. on 3000 seeded random instances (n = 2..6, state-dependent Hill-type beta with its
     own threshold, Hill exponent, baseline; random irreducible P; random kappa, mu, zeta):
     sign(lambda_max(M(s))) == sign(rho(T(s)) - 1) on a grid, rho(T(s)) nonincreasing,
     lambda_max(M(s)) changes sign at most once, the existence criterion predicts it,
     and the computed steady state solves the equations with a positive vector.
  B. an exact (Fraction) counterexample showing irreducibility is needed: with
     p(x,y) = delta(x-y) (P = I) there are two distinct nonzero steady states.
  C. the paper's own 1-D example, (14)-(16) with a Beta inheritance kernel, discretised
     on 120 states: one root of rho(T(s)) = 1, and the ODE converges to it.
  D. an exact (Fraction) counterexample to STABILITY: 2 states, irreducible P, the unique
     positive steady state Q* = (7/15, 8/15), Qhat* = 1, has Jacobian trace 83/560 > 0 and
     det 3/1400 > 0, so it is linearly unstable; ODE runs from two starts approach the
     same periodic orbit (Qhat between about 0.295 and 3.233, period about 1355).
It also records, without asserting: the Jacobian's largest real part at each steady state
of part A, ODE convergence from random starts (part A), and E. a 3000-instance sweep with
Hill exponent 1 (the paper's Michaelis-Menten form (15)), where no unstable steady state
was found.
"""
import json
import math
import sys
from fractions import Fraction

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from scipy.special import betaln

SEED = 20191908
S_MAX = 1e6


def spectral_abscissa(A):
    return float(np.max(np.linalg.eigvals(A).real))


def spectral_radius(A):
    return float(np.max(np.abs(np.linalg.eigvals(A))))


class Model:
    def __init__(self, c, theta, m, b, kappa, e, P, zeta):
        self.c, self.theta, self.m, self.b = c, theta, m, b
        self.kappa, self.e, self.P, self.zeta = kappa, e, P, zeta
        self.n = len(c)

    def beta(self, s):
        r = (s / self.theta) ** self.m
        return self.c / (1.0 + r) + self.b

    def dbeta(self, s):
        if s <= 0:
            return np.where(self.m == 1, -self.c / self.theta, 0.0)
        r = (s / self.theta) ** self.m
        return -self.c * self.m * r / (s * (1.0 + r) ** 2)

    def M(self, s):
        bt = self.beta(s)
        return 2.0 * self.P * (self.e * bt)[None, :] - np.diag(bt + self.kappa)

    def T(self, s):
        bt = self.beta(s)
        return 2.0 * self.P * (self.e * bt / (bt + self.kappa))[None, :]

    def rhs(self, t, Q):
        return self.M(float(self.zeta @ Q)) @ Q

    def jacobian(self, Q):
        s = float(self.zeta @ Q)
        dM = 2.0 * self.P * (self.e * self.dbeta(s))[None, :] - np.diag(self.dbeta(s))
        return self.M(s) + np.outer(dM @ Q, self.zeta)


def is_irreducible(P):
    n = len(P)
    A = (P > 0).astype(float) + np.eye(n)
    R = np.linalg.matrix_power(A, n - 1)
    return bool(np.all(R > 0))


def random_model(rng):
    n = int(rng.integers(2, 7))
    c = rng.uniform(0.0, 20.0, n) * (rng.random(n) < 0.85)
    c[rng.integers(n)] = rng.uniform(0.5, 20.0)  # at least one strictly decreasing beta_j
    theta = np.exp(rng.uniform(-3, 3, n))
    m = rng.integers(1, 7, n).astype(float)
    b = rng.uniform(0.0, 0.5, n) * (rng.random(n) < 0.5) + 1e-3
    kappa = rng.uniform(0.01, 1.0, n)
    e = np.exp(-rng.uniform(0.0, 1.5, n))
    while True:
        P = rng.dirichlet(np.ones(n) * rng.choice([0.2, 0.5, 1.0, 3.0]), size=n).T
        if rng.random() < 0.4:  # sparse kernels: a cycle plus a few random edges
            mask = rng.random((n, n)) < 0.2
            perm = rng.permutation(n)
            for k in range(n):
                mask[perm[(k + 1) % n], perm[k]] = True
            P = P * mask
            P = P / P.sum(0, keepdims=True)
        if is_irreducible(P):
            break
    zeta = np.exp(rng.uniform(-2, 2, n))
    return Model(c, theta, m, b, kappa, e, P, zeta)


def steady_state(model):
    """Return (s*, Q*) or None, by the criterion rho(T(0)) > 1 > rho(T(inf))."""
    f = lambda s: spectral_abscissa(model.M(s))
    if f(0.0) <= 0 or f(S_MAX) >= 0:
        return None
    s = brentq(f, 0.0, S_MAX, xtol=1e-13, rtol=1e-14, maxiter=500)
    w, V = np.linalg.eig(model.M(s))
    v = V[:, int(np.argmax(w.real))].real
    v = v / v[np.argmax(np.abs(v))]
    Q = v * s / float(model.zeta @ v)
    return s, Q


def part_a(rng, n_instances=3000):
    grid = np.concatenate([[0.0], np.logspace(-4, math.log10(S_MAX), 240)])
    stats = dict(instances=0, with_positive_steady_state=0, sign_mismatches=0,
                 rho_increases=0, multiple_sign_changes=0, criterion_mismatches=0,
                 residual_failures=0, nonpositive_vectors=0,
                 jacobian_max_real_part_max=-math.inf, unstable_steady_states=0,
                 ode_runs=0, ode_converged=0)
    for it in range(n_instances):
        model = random_model(rng)
        stats["instances"] += 1
        lam = np.array([spectral_abscissa(model.M(s)) for s in grid])
        rho = np.array([spectral_radius(model.T(s)) for s in grid])
        scale = 1e-9 * np.maximum(1.0, np.abs(np.diag(model.M(0.0))).max())
        ok = np.abs(lam) > scale
        if np.any(np.sign(lam[ok]) != np.sign(rho[ok] - 1.0)):
            stats["sign_mismatches"] += 1
        if np.any(np.diff(rho) > 1e-10 * np.maximum(1.0, rho[:-1])):
            stats["rho_increases"] += 1
        sg = np.sign(lam[ok])
        changes = int(np.sum(sg[1:] != sg[:-1]))
        if changes > 1:
            stats["multiple_sign_changes"] += 1
        predicted = rho[0] > 1.0 and spectral_radius(model.T(S_MAX)) < 1.0
        res = steady_state(model)
        if predicted != (res is not None) or (res is not None and changes != 1 and changes != 0):
            stats["criterion_mismatches"] += 1
        if res is None:
            continue
        stats["with_positive_steady_state"] += 1
        s, Q = res
        if np.min(Q) <= 0:
            stats["nonpositive_vectors"] += 1
        r = model.rhs(0.0, Q)
        if np.max(np.abs(r)) > 1e-7 * max(1.0, np.max(np.abs(model.M(s))) * np.max(Q)):
            stats["residual_failures"] += 1
        J = model.jacobian(Q)
        mr = spectral_abscissa(J) / max(1.0, float(np.max(np.abs(np.linalg.eigvals(J)))))
        stats["jacobian_max_real_part_max"] = max(stats["jacobian_max_real_part_max"], mr)
        if mr > 1e-9:
            stats["unstable_steady_states"] += 1
        if it % 10 == 0:  # ODE from random positive starts (evidence, not asserted)
            for _ in range(2):
                Q0 = Q * np.exp(rng.uniform(-3, 3, model.n))
                rate = max(1.0, np.max(np.abs(model.M(0.0))))
                sol = solve_ivp(model.rhs, (0, 4000.0 / min(1.0, model.kappa.min())), Q0,
                                method="LSODA", rtol=1e-9, atol=1e-12 * max(1.0, Q.max()))
                stats["ode_runs"] += 1
                if np.max(np.abs(sol.y[:, -1] - Q)) <= 1e-4 * max(1.0, Q.max()):
                    stats["ode_converged"] += 1
    return stats


def part_b():
    """P = I (p(x,y) = delta(x-y)): two distinct nonzero steady states, exact arithmetic."""
    c = [Fraction(3), Fraction(5)]
    kappa = [Fraction(1), Fraction(1)]
    e = [Fraction(1), Fraction(1)]
    zeta = [Fraction(1), Fraction(1)]
    beta = lambda s, i: c[i] / (1 + s)  # theta = 1, Hill exponent 1, decreasing

    def rhs(Q):
        s = sum(z * q for z, q in zip(zeta, Q))
        return [-(beta(s, i) + kappa[i]) * Q[i] + 2 * e[i] * beta(s, i) * Q[i] for i in range(2)]

    states = [[Fraction(2), Fraction(0)], [Fraction(0), Fraction(4)]]
    assert all(all(x == 0 for x in rhs(Q)) for Q in states)
    assert states[0] != states[1]
    return {"P": "identity (p(x,y)=delta(x-y), reducible)", "beta_i(s)": "c_i/(1+s), c=(3,5)",
            "kappa": [1, 1], "mu": [0, 0], "zeta": [1, 1],
            "steady_states_exact": [[str(x) for x in Q] for Q in states]}


def part_c():
    """Paper's 1-D example (14)-(16), Beta inheritance kernel, 120-point midpoint rule.
    Parameters are illustrative (the paper takes them from its ref. [22])."""
    N = 120
    x = (np.arange(N) + 0.5) / N
    beta_bar, a1, a2, a3, beta1, theta = 4.0, 0.2, 1.6, 1.5, 0.05, 1.0
    kappa0, b1 = 0.6, 1.4
    mu = 0.3
    g = (a1 * x + (a2 * x) ** 6) / (1 + (a3 * x) ** 6)
    kappa = kappa0 / (1 + (b1 * x) ** 6)
    phi = 0.1 + 0.8 * x  # mean daughter state, inside (0, 1)
    eta = 25.0 * np.ones(N)
    a, bb = eta * phi, eta * (1 - phi)
    logp = ((a - 1)[None, :] * np.log(x)[:, None] + (bb - 1)[None, :] * np.log(1 - x)[:, None]
            - betaln(a, bb)[None, :])
    P = np.exp(logp)
    P = P / P.sum(0, keepdims=True)  # column-stochastic, all entries > 0
    zeta = np.ones(N) / N  # Qhat = integral of Q over (0, 1)
    model = Model(beta_bar * g, theta * np.ones(N), np.ones(N), beta1 * np.ones(N),
                  kappa, np.exp(-mu) * np.ones(N), P, zeta)
    grid = np.concatenate([[0.0], np.logspace(-3, 6, 200)])
    rho = np.array([spectral_radius(model.T(s)) for s in grid])
    assert np.all(np.diff(rho) <= 1e-12)
    res = steady_state(model)
    assert res is not None
    s, Q = res
    assert np.min(Q) > 0
    Q0 = Q * np.exp(np.random.default_rng(SEED).uniform(-2, 2, N))
    sol = solve_ivp(model.rhs, (0, 3000.0), Q0, method="LSODA", rtol=1e-9, atol=1e-12)
    err = float(np.max(np.abs(sol.y[:, -1] - Q)) / Q.max())
    J = model.jacobian(Q)
    return {"states": N, "rho_T_at_0": float(rho[0]), "rho_T_at_1e6": float(rho[-1]),
            "Qhat_star": float(s), "ode_relative_error_at_t3000": err,
            "jacobian_spectral_abscissa": spectral_abscissa(J)}


def part_d():
    """Exact counterexample to stability: 2 states, irreducible P, unique positive steady
    state Qhat* = 1, Jacobian with trace > 0 and det > 0 (both eigenvalues in Re > 0).
    beta_1 = 1/2 (constant), beta_2(s) = 1/(1 + s^6), e = (1, 1/8), i.e. mu_2 = ln 8,
    p = [[1/2, 1/10], [1/2, 9/10]] (column j = mother state j), kappa = (1/70, 1/20), zeta = 1."""
    Fr = Fraction
    m = 6
    P = [[Fr(1, 2), Fr(1, 10)], [Fr(1, 2), Fr(9, 10)]]
    e = [Fr(1), Fr(1, 8)]
    kappa = [Fr(1, 70), Fr(1, 20)]
    beta = lambda s: [Fr(1, 2), 1 / (1 + s ** m)]
    dbeta = lambda s: [Fr(0), -m * s ** (m - 1) / (1 + s ** m) ** 2]

    def Mx(s):
        bt = beta(s)
        return [[2 * P[i][j] * e[j] * bt[j] - (bt[i] + kappa[i] if i == j else 0)
                 for j in range(2)] for i in range(2)]

    s = Fr(1)
    Q = [Fr(7, 15), Fr(8, 15)]
    M1 = Mx(s)
    assert sum(Q) == s and all(q > 0 for q in Q)
    assert all(sum(M1[i][j] * Q[j] for j in range(2)) == 0 for i in range(2))  # exact steady state
    db = dbeta(s)
    w = [sum((2 * P[i][j] * e[j] - (1 if i == j else 0)) * db[j] * Q[j] for j in range(2))
         for i in range(2)]
    J = [[M1[i][j] + w[i] for j in range(2)] for i in range(2)]  # zeta = (1, 1)
    tr = J[0][0] + J[1][1]
    det = J[0][0] * J[1][1] - J[0][1] * J[1][0]
    assert tr > 0 and det > 0  # both eigenvalues have positive real part: linearly unstable
    disc = tr * tr - 4 * det
    # uniqueness (theorem) also checked numerically for this instance
    model = Model(np.array([0.0, 1.0]), np.ones(2), np.array([6.0, 6.0]), np.array([0.5, 0.0]),
                  np.array([1 / 70, 1 / 20]), np.array([1.0, 1 / 8]),
                  np.array([[0.5, 0.1], [0.5, 0.9]]), np.ones(2))
    grid = np.concatenate([[0.0], np.logspace(-4, 6, 400)])
    rho = np.array([spectral_radius(model.T(x)) for x in grid])
    assert np.all(np.diff(rho) <= 1e-12) and rho[0] > 1 > rho[-1]
    # ODE from two starts: both approach the same periodic orbit (evidence, not a proof)
    t = np.linspace(15000.0, 20000.0, 200001)
    orbits = []
    for Q0 in (np.array([7 / 15, 8 / 15]) * 1.01, np.array([1.4, 0.1])):
        sol = solve_ivp(model.rhs, (0, 20000.0), Q0, method="LSODA", rtol=1e-10, atol=1e-13,
                        dense_output=True)
        sh = sol.sol(t).sum(0)
        x = sh - sh.mean()
        up = t[1:][(x[1:] > 0) & (x[:-1] <= 0)]
        orbits.append({"start": Q0.tolist(), "late_Qhat_min": float(sh.min()),
                       "late_Qhat_max": float(sh.max()),
                       "period_estimate": float(np.mean(np.diff(up))) if len(up) > 1 else None})
    assert all(o["late_Qhat_max"] - o["late_Qhat_min"] > 1.0 for o in orbits)
    return {"Qhat_star": "1", "Q_star_exact": ["7/15", "8/15"],
            "jacobian_exact": [[str(x) for x in row] for row in J],
            "trace_exact": str(tr), "det_exact": str(det), "discriminant_exact": str(disc),
            "eigenvalues_float": sorted(float(v) for v in np.linalg.eigvals(
                np.array([[float(x) for x in row] for row in J])).real),
            "rho_T_at_0": float(rho[0]), "rho_T_at_1e6": float(rho[-1]),
            "ode_orbits": orbits}


def part_e(rng, n_instances=3000):
    """Michaelis-Menten feedback (Hill exponent 1, the paper's form (15)): record whether any
    unstable steady state appears (evidence only)."""
    found, unstable, worst = 0, 0, -math.inf
    for _ in range(n_instances):
        model = random_model(rng)
        model.m = np.ones(model.n)
        res = steady_state(model)
        if res is None:
            continue
        found += 1
        J = model.jacobian(res[1])
        ev = np.linalg.eigvals(J)
        x = float(ev.real.max() / max(1.0, np.abs(ev).max()))
        worst = max(worst, x)
        unstable += x > 1e-9
    return {"instances": n_instances, "with_positive_steady_state": found,
            "unstable_steady_states": int(unstable), "max_normalised_real_part": worst}


def main():
    rng = np.random.default_rng(SEED)
    a = part_a(rng)
    b = part_b()
    c = part_c()
    d = part_d()
    e = part_e(np.random.default_rng(SEED + 1))
    out = {"seed": SEED, "part_a_random_instances": a, "part_b_reducible_counterexample": b,
           "part_c_paper_example_discretised": c, "part_d_unstable_unique_steady_state": d,
           "part_e_hill_exponent_1_sweep": e}
    with open("results.json", "w") as fh:
        json.dump(out, fh, indent=2, sort_keys=True)
    print(json.dumps(out, indent=2, sort_keys=True))
    for key in ("sign_mismatches", "rho_increases", "multiple_sign_changes",
                "criterion_mismatches", "residual_failures", "nonpositive_vectors"):
        assert a[key] == 0, key
    assert c["ode_relative_error_at_t3000"] < 1e-5
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
