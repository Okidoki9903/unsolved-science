"""HLTH-20024, Conjecture 3.6 (2016 numbering; Conjecture 3.1 in the 2012 survey).

Equation (3.9): x_{n+1} = x_n f(x_{n-1}) + h_n, h_n >= 0 p-periodic, sum h_n > 0.
Conjecture: the p-periodic solution is globally attracting for every p > 2.

This script searches for a counterexample with Pielou's f(t) = b/(1+t)
(the survey's own toy model) and fails to find one. Deterministic (fixed seeds),
numpy + scipy only, about 2 minutes on a laptop.

Parts:
  A. Multi-start Newton on the p-fold map T = T_{p-1} o ... o T_0, where
     T_j(x, y) = (y, y f(x) + h_j): count distinct p-cycles in (0, inf)^2 and
     their spectral radius.
  B. Forward iteration from 8 random initial states per case: do they all reach
     the same p-cycle?
  C. Check of the determinant lemma: along any p-cycle,
     det DT^p = prod_n x_n |f'(x_n)| = prod_n (f(x_n) - g'(x_n)), g(t) = t f(t),
     and this is < 1 whenever some h_j > 0 (proof in the dead-end JSON).
  D. Bounded Nelder-Mead minimisation of the normalised fold/flip margin
     min(1+det+tr, 1+det-tr)/(1-det) of DT^p for p = 3, 4, 6.
"""
import json, sys, warnings
warnings.filterwarnings("ignore")
import numpy as np
from scipy.optimize import fsolve, minimize

def T(b, h, z):
    x, y = z
    for hn in h:
        x, y = y, y * b / (1 + x) + hn
    return np.array([x, y])

def DT(b, h, z):
    x, y = z
    M = np.eye(2)
    for hn in h:
        M = np.array([[0.0, 1.0], [-y * b / (1 + x) ** 2, b / (1 + x)]]) @ M
        x, y = y, y * b / (1 + x) + hn
    return M

def orbit(b, h, z):
    xs = [z[0], z[1]]
    x, y = z
    for hn in h[:-1]:
        x, y = y, y * b / (1 + x) + hn
        xs.append(y)
    return np.array(xs[:len(h)])   # x_{-1}, x_0, ..., x_{p-2}: one full cycle of states

def newton_cycles(b, h, rng, starts=40):
    sols = []
    for _ in range(starts):
        z0 = b * 10 ** rng.uniform(-2, 1, 2)
        z, info, ier, _ = fsolve(lambda z: T(b, h, z) - z, z0,
                                 fprime=lambda z: DT(b, h, z) - np.eye(2),
                                 full_output=True, xtol=1e-14)
        if ier != 1 or (z <= 0).any():
            continue
        if np.abs(T(b, h, z) - z).max() > 1e-9 * (1 + np.abs(z).max()):
            continue
        if all(np.abs(z - s).max() > 1e-6 * (1 + np.abs(z).max()) for s in sols):
            sols.append(z)
    return sols

def simulate(b, h, rng, k=8, periods=4000):
    Z = b * 10 ** rng.uniform(-3, 1.5, (k, 2))
    x, y = Z[:, 0].copy(), Z[:, 1].copy()
    for _ in range(periods):
        for hn in h:
            x, y = y, y * b / (1 + x) + hn
    return np.stack([x, y], 1)

def main():
    rng = np.random.default_rng(20241130)
    cases, multi, unstable, sim_disagree, lemma_bad = 0, [], [], [], 0
    rho_max, det_max = 0.0, 0.0
    for _ in range(500):
        p = int(rng.integers(3, 13))
        b = float(10 ** rng.uniform(0.3, 3))
        h = b * 10 ** rng.uniform(-4, 1, p) * (rng.random(p) < rng.uniform(0.3, 1))
        if h.sum() == 0:
            h[int(rng.integers(p))] = 0.1 * b
        sols = newton_cycles(b, h, rng)
        if not sols:
            continue
        cases += 1
        if len(sols) > 1:
            multi.append((p, b, h.tolist(), [s.tolist() for s in sols]))
        z = sols[0]
        M = DT(b, h, z)
        rho = float(np.abs(np.linalg.eigvals(M)).max())
        rho_max = max(rho_max, rho)
        if rho >= 1:
            unstable.append((p, b, h.tolist(), z.tolist(), rho))
        # C: determinant lemma
        xs = orbit(b, h, z)
        lem = np.prod([(b / (1 + t)) - b / (1 + t) ** 2 for t in xs])  # f - g', g = b t/(1+t)
        d = float(np.linalg.det(M))
        det_max = max(det_max, d)
        if abs(lem - d) > 1e-8 * max(1, abs(d)) or d >= 1:
            lemma_bad += 1
        # B: forward iteration (only where convergence within the budget is expected)
        if rho < 0.995:
            E = simulate(b, h, rng)
            err = np.abs(E - z).max() / (1 + np.abs(z).max())
            if err > 1e-6:
                sim_disagree.append((p, b, h.tolist(), float(err), rho))
    out = {"part_A_cases_with_a_positive_p_cycle": cases,
           "part_A_cases_with_two_or_more_p_cycles": len(multi),
           "part_A_cases_with_unstable_p_cycle": len(unstable),
           "part_A_max_spectral_radius": rho_max,
           "part_B_cases_where_iteration_missed_the_cycle": len(sim_disagree),
           "part_C_lemma_mismatches_or_det_ge_1": lemma_bad,
           "part_C_max_det": det_max,
           "examples_multi": multi[:3], "examples_unstable": unstable[:3],
           "examples_sim": sim_disagree[:3]}
    # D: bounded margin minimisation, log10 b in [0.3, 5], log10(h_j/b) in [-4, 1.5]
    def cyc(b, h):
        z = np.array([b, b], float)
        for _ in range(300):
            z = T(b, h, z)
        return fsolve(lambda z: T(b, h, z) - z, z, fprime=lambda z: DT(b, h, z) - np.eye(2), xtol=1e-14)
    def obj(v, p):
        if v[0] < 0.3 or v[0] > 5 or (v[1:] < -4).any() or (v[1:] > 1.5).any():
            return 9.0
        b = 10 ** v[0]; h = b * 10 ** v[1:]
        z = cyc(b, h)
        if (z <= 0).any() or np.abs(T(b, h, z) - z).max() > 1e-8 * z.max():
            return 9.0
        M = DT(b, h, z); tr = np.trace(M); de = np.linalg.det(M)
        return float(min(1 + de + tr, 1 + de - tr) / (1 - de))
    margins = {}
    for p in (3, 4, 6):
        best = (9.0, None)
        for _ in range(6):
            v0 = np.r_[rng.uniform(0.5, 4), rng.uniform(-4, 1.5, p)]
            r = minimize(obj, v0, args=(p,), method="Nelder-Mead",
                         options={"maxiter": 2000, "xatol": 1e-6, "fatol": 1e-10})
            if r.fun < best[0]:
                best = (float(r.fun), r.x.round(4).tolist())
        margins[p] = {"min_normalised_margin": best[0], "at_log10_b_and_log10_h_over_b": best[1]}
    out["part_D_margins"] = margins
    print(json.dumps(out, indent=1))
    ok = not multi and not unstable and not sim_disagree and lemma_bad == 0
    print("NO COUNTEREXAMPLE FOUND" if ok else "CANDIDATE FOUND: inspect examples")
    return 0

if __name__ == "__main__":
    sys.exit(main())

# Output of this script (python -I rpinho-hlth20024-conj36-pielou-search.py), 2026-11-30:
# {
#  "part_A_cases_with_a_positive_p_cycle": 492,
#  "part_A_cases_with_two_or_more_p_cycles": 0,
#  "part_A_cases_with_unstable_p_cycle": 0,
#  "part_A_max_spectral_radius": 0.9980937391666098,
#  "part_B_cases_where_iteration_missed_the_cycle": 0,
#  "part_C_lemma_mismatches_or_det_ge_1": 0,
#  "part_C_max_det": 0.9958768484939474,
#  "examples_multi": [],
#  "examples_unstable": [],
#  "examples_sim": [],
#  "part_D_margins": {
#   "3": {
#    "min_normalised_margin": 0.00011331447248443048,
#    "at_log10_b_and_log10_h_over_b": [
#     4.9982,
#     -3.9996,
#     1.4954,
#     -4.0
#    ]
#   },
#   "4": {
#    "min_normalised_margin": 0.013590254501551775,
#    "at_log10_b_and_log10_h_over_b": [
#     2.2636,
#     -2.5599,
#     1.5,
#     -4.0,
#     1.5
#    ]
#   },
#   "6": {
#    "min_normalised_margin": 0.00039778535015806146,
#    "at_log10_b_and_log10_h_over_b": [
#     5.0,
#     -4.0,
#     -3.9359,
#     1.0093,
#     -2.6958,
#     -3.9999,
#     1.5
#    ]
#   }
#  }
# }
# NO COUNTEREXAMPLE FOUND
