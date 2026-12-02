"""Exact four-element comparison, after allowing arbitrary overall sample abundance."""

from fractions import Fraction as F
from itertools import combinations
import numpy as np
from scipy.optimize import linprog
from scipy.optimize import brentq

ELEMENTS = ("Fe", "Ti", "Cu", "Zn")


def solve_exact(equations, rhs):
    """Solve a compatible overdetermined system by rational row reduction."""
    n = len(equations[0])
    m = [
        list(map(F, row)) + [F(value)]
        for row, value in zip(equations, rhs, strict=True)
    ]
    pivot = 0
    positions = []
    for j in range(n):
        selected = next((i for i in range(pivot, len(m)) if m[i][j]), None)
        if selected is None:
            continue
        m[selected], m[pivot] = m[pivot], m[selected]
        m[pivot] = [x / m[pivot][j] for x in m[pivot]]
        for i in range(len(m)):
            if i != pivot and m[i][j]:
                multiple = m[i][j]
                m[i] = [x - multiple * y for x, y in zip(m[i], m[pivot])]
        positions.append(j)
        pivot += 1
    assert all(any(row[:-1]) or not row[-1] for row in m)
    result = [F(0)] * n
    for i, j in enumerate(positions):
        result[j] = m[i][-1]
    return result


def optimize(target, refs, spread=0.0):
    t = np.asarray(target.mean, dtype=float)
    ts = np.asarray(target.sigma, dtype=float)
    m = np.array([r.mean for r in refs], dtype=float).T
    s = np.array([r.sigma for r in refs], dtype=float).T
    hi = m + spread * s
    lo = np.maximum(0, m - spread * s)
    A = np.vstack(
        (
            np.column_stack((-hi / t[:, None], np.zeros(4))),
            np.column_stack((lo / t[:, None], -(t + spread * ts) / t)),
        )
    )
    b = np.r_[-np.maximum(0, t - spread * ts) / t, np.zeros(4)]
    objective = np.r_[np.zeros(len(refs)), 1.0]
    result = linprog(
        objective,
        A_ub=A,
        b_ub=b,
        bounds=[(0, None)] * len(refs) + [(None, None)],
        method="highs",
    )
    assert result.success
    return result


def nominal_certificate(target, refs):
    result = optimize(target, refs)
    A = [[r.mean[i] / target.mean[i] for r in refs] for i in range(4)]
    supported = np.flatnonzero(result.x[:-1] > 1e-9).tolist()
    active = np.flatnonzero(result.ineqlin.residual < 1e-7).tolist()
    eq = []
    rhs = []
    for k in active:
        eq.append([A[k % 4][j] for j in supported] + [F(-1 if k >= 4 else 0)])
        rhs.append(F(k < 4))
    primal = solve_exact(eq, rhs)
    u = [F(0)] * len(refs)
    for j, val in zip(supported, primal[:-1], strict=True):
        u[j] = val
    R = primal[-1]
    assert min(u) >= 0 and R >= 1 and abs(float(R) - result.fun) < 1e-7
    assert all(1 <= sum(a * w for a, w in zip(row, u)) <= R for row in A)
    keys = np.flatnonzero(-result.ineqlin.marginals > 1e-9).tolist()
    dual_eq = [[F(k >= 4) for k in keys]]
    for j in supported:
        dual_eq.append([(A[k % 4][j] if k >= 4 else -A[k % 4][j]) for k in keys])
    z = solve_exact(dual_eq, [1] + [0] * len(supported))
    alpha = [F(0)] * 4
    beta = [F(0)] * 4
    for k, value in zip(keys, z, strict=True):
        (beta if k >= 4 else alpha)[k % 4] = value
    assert min(alpha + beta) >= 0 and sum(beta) == 1 and sum(alpha) == R
    assert all(
        sum((beta[i] - alpha[i]) * A[i][j] for i in range(4)) >= 0
        for j in range(len(refs))
    )
    return {
        "target_sheet_row": target.row,
        "reference_sheet_rows": [r.row for r in refs],
        "normalized_reference_weights": list(map(str, u)),
        "ratio_R": str(R),
        "symmetric_factor": float(R) ** 0.5,
        "dual_lower_weights": list(map(str, alpha)),
        "dual_upper_weights": list(map(str, beta)),
    }


def analyze(regions):
    local_fish = [r for r in regions if r.taxon in ("Mayomyzon", "Gilpichthys")]
    outside_fish = [r for r in regions if r.taxon in ("Knightia", "Tetradontiformes")]
    local_ceph = [r for r in regions if r.taxon == "Pohlsepia"]
    outside_ceph = [r for r in regions if r.taxon == "Keuppia"]
    targets = [r for r in regions if r.taxon == "Tullimonstrum"]
    measurements = []
    certs = []
    scores = []
    for r in regions:
        line = dict(
            sheet_row=r.row, specimen=r.specimen, taxon=r.taxon, tissue=r.tissue
        )
        for i, name in enumerate(ELEMENTS):
            line[name] = float(r.mean[i])
            line[name + "_sigma"] = float(r.sigma[i])
        for j, k in combinations(range(4), 2):
            line[ELEMENTS[k] + "/" + ELEMENTS[j]] = float(r.mean[k] / r.mean[j])
        measurements.append(line)
    for r in [*targets, *local_fish]:
        if r.taxon == "Tullimonstrum":
            pools = {
                "two_local_vertebrates": local_fish,
                "local_Pohlsepia": local_ceph,
                "other_Tullimonstrum_specimen": [
                    k for k in targets if k.specimen != r.specimen
                ],
                "other_deposit_vertebrates": outside_fish,
                "other_deposit_Keuppia": outside_ceph,
            }
        else:
            pools = {
                "other_local_vertebrate": [
                    k for k in local_fish if k.specimen != r.specimen
                ]
            }
        for label, refs in pools.items():
            cert = nominal_certificate(r, refs)
            cert["reference_group"] = label
            certs.append(cert)

            def residual(v):
                return optimize(r, refs, v).fun - 1

            upper = 1.0
            while residual(upper) > 0:
                upper *= 2
            cutoff = brentq(residual, 0, upper, xtol=1e-9) if residual(0) > 1e-10 else 0
            scores.append(
                dict(
                    target_sheet_row=r.row,
                    target_specimen=r.specimen,
                    reference_group=label,
                    regions=len(refs),
                    specimens=len({k.specimen for k in refs}),
                    nominal_symmetric_factor=cert["symmetric_factor"],
                    symmetric_factor_at_one_sigma_box=max(1, 1 + residual(1)) ** 0.5,
                    first_sigma_box_with_exact_match=cutoff,
                )
            )
    return measurements, scores, certs
