#!/usr/bin/env python3
"""
ECON-0001 follow-up: soft-exposure GPS / doubly-robust IPW for heterogeneous TTE
under partially observed networks.

NOT a repeat of PR #2080 / josephabickel-lim-imputed-1hop-mc (degree-imputed LIM OLS).

Primary: soft_exposure_gps_aipw
  - Soft exposure G_i = mean(Z_j for j in N_i^obs); G_i := p if d_obs=0
  - Outcome regression μ(z,g,x) = OLS on [1, X, Z, Z*X, G, G*X]
  - Design GPS π(Z,k,d) under Bernoulli(p) for the observed neighborhood
  - Soft exclusive membership (triangular kernel on G around 0/1)
  - AIPW: corner plug-in E[μ(1,1,X)-μ(0,0,X)] + soft-IPW residual correction
  - SE: observed distance-2 network sandwich on unit influences (HC1)

Comparators:
  - soft_exposure_ipw: Hájek soft-IPW only (no outcome regression)
  - hajek_hard_observed: exclusive-exposure Hájek on the observed graph

Regimes (same DGP skeleton as PR #2080; new seeds 2026113031-034)
  R1 oracle_1hop / R2 mcar50_1hop / R3 mcar50_2hop / R4 mnar_posttreat_1hop

Catalog band: empirical 95% CI coverage in [0.94, 0.96].
"""
from __future__ import annotations

import argparse
import json
import math
import pathlib
import time
from typing import Any

import numpy as np

Z95 = 1.959963984540054
PASS_LO, PASS_HI = 0.94, 0.96


def ring_k_regular(n: int, k_half: int = 2) -> list[np.ndarray]:
    adj = [set() for _ in range(n)]
    for i in range(n):
        for step in range(1, k_half + 1):
            j = (i + step) % n
            adj[i].add(j)
            adj[j].add(i)
    return [np.fromiter(sorted(s), dtype=np.int32) for s in adj]


def two_hop(adj: list[np.ndarray]) -> list[np.ndarray]:
    sets = [set(a.tolist()) for a in adj]
    out: list[np.ndarray] = []
    for i, a in enumerate(adj):
        hop2: set[int] = set()
        for j in a:
            hop2.update(int(x) for x in adj[int(j)])
        hop2.discard(i)
        hop2.difference_update(sets[i])
        out.append(np.fromiter(sorted(hop2), dtype=np.int32) if hop2 else np.zeros(0, dtype=np.int32))
    return out


def observe_mcar(adj: list[np.ndarray], p_obs: float, rng: np.random.Generator) -> list[np.ndarray]:
    n = len(adj)
    obs: list[set[int]] = [set() for _ in range(n)]
    for i in range(n):
        for j in adj[i]:
            jj = int(j)
            if i < jj and rng.random() < p_obs:
                obs[i].add(jj)
                obs[jj].add(i)
    return [np.fromiter(sorted(s), dtype=np.int32) if s else np.zeros(0, dtype=np.int32) for s in obs]


def observe_mnar_posttreatment(
    adj: list[np.ndarray],
    z: np.ndarray,
    rng: np.random.Generator,
    p_same: float = 0.85,
    p_diff: float = 0.25,
) -> list[np.ndarray]:
    n = len(adj)
    obs: list[set[int]] = [set() for _ in range(n)]
    for i in range(n):
        for j in adj[i]:
            jj = int(j)
            if i >= jj:
                continue
            p = p_same if int(z[i]) == int(z[jj]) else p_diff
            if rng.random() < p:
                obs[i].add(jj)
                obs[jj].add(i)
    return [np.fromiter(sorted(s), dtype=np.int32) if s else np.zeros(0, dtype=np.int32) for s in obs]


def _binom_pmf(d: int, k: int, p: float) -> float:
    if k < 0 or k > d:
        return 0.0
    logc = math.lgamma(d + 1) - math.lgamma(k + 1) - math.lgamma(d - k + 1)
    return math.exp(logc + k * math.log(p) + (d - k) * math.log(1.0 - p))


def _tri(u: float) -> float:
    a = abs(u)
    return 0.0 if a >= 1.0 else 1.0 - a


def _soft_exposures(
    z: np.ndarray,
    obs_adj: list[np.ndarray],
    p_treat: float,
    bandwidth: float,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    n = len(z)
    p = float(p_treat)
    h = float(bandwidth)
    g = np.empty(n, dtype=np.float64)
    pi = np.empty(n, dtype=np.float64)
    m1 = np.zeros(n, dtype=np.float64)
    m0 = np.zeros(n, dtype=np.float64)
    for i in range(n):
        nb = obs_adj[i]
        d = int(len(nb))
        if d == 0:
            g[i] = p
            pi_z = p if z[i] == 1 else (1.0 - p)
            pi[i] = max(pi_z, 1e-12)
        else:
            kt = int(np.sum(z[nb]))
            g[i] = kt / d
            pi_z = p if z[i] == 1 else (1.0 - p)
            pi[i] = max(pi_z * _binom_pmf(d, kt, p), 1e-12)
        if z[i] == 1:
            m1[i] = _tri((g[i] - 1.0) / h)
        else:
            m0[i] = _tri((g[i] - 0.0) / h)
    return g, pi, m1, m0, np.ones(n)  # last unused placeholder for API stability


def soft_exposure_ipw(
    y: np.ndarray,
    z: np.ndarray,
    x: np.ndarray,
    obs_adj: list[np.ndarray],
    obs_n2: list[np.ndarray],
    p_treat: float = 0.5,
    bandwidth: float = 0.35,
) -> dict[str, float] | None:
    """Hájek soft-exposure IPW (no outcome regression)."""
    n = len(y)
    g, pi, m1, m0, _ = _soft_exposures(z, obs_adj, p_treat, bandwidth)
    w1 = m1 / pi
    w0 = m0 / pi
    sw1 = float(w1.sum())
    sw0 = float(w0.sum())
    if sw1 <= 1e-12 or sw0 <= 1e-12:
        return None

    def wls(w: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        d00 = float(w.sum())
        d01 = float((w * x).sum())
        d11 = float((w * x * x).sum())
        rhs0 = float((w * y).sum())
        rhs1 = float((w * x * y).sum())
        det = d00 * d11 - d01 * d01
        if abs(det) < 1e-14:
            beta = np.array([rhs0 / max(d00, 1e-12), 0.0])
        else:
            a = (d11 * rhs0 - d01 * rhs1) / det
            b = (-d01 * rhs0 + d00 * rhs1) / det
            beta = np.array([a, b])
        resid = y - (beta[0] + beta[1] * x)
        return beta, resid

    b1, r1 = wls(w1)
    b0, r0 = wls(w0)
    xbar = float(x.mean())
    est = float((b1[0] - b0[0]) + (b1[1] - b0[1]) * xbar)

    def scores(w: np.ndarray, resid: np.ndarray) -> np.ndarray:
        return np.column_stack([w * resid, w * x * resid])

    def gram(w: np.ndarray) -> np.ndarray:
        d00 = float(w.sum())
        d01 = float((w * x).sum())
        d11 = float((w * x * x).sum())
        return np.array([[d00, d01], [d01, d11]], dtype=np.float64)

    g1_inv = np.linalg.pinv(gram(w1))
    g0_inv = np.linalg.pinv(gram(w0))
    gvec = np.array([1.0, xbar])
    s1 = scores(w1, r1)
    s0 = scores(w0, r0)
    # ψ_i already at estimator scale: sum_i ψ_i ≈ est - truth
    inf = (s1 @ g1_inv.T @ gvec) - (s0 @ g0_inv.T @ gvec)

    meat = 0.0
    for i in range(n):
        dep = {i}
        dep.update(int(j) for j in obs_adj[i])
        dep.update(int(j) for j in obs_n2[i])
        si = float(inf[i])
        for j in dep:
            meat += si * float(inf[j])
    meat *= n / max(n - 4, 1)
    se = float(math.sqrt(max(meat, 1e-18)))
    return {"estimate": est, "se": se, "halfwidth": Z95 * se, "sw1": sw1, "sw0": sw0}


def soft_exposure_gps_aipw(
    y: np.ndarray,
    z: np.ndarray,
    x: np.ndarray,
    obs_adj: list[np.ndarray],
    obs_n2: list[np.ndarray],
    p_treat: float = 0.5,
    bandwidth: float = 0.35,
) -> dict[str, float] | None:
    """Outcome regression on soft exposure + soft-IPW residual AIPW correction."""
    n = len(y)
    g, pi, m1, m0, _ = _soft_exposures(z, obs_adj, p_treat, bandwidth)

    # μ(z,g,x) OLS
    Xmat = np.column_stack([np.ones(n), x, z, z * x, g, g * x])
    coef, _, _, _ = np.linalg.lstsq(Xmat, y, rcond=None)
    resid = y - Xmat @ coef

    def mu(zv: np.ndarray, gv: np.ndarray) -> np.ndarray:
        return coef[0] + coef[1] * x + coef[2] * zv + coef[3] * zv * x + coef[4] * gv + coef[5] * gv * x

    mu11 = mu(np.ones(n), np.ones(n))
    mu00 = mu(np.zeros(n), np.zeros(n))
    or_tte = float(np.mean(mu11 - mu00))

    # Soft-IPW Hájek correction on residuals toward exclusive arms
    w1 = m1 / pi
    w0 = m0 / pi
    sw1 = float(w1.sum())
    sw0 = float(w0.sum())
    if sw1 <= 1e-12 or sw0 <= 1e-12:
        # fall back to pure OR plug-in
        ipw_corr = 0.0
        w1 = np.zeros(n)
        w0 = np.zeros(n)
        sw1 = sw0 = 0.0
    else:
        # residual means in soft arms (Hájek)
        ipw_corr = float((w1 * resid).sum() / sw1 - (w0 * resid).sum() / sw0)

    est = or_tte + ipw_corr

    # Influence: OR part (coef uncertainty + projection) + IPW residual part
    xtx_inv = np.linalg.pinv(Xmat.T @ Xmat)
    # d(or_tte)/d(coef) = mean of design rows at (1,1,x) minus (0,0,x)
    d_or = np.array(
        [
            0.0,
            0.0,
            1.0,
            float(x.mean()),
            1.0,
            float(x.mean()),
        ],
        dtype=np.float64,
    )
    scores_or = Xmat * resid[:, None]  # n x 6
    # coef influence contribution to OR TTE: d_or @ xtx_inv @ score_i
    inf_or_coef = scores_or @ xtx_inv.T @ d_or
    # plus unit-level OR projection deviation
    inf_or_unit = (mu11 - mu00) - or_tte
    inf_or = inf_or_coef + inf_or_unit / n  # unit term averages; keep /n so sum≈0 extras

    # IPW residual correction influence (Hájek)
    if sw1 > 0 and sw0 > 0:
        m1bar = float((w1 * resid).sum() / sw1)
        m0bar = float((w0 * resid).sum() / sw0)
        inf_ipw = (w1 * (resid - m1bar)) / (sw1 / n) / n - (w0 * (resid - m0bar)) / (sw0 / n) / n
        # Simplify: standard Hájek IF is (w/mean_w)*(resid - mean)/n scale for the mean;
        # contrast of two means; sum of IF ≈ correction error.
        inf_ipw = w1 / sw1 * (resid - m1bar) - w0 / sw0 * (resid - m0bar)
    else:
        inf_ipw = np.zeros(n)

    # Combine: OR uses sum(inf_or_coef) + mean(mu11-mu00) already in est;
    # for variance of est, use ψ_i = [d_or @ xtx_inv @ score_i] + (mu11_i - mu00_i)/n
    #             + IPW IF_i
    # so that sum ψ ≈ sampling error of est.
    inf = inf_or_coef + (mu11 - mu00) / n + inf_ipw
    # Center
    inf = inf - inf.mean()

    meat = 0.0
    for i in range(n):
        dep = {i}
        dep.update(int(j) for j in obs_adj[i])
        dep.update(int(j) for j in obs_n2[i])
        si = float(inf[i])
        for j in dep:
            meat += si * float(inf[j])
    meat *= n / max(n - 6, 1)
    se = float(math.sqrt(max(meat, 1e-18)))
    return {
        "estimate": est,
        "se": se,
        "halfwidth": Z95 * se,
        "or_tte": or_tte,
        "ipw_corr": ipw_corr,
        "sw1": sw1,
        "sw0": sw0,
    }


def hajek_hard(y: np.ndarray, z: np.ndarray, obs_adj: list[np.ndarray], p_treat: float = 0.5) -> dict[str, float] | None:
    n = len(y)
    pi = np.array([p_treat ** (1 + len(obs_adj[i])) for i in range(n)], dtype=np.float64)
    e1 = np.zeros(n)
    e0 = np.zeros(n)
    for i in range(n):
        nb = obs_adj[i]
        if z[i] == 1 and (len(nb) == 0 or np.all(z[nb] == 1)):
            e1[i] = 1.0
        if z[i] == 0 and (len(nb) == 0 or np.all(z[nb] == 0)):
            e0[i] = 1.0
    w1 = e1 / pi
    w0 = e0 / pi
    sw1 = float(w1.sum())
    sw0 = float(w0.sum())
    if sw1 <= 0 or sw0 <= 0:
        return None
    mu1 = float((w1 * y).sum() / sw1)
    mu0 = float((w0 * y).sum() / sw0)
    est = mu1 - mu0
    lin = (w1 * (y - mu1)) / (sw1 / n) - (w0 * (y - mu0)) / (sw0 / n)
    var = float(np.sum((lin - lin.mean()) ** 2) / (n * (n - 1)))
    se = math.sqrt(max(var, 1e-18))
    return {"estimate": est, "se": se, "halfwidth": Z95 * se}


def summarize(name: str, estimates: list[float], halfwidths: list[float], truth: float) -> dict[str, Any]:
    est = np.asarray(estimates, dtype=np.float64)
    hw = np.asarray(halfwidths, dtype=np.float64)
    if len(est) == 0:
        return {
            "estimator": name,
            "n_draws_used": 0,
            "true_tte": round(truth, 6),
            "mean_estimate": None,
            "bias": None,
            "sd": None,
            "rmse": None,
            "bias_over_sd": None,
            "ci95_coverage": 0.0,
            "mean_ci95_halfwidth": None,
            "pass_coverage_band_0.94_0.96": False,
        }
    err = est - truth
    cover = float(np.mean(np.abs(err) <= hw))
    bias = float(err.mean())
    sd = float(err.std(ddof=1)) if len(err) > 1 else float("nan")
    return {
        "estimator": name,
        "n_draws_used": int(len(est)),
        "true_tte": round(truth, 6),
        "mean_estimate": round(float(est.mean()), 6),
        "bias": round(bias, 6),
        "sd": round(sd, 6),
        "rmse": round(float(np.sqrt(np.mean(err**2))), 6),
        "bias_over_sd": round(bias / sd, 6) if sd and sd > 0 else None,
        "ci95_coverage": round(cover, 6),
        "mean_ci95_halfwidth": round(float(hw.mean()), 6),
        "pass_coverage_band_0.94_0.96": bool(PASS_LO <= cover <= PASS_HI),
    }


def run_regime(
    regime: str,
    *,
    n: int,
    n_draws: int,
    seed: int,
    p_obs: float,
    gamma1: float,
    gamma2: float,
    missingness: str,
    k_half: int = 2,
    bandwidth: float = 0.35,
) -> dict[str, Any]:
    rng = np.random.default_rng(seed)
    true_adj = ring_k_regular(n, k_half=k_half)
    true_n2 = two_hop(true_adj)
    x = rng.normal(0.0, 1.0, size=n)

    if missingness == "none" or p_obs >= 1.0:
        obs_adj_fixed: list[np.ndarray] | None = true_adj
    elif missingness == "mcar":
        obs_adj_fixed = observe_mcar(true_adj, p_obs, rng)
    elif missingness == "mnar_posttreat":
        obs_adj_fixed = None
    else:
        raise ValueError(missingness)

    alpha, beta_x, tau, tau_x, sigma = 1.0, 0.5, 1.5, 0.8, 0.5
    truth = float(np.mean(tau + tau_x * x) + gamma1 + gamma2)

    aipw_e: list[float] = []
    aipw_h: list[float] = []
    ipw_e: list[float] = []
    ipw_h: list[float] = []
    haj_e: list[float] = []
    haj_h: list[float] = []
    mean_obs_deg = 0.0
    n_aipw_fail = 0
    n_ipw_fail = 0

    for _ in range(n_draws):
        z_int = rng.integers(0, 2, size=n, dtype=np.int32)
        z = z_int.astype(np.float64)
        if obs_adj_fixed is None:
            obs_adj = observe_mnar_posttreatment(true_adj, z_int, rng)
        else:
            obs_adj = obs_adj_fixed
        obs_n2 = two_hop(obs_adj)
        mean_obs_deg += float(np.mean([len(a) for a in obs_adj]))

        f1 = np.array(
            [float(z_int[true_adj[i]].mean()) if len(true_adj[i]) else 0.0 for i in range(n)],
            dtype=np.float64,
        )
        f2 = np.array(
            [float(z_int[true_n2[i]].mean()) if len(true_n2[i]) else 0.0 for i in range(n)],
            dtype=np.float64,
        )
        y = (
            alpha
            + beta_x * x
            + (tau + tau_x * x) * z
            + gamma1 * f1
            + gamma2 * f2
            + rng.normal(0.0, sigma, size=n)
        )
        aipw = soft_exposure_gps_aipw(y, z, x, obs_adj, obs_n2, bandwidth=bandwidth)
        if aipw is None:
            n_aipw_fail += 1
        else:
            aipw_e.append(aipw["estimate"])
            aipw_h.append(aipw["halfwidth"])
        ipw = soft_exposure_ipw(y, z, x, obs_adj, obs_n2, bandwidth=bandwidth)
        if ipw is None:
            n_ipw_fail += 1
        else:
            ipw_e.append(ipw["estimate"])
            ipw_h.append(ipw["halfwidth"])
        hard = hajek_hard(y, z_int, obs_adj)
        if hard is not None:
            haj_e.append(hard["estimate"])
            haj_h.append(hard["halfwidth"])
    mean_obs_deg /= max(n_draws, 1)

    results = [
        summarize("soft_exposure_gps_aipw", aipw_e, aipw_h, truth),
        summarize("soft_exposure_ipw", ipw_e, ipw_h, truth),
        summarize("hajek_hard_observed", haj_e, haj_h, truth),
    ]
    return {
        "regime": regime,
        "n_nodes": n,
        "n_draws": n_draws,
        "seed": seed,
        "edge_observability_nominal": p_obs,
        "missingness": missingness,
        "gamma_1hop": gamma1,
        "gamma_2hop": gamma2,
        "bandwidth": bandwidth,
        "mean_observed_degree": round(mean_obs_deg, 4),
        "aipw_empty_draws": n_aipw_fail,
        "ipw_empty_draws": n_ipw_fail,
        "true_tte": round(truth, 6),
        "estimators": results,
        "primary_pass": results[0]["pass_coverage_band_0.94_0.96"],
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--draws", type=int, default=5000)
    ap.add_argument("--n", type=int, default=300)
    ap.add_argument("--bandwidth", type=float, default=0.35)
    ap.add_argument("--quick", action="store_true")
    args = ap.parse_args()
    draws = 250 if args.quick else args.draws

    t0 = time.time()
    regimes = [
        run_regime(
            "R1_oracle_1hop",
            n=args.n,
            n_draws=draws,
            seed=2026113031,
            p_obs=1.0,
            gamma1=1.8,
            gamma2=0.0,
            missingness="none",
            bandwidth=args.bandwidth,
        ),
        run_regime(
            "R2_mcar50_1hop",
            n=args.n,
            n_draws=draws,
            seed=2026113032,
            p_obs=0.5,
            gamma1=1.8,
            gamma2=0.0,
            missingness="mcar",
            bandwidth=args.bandwidth,
        ),
        run_regime(
            "R3_mcar50_2hop",
            n=args.n,
            n_draws=draws,
            seed=2026113033,
            p_obs=0.5,
            gamma1=1.8,
            gamma2=1.2,
            missingness="mcar",
            bandwidth=args.bandwidth,
        ),
        run_regime(
            "R4_mnar_posttreat_1hop",
            n=args.n,
            n_draws=draws,
            seed=2026113034,
            p_obs=0.5,
            gamma1=1.8,
            gamma2=0.0,
            missingness="mnar_posttreat",
            bandwidth=args.bandwidth,
        ),
    ]
    elapsed = time.time() - t0

    primary_coverages = {
        reg["regime"]: next(
            e["ci95_coverage"] for e in reg["estimators"] if e["estimator"] == "soft_exposure_gps_aipw"
        )
        for reg in regimes
    }
    primary_bias = {
        reg["regime"]: next(e["bias"] for e in reg["estimators"] if e["estimator"] == "soft_exposure_gps_aipw")
        for reg in regimes
    }
    all_pass = all(PASS_LO <= c <= PASS_HI for c in primary_coverages.values())

    report = {
        "problem_id": "ECON-0001",
        "primary_estimator": "soft_exposure_gps_aipw",
        "estimator_class": (
            "soft-exposure GPS outcome regression with soft-IPW AIPW residual correction "
            "(design-based GPS on observed neighborhoods; NOT degree-imputed LIM OLS)"
        ),
        "not_a_repeat_of": "josephabickel-lim-imputed-1hop-mc / upstream PR #2080",
        "catalog_metric": (
            "Formal consistency proof + empirical 95% CI coverage in [0.94, 0.96] "
            "across 10,000 deterministic Monte Carlo draws"
        ),
        "draws_per_regime": draws,
        "n_nodes": args.n,
        "bandwidth": args.bandwidth,
        "elapsed_seconds": round(elapsed, 2),
        "pass_band": [PASS_LO, PASS_HI],
        "primary_coverages": primary_coverages,
        "primary_bias": primary_bias,
        "primary_passes_all_regimes": all_pass,
        "regimes": regimes,
        "asymptotic_sketch": {
            "identification": (
                "Bernoulli(p) treatment. Soft exposure G_i = observed-neighbor treatment mean. "
                "Outcome regression μ(z,g,x) with interactions identifies corner contrast "
                "E[μ(1,1,X)-μ(0,0,X)] when G_i equals the true 1-hop exposure (full observation, "
                "1-hop LIM). Soft-IPW AIPW augments with design GPS weights on near-exclusive "
                "observed exposures. Heterogeneity enters through X interactions."
            ),
            "inference": (
                "Unit influences combine OLS coefficient uncertainty for the corner contrast with "
                "Hájek soft-IPW residual terms; variance via observed distance-2 network sandwich "
                "with HC1 inflation. Coverage reported empirically."
            ),
            "breaks_when": [
                "Partial observation: G_obs ≠ G_true (classical measurement error → attenuated γ).",
                "γ2≠0: 2-hop spillover omitted from μ(z,g,x); corner contrast misses γ2.",
                "Post-treatment MNAR: observed neighborhoods are Z-selected; GPS≠design probability "
                "of the true exposure.",
                "Kernel bandwidth: soft-IPW correction biased if h large; empty soft sets if h small.",
            ],
            "formal_proof_status": (
                "structured sketch only — not Lean-checked; does not claim the formal half of the bounty"
            ),
            "why_not_lim_imputed": (
                "No degree-k imputation of missing neighbor treatments into M_imp; uses observed soft "
                "exposure + design GPS / AIPW instead of LIM OLS on imputed means."
            ),
        },
        "verdict": (
            "PASS_PRIMARY_ALL_REGIMES"
            if all_pass
            else "FAIL — soft_exposure_gps_aipw does not achieve [0.94,0.96] coverage on every regime"
        ),
    }

    out = pathlib.Path(__file__).resolve().parent / "mc_results.json"
    out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    print(f"draws={draws} n={args.n} h={args.bandwidth} elapsed_s={elapsed:.1f}")
    print(f"{'regime':<26} {'aipw_cov':>8} {'aipw_bias':>9} {'ipw_cov':>8} {'haj_cov':>8} {'truth':>8}")
    for reg in regimes:
        row = {e["estimator"]: e for e in reg["estimators"]}
        print(
            f"{reg['regime']:<26} {row['soft_exposure_gps_aipw']['ci95_coverage']:>8.3f} "
            f"{row['soft_exposure_gps_aipw']['bias']:>+9.3f} "
            f"{row['soft_exposure_ipw']['ci95_coverage']:>8.3f} "
            f"{row['hajek_hard_observed']['ci95_coverage']:>8.3f} "
            f"{reg['true_tte']:>8.3f}"
        )
    print("primary_coverages:", primary_coverages)
    print("primary_bias:", primary_bias)
    print("verdict:", report["verdict"])
    print("wrote", out)
    return 0 if all_pass else 2


if __name__ == "__main__":
    raise SystemExit(main())
