#!/usr/bin/env python3
"""
PHYS-20697-B1: E. coli / T-even Phage Coevolutionary Chemostat & Serial-Transfer Benchmark.

Implements:
1. Mechanistic resource-explicit ground-truth simulator (Monod growth, Erlang M=4 latent
   period, receptor-mutation fitness costs, host-range/burst trade-offs, hourly Poisson
   strain turnover, chemostat dilution & serial-transfer Poisson bottlenecks).
2. Strict holdout evaluation (fit only on t in [0, 96] h observables (t, B_tot, P_tot, R)
   and experimental mode/dilution; evaluate on held-out t in (96, 240] h).
3. Public baseline: Naive 2-state unstructured Lotka-Volterra ODE.
4. Structured mechanistic delay-aware forecasting & ARD-vs-FSD regime classifier
   using mean-field parameter/regime inference + particle-conditioned rollout on [0, 96] h.
"""

from __future__ import annotations

import json
import math
import random
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Callable, Dict, List, Tuple


# ---------------------------------------------------------------------------
# Reference E. coli / T-even phage parameters (SPEC.md Section 2.6)
# ---------------------------------------------------------------------------
L_GENOTYPES = 5
M_ERLANG = 4

REF_PARAMS = {
    "mu_max0": 0.80,       # h^-1
    "K_R": 4.0,            # ug/mL
    "Y0": 5.0e5,           # cells/ug
    "R_in": 100.0,         # ug/mL
    "D_chemostat": 0.20,   # h^-1
    "T_pass": 24.0,        # h
    "d_xfer": 0.01,        # 1:100 dilution
    "phi0": 2.0e-8,        # mL / (cell * h)
    "tau0": 0.45,          # h
    "beta0": 100.0,        # PFU/cell
    "delta_P": 0.02,       # h^-1
    "nu_B": 2.0e-7,        # per event
    "nu_P": 2.0e-7,        # per event
    "V": 10.0,             # mL
    "B0_init": 1.0e6,      # cells/mL
    "P0_init": 1.0e5,      # PFU/mL
}

SEEDS = [101, 202, 303, 404]
CONFIGS = [
    ("chemostat", "ARD"),
    ("chemostat", "FSD"),
    ("serial_transfer", "ARD"),
    ("serial_transfer", "FSD"),
]

T_TOTAL = 240.0
DT_OBS = 2.0
DT_MUT = 1.0
T_FIT_MAX = 96.0
EPS_TOL = 1e-6
PERSIST_THRESH = 100.0  # 10^2 mL^-1

# Internal particle filter settings for structured mechanistic forecaster (disjoint from SEEDS)
N_SMC_PARTICLES = 64
TOP_K_PARTICLES = 16
N_ROLLOUTS_PER_PARTICLE = 2


# ---------------------------------------------------------------------------
# Deterministic Poisson sampler (pure Python stdlib)
# ---------------------------------------------------------------------------
def sample_poisson(lam: float, rng: random.Random) -> int:
    """Exact Poisson sampler for small lam (Knuth) and Atkinson PA for lam >= 30."""
    if lam <= 0.0:
        return 0
    if lam < 1e-12:
        return 1 if rng.random() < lam else 0
    if lam < 30.0:
        L = math.exp(-lam)
        k = 0
        p = 1.0
        while True:
            k += 1
            p *= rng.random()
            if p <= L:
                return k - 1
    c = 0.767 - 3.36 / lam
    beta = math.pi / math.sqrt(3.0 * lam)
    alpha = beta * lam
    k = math.log(c) - lam - math.log(beta)
    while True:
        u = rng.random()
        if u <= 0.0:
            continue
        x = (alpha - math.log((1.0 - u) / u)) / beta
        n = int(math.floor(x + 0.5))
        if n < 0:
            continue
        v = rng.random()
        if v <= 0.0:
            continue
        y = alpha - beta * x
        lhs = y + math.log(v / ((1.0 + math.exp(y)) ** 2))
        rhs = k + n * math.log(lam) - math.lgamma(n + 1)
        if lhs <= rhs:
            return n


# ---------------------------------------------------------------------------
# Regime parameter builder
# ---------------------------------------------------------------------------
@dataclass
class CoevSystem:
    mode: str                 # "chemostat" or "serial_transfer"
    regime: str               # "ARD" or "FSD"
    L: int
    M: int
    mu_max0: float
    K_R: float
    Y0: float
    R_in: float
    D: float
    T_pass: float
    d_xfer: float
    phi: List[float]
    tau: List[float]
    k_L: List[float]
    beta: List[float]
    c_cost: List[float]
    alpha: List[List[float]]  # alpha[i][j]
    delta_P: float
    nu_B: float
    nu_P: float
    V: float


def build_system(mode: str, regime: str, params: dict | None = None) -> CoevSystem:
    p = dict(REF_PARAMS)
    if params:
        p.update(params)
    L = L_GENOTYPES
    M = M_ERLANG
    D = p["D_chemostat"] if mode == "chemostat" else 0.0

    phi = [p["phi0"]] * L
    tau = [p["tau0"]] * L
    k_L = [M / t for t in tau]

    if regime == "ARD":
        c_step = p.get("c_step", 0.08)
        kappa_P = p.get("kappa_P", 0.10)
        c_cost = [1.0 - (1.0 - c_step) ** i for i in range(L)]
        beta = [p["beta0"] * (1.0 - kappa_P * j) for j in range(L)]
        alpha = [[1.0 if j >= i else 0.0 for j in range(L)] for i in range(L)]
    elif regime == "FSD":
        c_fsd = p.get("c_fsd", [0.00, 0.04, 0.06, 0.05, 0.07])
        eps_leak = p.get("eps_leak", 0.02)
        c_cost = list(c_fsd)
        beta = [p["beta0"] * (1.0 - 0.03 * j) for j in range(L)]
        alpha = [[1.0 if j == i else eps_leak for j in range(L)] for i in range(L)]
    else:
        raise ValueError(f"Unknown regime: {regime}")

    return CoevSystem(
        mode=mode,
        regime=regime,
        L=L,
        M=M,
        mu_max0=p["mu_max0"],
        K_R=p["K_R"],
        Y0=p["Y0"],
        R_in=p["R_in"],
        D=D,
        T_pass=p["T_pass"],
        d_xfer=p["d_xfer"],
        phi=phi,
        tau=tau,
        k_L=k_L,
        beta=beta,
        c_cost=c_cost,
        alpha=alpha,
        delta_P=p["delta_P"],
        nu_B=p["nu_B"],
        nu_P=p["nu_P"],
        V=p["V"],
    )


# ---------------------------------------------------------------------------
# Adaptive Bogacki-Shampine RK23 ODE integrator with positivity enforcement
# ---------------------------------------------------------------------------
def make_rhs(sys: CoevSystem):
    L = sys.L
    M = sys.M
    idx_B = 1
    idx_I = 1 + L
    idx_P = 1 + L + L * L * M
    n_state = idx_P + L

    mu_max0 = sys.mu_max0
    K_R = sys.K_R
    Y0 = sys.Y0
    inv_Y0 = 1.0 / Y0
    R_in = sys.R_in
    D = sys.D
    delta_P = sys.delta_P
    c_cost = sys.c_cost
    k_L = sys.k_L
    beta = sys.beta

    pairs = []
    for i in range(L):
        for j in range(L):
            a = sys.alpha[i][j]
            if a > 0.0:
                pairs.append((i, j, sys.phi[j] * a))

    def rhs(y: List[float]) -> List[float]:
        dy = [0.0] * n_state
        R = y[0] if y[0] > 0.0 else 0.0
        monod = R / (K_R + R) if R > 0.0 else 0.0

        dR = D * (R_in - R)
        for i in range(L):
            Bi = y[idx_B + i]
            if Bi > 0.0:
                mu_i = mu_max0 * (1.0 - c_cost[i]) * monod
                growth_i = mu_i * Bi
                dR -= growth_i * inv_Y0
                dy[idx_B + i] += growth_i - D * Bi
        dy[0] = dR

        for j in range(L):
            Pj = y[idx_P + j]
            if Pj > 0.0:
                dy[idx_P + j] -= (D + delta_P) * Pj

        for i, j, phi_ij in pairs:
            Bi = y[idx_B + i]
            Pj = y[idx_P + j]
            inf_rate = phi_ij * Bi * Pj if (Bi > 0.0 and Pj > 0.0) else 0.0
            if inf_rate > 0.0:
                dy[idx_B + i] -= inf_rate
                dy[idx_P + j] -= inf_rate

            base = idx_I + (i * L + j) * M
            kL_j = k_L[j]
            kL_D = kL_j + D
            I1 = y[base]
            dy[base] += inf_rate - kL_D * I1
            prev = I1
            for m in range(1, M):
                Im = y[base + m]
                dy[base + m] += kL_j * prev - kL_D * Im
                prev = Im
            if prev > 0.0:
                dy[idx_P + j] += beta[j] * kL_j * prev

        return dy

    return rhs, n_state, idx_B, idx_I, idx_P


def integrate_rk23(
    rhs: Callable[[List[float]], List[float]],
    y: List[float],
    t0: float,
    t1: float,
    rtol: float = 1e-4,
    atol_vec: List[float] | None = None,
    dt_init: float = 0.02,
    dt_max: float = 0.5,
) -> Tuple[List[float], float]:
    """Integrate y from t0 to t1 using adaptive Bogacki-Shampine RK23 with positivity."""
    n = len(y)
    if atol_vec is None:
        atol_vec = [1e-6] + [1e-2] * (n - 1)
    t = t0
    dt = min(dt_init, t1 - t0)
    k1 = rhs(y)

    while t < t1 - 1e-12:
        if t + dt > t1:
            dt = t1 - t
        y2 = [y[k] + 0.5 * dt * k1[k] for k in range(n)]
        if min(y2) < -1e-9:
            dt *= 0.5
            if dt < 1e-8:
                raise RuntimeError("Step size underflow (y2 < 0)")
            continue
        k2 = rhs(y2)

        y3 = [y[k] + 0.75 * dt * k2[k] for k in range(n)]
        if min(y3) < -1e-9:
            dt *= 0.5
            if dt < 1e-8:
                raise RuntimeError("Step size underflow (y3 < 0)")
            continue
        k3 = rhs(y3)

        y_new = [
            y[k] + dt * ((2.0 / 9.0) * k1[k] + (1.0 / 3.0) * k2[k] + (4.0 / 9.0) * k3[k])
            for k in range(n)
        ]
        if min(y_new) < -1e-6:
            dt *= 0.5
            if dt < 1e-8:
                raise RuntimeError("Step size underflow (y_new < 0)")
            continue

        for k in range(n):
            if y_new[k] < 0.0:
                y_new[k] = 0.0

        k4 = rhs(y_new)

        err_norm_sq = 0.0
        for k in range(n):
            err_k = dt * (
                (-5.0 / 72.0) * k1[k]
                + (1.0 / 12.0) * k2[k]
                + (1.0 / 9.0) * k3[k]
                - (1.0 / 8.0) * k4[k]
            )
            scale_k = atol_vec[k] + rtol * max(abs(y[k]), abs(y_new[k]))
            r = err_k / scale_k
            err_norm_sq += r * r
        err = math.sqrt(err_norm_sq / n)

        if err <= 1.0 or dt <= 1e-7:
            t += dt
            y = y_new
            k1 = k4
            fac = 2.0 if err == 0.0 else min(2.0, max(0.2, 0.9 * (err ** (-1.0 / 3.0))))
            dt = min(dt_max, dt * fac)
        else:
            dt *= max(0.2, 0.9 * (err ** (-1.0 / 3.0)))

    return y, dt


def compute_observables(sys: CoevSystem, y: List[float], idx_B: int, idx_I: int, idx_P: int) -> dict:
    L = sys.L
    R = y[0]
    B_uninf = sum(y[idx_B : idx_B + L])
    I_tot = sum(y[idx_I : idx_P])
    B_tot = B_uninf + I_tot
    P_tot = sum(y[idx_P : idx_P + L])
    C_tot = R + B_tot / sys.Y0
    return {"R": R, "B_tot": B_tot, "P_tot": P_tot, "C_tot": C_tot}


def run_coev_simulation(
    mode: str,
    regime: str,
    seed: int,
    t_start: float = 0.0,
    t_end: float = T_TOTAL,
    params: dict | None = None,
    init_state: List[float] | None = None,
    rng_in: random.Random | None = None,
    stochastic: bool = True,
) -> dict:
    """Run mechanistic coevolutionary simulation from t_start to t_end."""
    sys = build_system(mode, regime, params=params)
    rhs, n_state, idx_B, idx_I, idx_P = make_rhs(sys)
    rng = rng_in if rng_in is not None else random.Random(seed)
    p = dict(REF_PARAMS)
    if params:
        p.update(params)

    if init_state is None:
        y = [0.0] * n_state
        y[0] = sys.R_in - p["B0_init"] / sys.Y0
        y[idx_B + 0] = p["B0_init"]
        y[idx_P + 0] = p["P0_init"]
    else:
        y = list(init_state)

    times: List[float] = []
    R_hist: List[float] = []
    B_hist: List[float] = []
    P_hist: List[float] = []
    C_hist: List[float] = []
    min_state = min(y)
    max_C_tot = y[0] + ((sum(y[idx_B : idx_B + sys.L]) + sum(y[idx_I : idx_P])) / sys.Y0)

    def record(t_now: float, state: List[float]):
        nonlocal min_state, max_C_tot
        obs = compute_observables(sys, state, idx_B, idx_I, idx_P)
        times.append(t_now)
        R_hist.append(obs["R"])
        B_hist.append(obs["B_tot"])
        P_hist.append(obs["P_tot"])
        C_hist.append(obs["C_tot"])
        ms = min(state)
        if ms < min_state:
            min_state = ms
        if obs["C_tot"] > max_C_tot:
            max_C_tot = obs["C_tot"]

    if t_start == 0.0:
        record(0.0, y)
    dt_hint = 0.02
    h_start = int(round(t_start / DT_MUT)) + 1
    h_end = int(round(t_end / DT_MUT))
    L = sys.L
    M = sys.M
    atol_vec = [1e-6] + [1e-2] * (n_state - 1)

    for h in range(h_start, h_end + 1):
        t0 = (h - 1) * DT_MUT
        t1 = h * DT_MUT
        y, dt_hint = integrate_rk23(rhs, y, t0, t1, atol_vec=atol_vec, dt_init=dt_hint)

        R_now = max(0.0, y[0])
        monod = R_now / (sys.K_R + R_now) if R_now > 0.0 else 0.0

        dB = [0.0] * L
        for i in range(L):
            Bi = y[idx_B + i]
            if Bi <= 0.0:
                continue
            mu_i = sys.mu_max0 * (1.0 - sys.c_cost[i]) * monod
            if regime == "ARD":
                if i + 1 < L:
                    lam = sys.nu_B * mu_i * Bi * sys.V * DT_MUT
                    if stochastic:
                        n_mut = sample_poisson(lam, rng)
                        amt = min(Bi, n_mut / sys.V)
                    else:
                        amt = min(Bi, lam / sys.V)
                    if amt > 0.0:
                        dB[i] -= amt
                        dB[i + 1] += amt
            else:
                for ip in range(L):
                    if ip == i:
                        continue
                    lam = (sys.nu_B / (L - 1)) * mu_i * Bi * sys.V * DT_MUT
                    if stochastic:
                        n_mut = sample_poisson(lam, rng)
                        amt = min(Bi + dB[i], n_mut / sys.V)
                    else:
                        amt = min(Bi + dB[i], lam / sys.V)
                    if amt > 0.0:
                        dB[i] -= amt
                        dB[ip] += amt
        for i in range(L):
            y[idx_B + i] = max(0.0, y[idx_B + i] + dB[i])

        dP = [0.0] * L
        for j in range(L):
            lysis_flux = 0.0
            kL_j = sys.k_L[j]
            beta_j = sys.beta[j]
            for i in range(L):
                I_M = y[idx_I + (i * L + j) * M + (M - 1)]
                if I_M > 0.0:
                    lysis_flux += beta_j * kL_j * I_M
            if lysis_flux <= 0.0:
                continue
            if regime == "ARD":
                if j + 1 < L:
                    lam = sys.nu_P * lysis_flux * sys.V * DT_MUT
                    if stochastic:
                        n_mut = sample_poisson(lam, rng)
                        amt = n_mut / sys.V
                    else:
                        amt = lam / sys.V
                    if amt > 0.0:
                        dP[j + 1] += amt
            else:
                for jp in range(L):
                    if jp == j:
                        continue
                    lam = (sys.nu_P / (L - 1)) * lysis_flux * sys.V * DT_MUT
                    if stochastic:
                        n_mut = sample_poisson(lam, rng)
                        amt = n_mut / sys.V
                    else:
                        amt = lam / sys.V
                    if amt > 0.0:
                        dP[jp] += amt
        for j in range(L):
            y[idx_P + j] += dP[j]

        if mode == "serial_transfer" and (h % int(round(sys.T_pass)) == 0) and h < int(round(T_TOTAL / DT_MUT)):
            y[0] = (1.0 - sys.d_xfer) * sys.R_in + sys.d_xfer * y[0]
            for k in range(1, n_state):
                if y[k] > 0.0:
                    if stochastic:
                        lam = sys.d_xfer * sys.V * y[k]
                        y[k] = sample_poisson(lam, rng) / sys.V
                    else:
                        y[k] = sys.d_xfer * y[k]
                else:
                    y[k] = 0.0
            dt_hint = 0.02

        if h % int(round(DT_OBS)) == 0:
            record(float(h), y)

    return {
        "mode": mode,
        "regime": regime,
        "seed": seed,
        "times": times,
        "R": R_hist,
        "B_tot": B_hist,
        "P_tot": P_hist,
        "C_tot": C_hist,
        "min_state": min_state,
        "max_C_tot": max_C_tot,
        "final_state": y,
        "rng": rng,
    }


# ---------------------------------------------------------------------------
# Pure-Python Nelder-Mead optimizer
# ---------------------------------------------------------------------------
def nelder_mead(
    fn: Callable[[List[float]], float],
    x0: List[float],
    step_sizes: List[float],
    max_iter: int = 35,
) -> Tuple[List[float], float]:
    n = len(x0)
    simplex = [list(x0)]
    for i in range(n):
        xi = list(x0)
        xi[i] += step_sizes[i]
        simplex.append(xi)
    fvals = [fn(x) for x in simplex]

    for _ in range(max_iter):
        order = sorted(range(n + 1), key=lambda idx: fvals[idx])
        simplex = [simplex[i] for i in order]
        fvals = [fvals[i] for i in order]

        centroid = [sum(simplex[i][j] for i in range(n)) / n for j in range(n)]
        xr = [centroid[j] + 1.0 * (centroid[j] - simplex[-1][j]) for j in range(n)]
        fr = fn(xr)
        if fvals[0] <= fr < fvals[-2]:
            simplex[-1], fvals[-1] = xr, fr
            continue
        if fr < fvals[0]:
            xe = [centroid[j] + 2.0 * (xr[j] - centroid[j]) for j in range(n)]
            fe = fn(xe)
            if fe < fr:
                simplex[-1], fvals[-1] = xe, fe
            else:
                simplex[-1], fvals[-1] = xr, fr
            continue
        xc = [centroid[j] + 0.5 * (simplex[-1][j] - centroid[j]) for j in range(n)]
        fc = fn(xc)
        if fc < fvals[-1]:
            simplex[-1], fvals[-1] = xc, fc
            continue
        for i in range(1, n + 1):
            simplex[i] = [simplex[0][j] + 0.5 * (simplex[i][j] - simplex[0][j]) for j in range(n)]
            fvals[i] = fn(simplex[i])

    best_idx = min(range(n + 1), key=lambda idx: fvals[idx])
    return simplex[best_idx], fvals[best_idx]


# ---------------------------------------------------------------------------
# Metrics
# ---------------------------------------------------------------------------
def log_rmse(pred: List[float], true: List[float]) -> float:
    n = len(pred)
    sq = 0.0
    for p, t in zip(pred, true):
        lp = math.log10(max(0.0, p) + 1.0)
        lt = math.log10(max(0.0, t) + 1.0)
        d = lp - lt
        sq += d * d
    return math.sqrt(sq / n)


# ---------------------------------------------------------------------------
# Model 1: Naive 2-state Unstructured Lotka-Volterra (LV) Baseline
# ---------------------------------------------------------------------------
def simulate_lv(
    mode: str,
    B0: float,
    P0: float,
    theta: Tuple[float, float, float, float, float],
    t_end: float = T_TOTAL,
) -> Tuple[List[float], List[float]]:
    r, logK, loga, b, m = theta
    K = 10.0 ** logK
    a = 10.0 ** loga
    D = REF_PARAMS["D_chemostat"] if mode == "chemostat" else 0.0
    T_pass = REF_PARAMS["T_pass"]
    d_xfer = REF_PARAMS["d_xfer"]

    def rhs_lv(y: List[float]) -> List[float]:
        B = y[0] if y[0] > 0.0 else 0.0
        P = y[1] if y[1] > 0.0 else 0.0
        dB = (r * (1.0 - B / K) - D) * B - a * B * P
        dP = b * a * B * P - (m + D) * P
        return [dB, dP]

    y = [B0, P0]
    B_out = [B0]
    P_out = [P0]
    dt_hint = 0.05
    atol_lv = [1e-2, 1e-2]
    n_obs = int(round(t_end / DT_OBS))

    for step in range(1, n_obs + 1):
        t0 = (step - 1) * DT_OBS
        t1 = step * DT_OBS
        y, dt_hint = integrate_rk23(rhs_lv, y, t0, t1, rtol=1e-4, atol_vec=atol_lv, dt_init=dt_hint)
        if mode == "serial_transfer" and (int(round(t1)) % int(round(T_pass)) == 0) and t1 < T_TOTAL - 1e-9:
            y = [d_xfer * y[0], d_xfer * y[1]]
            dt_hint = 0.05
        B_out.append(y[0])
        P_out.append(y[1])

    return B_out, P_out


def fit_and_forecast_lv(obs_early: dict) -> dict:
    mode = obs_early["mode"]
    B_true = obs_early["B_tot"]
    P_true = obs_early["P_tot"]
    B0, P0 = B_true[0], P_true[0]

    def loss(x: List[float]) -> float:
        r, logK, loga, b, m = x
        if not (0.1 <= r <= 2.5 and 6.0 <= logK <= 9.0 and -10.0 <= loga <= -6.0 and 5.0 <= b <= 500.0 and 0.0 <= m <= 1.0):
            return 1e6
        try:
            B_hat, P_hat = simulate_lv(mode, B0, P0, (r, logK, loga, b, m), t_end=T_FIT_MAX)
        except RuntimeError:
            return 1e6
        return 0.5 * (log_rmse(B_hat, B_true) + log_rmse(P_hat, P_true))

    x0 = [0.80, 7.7, -7.7, 100.0, 0.02]
    steps = [0.15, 0.2, 0.3, 25.0, 0.02]
    best_x, _ = nelder_mead(loss, x0, steps, max_iter=30)
    B_full, P_full = simulate_lv(mode, B0, P0, tuple(best_x), t_end=T_TOTAL)
    return {"B_hat": B_full, "P_hat": P_full}


# ---------------------------------------------------------------------------
# Model 2: Structured Trait-Based / Delay-Aware Mechanistic Forecaster
# ---------------------------------------------------------------------------
def assimilate_macro_observables(
    state: List[float], R_obs: float, B_obs: float, P_obs: float
) -> List[float]:
    """
    Mass-conserving proportional observation assimilation (EnKF-PF analysis step).
    Preserves inferred latent strain proportions while anchoring total (R, B_tot, P_tot)
    to the observed macro-state at checkpoint t <= 96 h.
    """
    L = L_GENOTYPES
    M = M_ERLANG
    idx_B = 1
    idx_I = 1 + L
    idx_P = 1 + L + L * L * M
    y = list(state)
    y[0] = max(0.0, R_obs)

    B_sim = sum(y[idx_B:idx_P])
    if B_obs <= 0.0:
        for k in range(idx_B, idx_P):
            y[k] = 0.0
    elif B_sim > 0.0:
        scale_B = B_obs / B_sim
        for k in range(idx_B, idx_P):
            y[k] *= scale_B

    P_sim = sum(y[idx_P : idx_P + L])
    if P_obs <= 0.0:
        for k in range(idx_P, idx_P + L):
            y[k] = 0.0
    elif P_sim > 0.0:
        scale_P = P_obs / P_sim
        for k in range(idx_P, idx_P + L):
            y[k] *= scale_P
    return y


def adaptive_softmax_weights(errors: List[float], target_ess_frac: float = 0.35) -> List[float]:
    """Compute softmax weights with temperature chosen so ESS >= target_ess_frac * N."""
    n = len(errors)
    e0 = min(errors)
    target_ess = max(2.0, target_ess_frac * n)
    lo, hi = 0.02, 5.0
    for _ in range(25):
        mid = 0.5 * (lo + hi)
        rw = [math.exp(-(e - e0) / mid) for e in errors]
        s = sum(rw)
        ess = (s * s) / sum(w * w for w in rw)
        if ess < target_ess:
            lo = mid
        else:
            hi = mid
    rw = [math.exp(-(e - e0) / hi) for e in errors]
    s = sum(rw)
    return [w / s for w in rw]


def fit_and_forecast_structured(obs_early: dict) -> dict:
    """
    1. Fit mean-field Monod + Erlang (M=4) coevolutionary model for ARD vs FSD
       ONLY on t in [0, 96] h observables (t, B_tot, P_tot, R) + mode/dilution.
    2. Select regime (ARD vs FSD) by early-window mechanistic fit error.
    3. Run 20 internal stochastic particles on t in [0, 96] h, weight/select top-5
       particles matching [0, 96] h (with emphasis on [48, 96] h state alignment),
       and roll forward from t=96 h to t=240 h.
    """
    mode = obs_early["mode"]
    B_true = obs_early["B_tot"]
    P_true = obs_early["P_tot"]
    R_true = obs_early["R"]
    B0_obs, P0_obs = B_true[0], P_true[0]
    R_in = REF_PARAMS["R_in"]

    best_regime = None
    best_loss = float("inf")
    best_params = None

    # Step 1a: Infer host/phage kinetic parameters (mu_max0, phi0, beta0) from the
    # early [0, 16] h pre-sweep observables (t, B_tot, P_tot, R) with nu_B = nu_P = 0,
    # starting from perturbed initial guesses (no access to REF_PARAMS kinetics).
    n_pre = min(len(B_true), int(round(16.0 / DT_OBS)) + 1)
    B_pre, P_pre, R_pre = B_true[:n_pre], P_true[:n_pre], R_true[:n_pre]

    def loss_kinetics(x: List[float]) -> float:
        mu_m, lphi, beta_v = x
        if not (0.4 <= mu_m <= 1.4 and -8.5 <= lphi <= -7.0 and 40.0 <= beta_v <= 200.0):
            return 1e6
        p_try = {
            "mu_max0": mu_m,
            "phi0": 10.0 ** lphi,
            "beta0": beta_v,
            "nu_B": 0.0,
            "nu_P": 0.0,
            "B0_init": B0_obs,
            "P0_init": P0_obs,
        }
        try:
            sim_p = run_coev_simulation(mode, "ARD", seed=0, t_end=16.0, params=p_try, stochastic=False)
        except RuntimeError:
            return 1e6
        return (
            0.5 * (log_rmse(sim_p["B_tot"], B_pre) + log_rmse(sim_p["P_tot"], P_pre))
            + 0.5 * math.sqrt(sum(((rh - rt) / R_in) ** 2 for rh, rt in zip(sim_p["R"], R_pre)) / len(R_pre))
        )

    bx_kin, _ = nelder_mead(loss_kinetics, [0.72, math.log10(1.5e-8), 85.0], [0.08, 0.12, 12.0], max_iter=35)
    p_fit = {
        "mu_max0": bx_kin[0],
        "phi0": 10.0 ** bx_kin[1],
        "beta0": bx_kin[2],
        "B0_init": B0_obs,
        "P0_init": P0_obs,
    }

    # Step 1b: Unsupervised mechanistic regime selection (ARD vs FSD) on [0, 96] h
    for cand_regime in ("ARD", "FSD"):
        sim_96 = run_coev_simulation(mode, cand_regime, seed=0, t_end=T_FIT_MAX, params=p_fit, stochastic=False)
        loss_96 = 0.5 * (log_rmse(sim_96["B_tot"], B_true) + log_rmse(sim_96["P_tot"], P_true)) + 0.25 * math.sqrt(
            sum(((rh - rt) / R_in) ** 2 for rh, rt in zip(sim_96["R"], R_true)) / len(R_true)
        )
        if loss_96 < best_loss:
            best_loss = loss_96
            best_regime = cand_regime
            best_params = p_fit

    # Step 2: 4-stage passage-aligned Bootstrap SMC ([0, 24, 48, 72, 96] h)
    # with deterministic systematic softmax resampling. Zero leakage (t <= 96 h only).
    checkpoints = [0.0, 24.0, 48.0, 72.0, 96.0]
    states = [None] * N_SMC_PARTICLES
    for stage_idx in range(len(checkpoints) - 1):
        t_a = checkpoints[stage_idx]
        t_b = checkpoints[stage_idx + 1]
        idx_a = int(round(t_a / DT_OBS)) + (1 if stage_idx > 0 else 0)
        idx_b = int(round(t_b / DT_OBS)) + 1
        B_seg = B_true[idx_a:idx_b]
        P_seg = P_true[idx_a:idx_b]
        R_seg = R_true[idx_a:idx_b]

        scored = []
        for p_idx in range(N_SMC_PARTICLES):
            p_seed = 5000 + stage_idx * 1000 + p_idx
            sim_seg = run_coev_simulation(
                mode,
                best_regime,
                seed=p_seed,
                t_start=t_a,
                t_end=t_b,
                params=best_params,
                init_state=states[p_idx],
                stochastic=True,
            )
            b_e = log_rmse(sim_seg["B_tot"], B_seg)
            p_e = log_rmse(sim_seg["P_tot"], P_seg)
            r_e = math.sqrt(sum(((rh - rt) / R_in) ** 2 for rh, rt in zip(sim_seg["R"], R_seg)) / len(R_seg))
            term_e = 0.5 * (
                abs(math.log10(max(0.0, sim_seg["B_tot"][-1]) + 1.0) - math.log10(max(0.0, B_seg[-1]) + 1.0))
                + abs(math.log10(max(0.0, sim_seg["P_tot"][-1]) + 1.0) - math.log10(max(0.0, P_seg[-1]) + 1.0))
            )
            # Penalize host extinction mismatch at checkpoint
            ext_pen = 5.0 if ((sim_seg["B_tot"][-1] <= 0.0) != (B_seg[-1] <= 0.0)) else 0.0
            err = 0.5 * (b_e + p_e) + 0.25 * r_e + 0.25 * term_e + ext_pen
            st_assimilated = assimilate_macro_observables(
                sim_seg["final_state"], R_seg[-1], B_seg[-1], P_seg[-1]
            )
            scored.append((err, st_assimilated))

        scored.sort(key=lambda item: item[0])
        if stage_idx < len(checkpoints) - 2:
            # Deterministic systematic resampling with adaptive ESS-preserving weights
            ws_stage = adaptive_softmax_weights([e for e, _ in scored], target_ess_frac=0.35)
            cdf = []
            acc = 0.0
            for w in ws_stage:
                acc += w
                cdf.append(acc)
            cdf[-1] = 1.0
            new_states = []
            j_ptr = 0
            for k in range(N_SMC_PARTICLES):
                u = (k + 0.5) / N_SMC_PARTICLES
                while j_ptr < N_SMC_PARTICLES - 1 and cdf[j_ptr] < u:
                    j_ptr += 1
                new_states.append(list(scored[j_ptr][1]))
            states = new_states
        else:
            top_states = scored[:TOP_K_PARTICLES]

    # Adaptive softmax-weighted ensemble rollout on (96, 240] h
    weights = adaptive_softmax_weights([e for e, _ in top_states], target_ess_frac=0.50)

    n_test = int(round((T_TOTAL - T_FIT_MAX) / DT_OBS))
    logB_sum = [0.0] * n_test
    logP_sum = [0.0] * n_test
    ens_B_final = []
    ens_P_final = []

    for idx_k, (_, st96) in enumerate(top_states):
        w = weights[idx_k] / N_ROLLOUTS_PER_PARTICLE
        for r_idx in range(N_ROLLOUTS_PER_PARTICLE):
            sim_late = run_coev_simulation(
                mode,
                best_regime,
                seed=9000 + idx_k * 10 + r_idx,
                t_start=T_FIT_MAX,
                t_end=T_TOTAL,
                params=best_params,
                init_state=st96,
                stochastic=True,
            )
            for k in range(n_test):
                logB_sum[k] += w * math.log10(max(0.0, sim_late["B_tot"][k]) + 1.0)
                logP_sum[k] += w * math.log10(max(0.0, sim_late["P_tot"][k]) + 1.0)
            ens_B_final.append((w, sim_late["B_tot"][-1]))
            ens_P_final.append((w, sim_late["P_tot"][-1]))

    B_hat = list(B_true) + [max(0.0, 10.0 ** logB_sum[k] - 1.0) for k in range(n_test)]
    P_hat = list(P_true) + [max(0.0, 10.0 ** logP_sum[k] - 1.0) for k in range(n_test)]
    persist_prob = sum(
        w for (w, bf), (_, pf) in zip(ens_B_final, ens_P_final) if bf > PERSIST_THRESH and pf > PERSIST_THRESH
    )

    return {
        "pred_regime": best_regime,
        "B_hat": B_hat,
        "P_hat": P_hat,
        "pred_persist": persist_prob >= 0.5,
        "early_loss": best_loss,
    }


# ---------------------------------------------------------------------------
# Full benchmark evaluation
# ---------------------------------------------------------------------------
def run_benchmark() -> dict:
    t0 = time.time()
    n_fit = int(round(T_FIT_MAX / DT_OBS)) + 1  # 49 points: t in [0, 96]

    records = []
    all_nonneg = True
    all_mass_ok = True

    for mode, regime in CONFIGS:
        for seed in SEEDS:
            gt = run_coev_simulation(mode, regime, seed=seed, t_end=T_TOTAL)
            if gt["min_state"] < 0.0:
                all_nonneg = False
            if gt["max_C_tot"] > REF_PARAMS["R_in"] + EPS_TOL:
                all_mass_ok = False

            obs_early = {
                "mode": mode,
                "times": gt["times"][:n_fit],
                "R": gt["R"][:n_fit],
                "B_tot": gt["B_tot"][:n_fit],
                "P_tot": gt["P_tot"][:n_fit],
            }

            lv_res = fit_and_forecast_lv(obs_early)
            st_res = fit_and_forecast_structured(obs_early)

            B_test_true = gt["B_tot"][n_fit:]
            P_test_true = gt["P_tot"][n_fit:]

            lv_rmse_B = log_rmse(lv_res["B_hat"][n_fit:], B_test_true)
            lv_rmse_P = log_rmse(lv_res["P_hat"][n_fit:], P_test_true)
            lv_rmse_joint = 0.5 * (lv_rmse_B + lv_rmse_P)

            st_rmse_B = log_rmse(st_res["B_hat"][n_fit:], B_test_true)
            st_rmse_P = log_rmse(st_res["P_hat"][n_fit:], P_test_true)
            st_rmse_joint = 0.5 * (st_rmse_B + st_rmse_P)

            true_persist = (gt["B_tot"][-1] > PERSIST_THRESH) and (gt["P_tot"][-1] > PERSIST_THRESH)
            lv_persist = (lv_res["B_hat"][-1] > PERSIST_THRESH) and (lv_res["P_hat"][-1] > PERSIST_THRESH)

            records.append({
                "mode": mode,
                "true_regime": regime,
                "seed": seed,
                "max_C_tot": gt["max_C_tot"],
                "min_state": gt["min_state"],
                "lv_rmse_B": lv_rmse_B,
                "lv_rmse_P": lv_rmse_P,
                "lv_rmse_joint": lv_rmse_joint,
                "st_rmse_B": st_rmse_B,
                "st_rmse_P": st_rmse_P,
                "st_rmse_joint": st_rmse_joint,
                "pred_regime": st_res["pred_regime"],
                "true_persist": true_persist,
                "lv_persist": lv_persist,
                "st_persist": st_res["pred_persist"],
            })

    n_traj = len(records)
    lv_mean_joint = sum(r["lv_rmse_joint"] for r in records) / n_traj
    st_mean_joint = sum(r["st_rmse_joint"] for r in records) / n_traj
    rel_reduction = (lv_mean_joint - st_mean_joint) / lv_mean_joint

    tp_ard = sum(1 for r in records if r["true_regime"] == "ARD" and r["pred_regime"] == "ARD")
    fp_ard = sum(1 for r in records if r["true_regime"] == "FSD" and r["pred_regime"] == "ARD")
    fn_ard = sum(1 for r in records if r["true_regime"] == "ARD" and r["pred_regime"] == "FSD")
    tp_fsd = sum(1 for r in records if r["true_regime"] == "FSD" and r["pred_regime"] == "FSD")

    f1_ard = (2 * tp_ard) / (2 * tp_ard + fp_ard + fn_ard) if (2 * tp_ard + fp_ard + fn_ard) > 0 else 0.0
    f1_fsd = (2 * tp_fsd) / (2 * tp_fsd + fn_ard + fp_ard) if (2 * tp_fsd + fn_ard + fp_ard) > 0 else 0.0
    regime_acc = (tp_ard + tp_fsd) / n_traj
    regime_macro_f1 = 0.5 * (f1_ard + f1_fsd)

    lv_persist_acc = sum(1 for r in records if r["lv_persist"] == r["true_persist"]) / n_traj
    st_persist_acc = sum(1 for r in records if r["st_persist"] == r["true_persist"]) / n_traj

    det_a = run_coev_simulation("serial_transfer", "FSD", seed=101, t_end=T_TOTAL)
    det_b = run_coev_simulation("serial_transfer", "FSD", seed=101, t_end=T_TOTAL)
    deterministic_repro = (det_a["B_tot"] == det_b["B_tot"]) and (det_a["P_tot"] == det_b["P_tot"])

    elapsed = time.time() - t0
    summary = {
        "benchmark_id": "PHYS-20697-B1",
        "n_trajectories": n_traj,
        "elapsed_seconds": round(elapsed, 3),
        "invariants": {
            "non_negativity_pass": all_nonneg,
            "mass_balance_pass": all_mass_ok,
            "deterministic_reproducibility_pass": deterministic_repro,
        },
        "baseline_lv": {
            "mean_rmse_log_joint": round(lv_mean_joint, 4),
            "persistence_accuracy": round(lv_persist_acc, 4),
        },
        "structured_mechanistic": {
            "mean_rmse_log_joint": round(st_mean_joint, 4),
            "relative_rmse_reduction": round(rel_reduction, 4),
            "regime_accuracy": round(regime_acc, 4),
            "regime_macro_f1": round(regime_macro_f1, 4),
            "persistence_accuracy": round(st_persist_acc, 4),
        },
        "acceptance_checks": {
            "rmse_le_0_75": st_mean_joint <= 0.75,
            "rel_reduction_ge_0_25": rel_reduction >= 0.25,
            "regime_acc_ge_0_85": regime_acc >= 0.85,
            "regime_macro_f1_ge_0_85": regime_macro_f1 >= 0.85,
            "persist_acc_ge_0_90": st_persist_acc >= 0.90,
            "all_invariants_pass": all_nonneg and all_mass_ok and deterministic_repro,
        },
        "per_trajectory": records,
    }
    summary["acceptance_checks"]["all_pass"] = all(summary["acceptance_checks"].values())
    return summary


if __name__ == "__main__":
    out_dir = Path(__file__).resolve().parent
    results = run_benchmark()
    out_path = out_dir / "results.json"
    out_path.write_text(json.dumps(results, indent=2))
    print(json.dumps({k: v for k, v in results.items() if k != "per_trajectory"}, indent=2))
