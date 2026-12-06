"""Dual-species half-Talbot nanoparticle interferometry discriminator for PHYS-0002.

Breaks the single-species unmonitored phase-noise non-identifiability limit by
co-interfering hollow (M1) and solid (M2 = 3*M1) fused-silica nanospheres of
identical outer radius R at the common half-Talbot pulse interval
T = 0.5 * T_T(M2) = 1.5 * T_T(M1).

All physical constants follow CODATA 2018/2022 SI values. Deterministic with
fixed NumPy RNG seed.
"""
from __future__ import annotations

import json
import math
import pathlib
from dataclasses import dataclass
from typing import Any

import numpy as np

# CODATA 2018/2022 SI fundamental constants
H_PLANCK = 6.62607015e-34          # J s
HBAR = H_PLANCK / (2.0 * math.pi)  # J s
K_B = 1.380649e-23                 # J / K
C_LIGHT = 299792458.0              # m / s
G_NEWTON = 6.67430e-11             # m^3 / (kg s^2)
EPS0 = 8.8541878128e-12            # F / m
AMU = 1.66053906660e-27            # kg
E_CHARGE = 1.602176634e-19         # C

# Fused silica (SiO2) and cryogenic H2 reference material properties
RHO_SIO2 = 2200.0                  # kg / m^3
N_OPT_SIO2_532 = 1.4607            # refractive index at 532 nm
EPS_OPT_SIO2 = N_OPT_SIO2_532 ** 2
EPS_STAT_SIO2 = 3.90               # static relative permittivity
IM_CHI_SIO2_IR_CONSERVATIVE = 0.10 # conservative far-IR Im((eps-1)/(eps+2)) upper bound
RE_CHI_SIO2_IR = (EPS_STAT_SIO2 - 1.0) / (EPS_STAT_SIO2 + 2.0)
M_H2 = 2.01588 * AMU               # kg (cryogenic residual H2 gas)
ALPHA_H2 = 4.0 * math.pi * EPS0 * 0.80e-30  # C m^2 / V
I_H2_J = 15.4259 * E_CHARGE        # J
I_SIO2_J = 9.0 * E_CHARGE          # J

# Stationary peak of first-harmonic pure phase grating modulation J_2(x):
# J_2'(x_peak) = 0 at x_peak = 3.0542369282271404 -> J_2(x_peak) = 0.486499
J2_PEAK_ARG = 3.0542369282271404
J2_PEAK_VAL = 0.48649920046288854


@dataclass(frozen=True)
class BenchmarkConfig:
    name: str
    facility_class: str
    r_out_m: float
    mass_ratio_k: int
    d_grating_m: float
    p_gas_pa: float
    t_env_k: float
    t_int_k: float
    n_shots_per_species: int
    baseline_contrast_b: float
    baseline_ratio_uncert: float  # calibrated fractional uncertainty on b2/b1


PRIMARY_BENCHMARK = BenchmarkConfig(
    name="primary_20nm_microgravity",
    facility_class="ZARM Bremen Catapult (9.3 s) / MAQRO-class microgravity",
    r_out_m=20.0e-9,
    mass_ratio_k=3,
    d_grating_m=266.0e-9,       # 532 nm standing-wave optical grating
    p_gas_pa=3.0e-12,           # 3e-14 mbar cryogenic XHV at 20 K
    t_env_k=20.0,
    t_int_k=40.0,
    n_shots_per_species=50000,
    baseline_contrast_b=0.90,
    baseline_ratio_uncert=0.015,
)

TERRESTRIAL_BENCHMARK = BenchmarkConfig(
    name="near_term_15nm_drop_tower",
    facility_class="Hannover Einstein Elevator (4.0 s) / ZARM Bremen Drop (4.7 s)",
    r_out_m=15.0e-9,
    mass_ratio_k=3,
    d_grating_m=266.0e-9,
    p_gas_pa=1.0e-11,           # 1e-13 mbar cryogenic XHV at 20 K
    t_env_k=20.0,
    t_int_k=40.0,
    n_shots_per_species=50000,
    baseline_contrast_b=0.90,
    baseline_ratio_uncert=0.015,
)


def sphere_form_factor(kr: np.ndarray) -> np.ndarray:
    """Normalized Fourier transform of a uniform solid sphere: 3*(sin x - x cos x)/x^3."""
    kr = np.asarray(kr, dtype=np.float64)
    out = np.empty_like(kr)
    small = np.abs(kr) < 1e-4
    xs = kr[small]
    out[small] = 1.0 - (xs ** 2) / 10.0 + (xs ** 4) / 280.0
    xl = kr[~small]
    out[~small] = 3.0 * (np.sin(xl) - xl * np.cos(xl)) / (xl ** 3)
    return out


def mass_ft_shell(k: np.ndarray, r_out: float, r_in: float, rho: float) -> np.ndarray:
    """Exact 3D Fourier transform mu_tilde(k) of a spherical shell [r_in, r_out]."""
    v_out = (4.0 / 3.0) * math.pi * (r_out ** 3)
    ft_out = v_out * sphere_form_factor(k * r_out)
    if r_in <= 0.0:
        return rho * ft_out
    v_in = (4.0 / 3.0) * math.pi * (r_in ** 3)
    ft_in = v_in * sphere_form_factor(k * r_in)
    return rho * (ft_out - ft_in)


def polarizability_shell(r_out: float, f_cav: float, eps_s: float) -> float:
    """Exact Clausius-Mossotti / Bohren-Huffman polarizability (SI: C m^2 / V)."""
    num = (eps_s - 1.0) * (2.0 * eps_s + 1.0) * (1.0 - f_cav)
    den = (eps_s + 2.0) * (2.0 * eps_s + 1.0) - 2.0 * ((eps_s - 1.0) ** 2) * f_cav
    return 4.0 * math.pi * EPS0 * (r_out ** 3) * (num / den)


def csl_rate_at_sep(
    d: float,
    r_out: float,
    r_in: float,
    rho: float,
    lam: float,
    r_c: float,
    n_k: int = 2000,
) -> float:
    """Exact CSL decoherence rate Gamma_CSL(d) [s^-1] via 1D radial k-quadrature."""
    if d <= 0.0 or lam <= 0.0:
        return 0.0
    k_max = 10.0 / r_c
    dk = k_max / n_k
    k = (np.arange(n_k, dtype=np.float64) + 0.5) * dk
    mt = mass_ft_shell(k, r_out, r_in, rho)
    kd = k * d
    sinc_kd = np.where(kd < 1e-6, 1.0 - (kd ** 2) / 6.0, np.sin(kd) / kd)
    integrand = (k ** 2) * np.exp(-((k * r_c) ** 2)) * (mt ** 2) * (1.0 - sinc_kd)
    prefactor = 4.0 * lam * (r_c ** 3) / (math.sqrt(math.pi) * (AMU ** 2))
    return float(prefactor * np.sum(integrand) * dk)


def dp_rate_at_sep(
    d: float,
    r_out: float,
    r_in: float,
    rho: float,
    r0: float,
    n_k: int = 2500,
) -> float:
    """Exact Diosi-Penrose gravitational decoherence rate Gamma_DP(d) [s^-1]."""
    if d <= 0.0:
        return 0.0
    k_max = 80.0 / max(r_out, r0)
    dk = k_max / n_k
    k = (np.arange(n_k, dtype=np.float64) + 0.5) * dk
    mt = mass_ft_shell(k, r_out, r_in, rho)
    kd = k * d
    sinc_kd = np.where(kd < 1e-6, 1.0 - (kd ** 2) / 6.0, np.sin(kd) / kd)
    integrand = (mt ** 2) * np.exp(-((k * r0) ** 2)) * (1.0 - sinc_kd)
    return float((2.0 * G_NEWTON / (math.pi * HBAR)) * np.sum(integrand) * dk)


def bbr_ea_rate_at_sep(d: float, v_mat: float, temp_k: float, im_chi: float, n_u: int = 1200) -> float:
    """Exact Planck-integral BBR emission or absorption decoherence rate [s^-1]."""
    if d <= 0.0 or v_mat <= 0.0 or temp_k <= 0.0:
        return 0.0
    k_th = K_B * temp_k / (HBAR * C_LIGHT)
    u_max = 32.0
    du = u_max / n_u
    u = (np.arange(n_u, dtype=np.float64) + 0.5) * du
    kd = (u * k_th) * d
    sinc_kd = np.where(kd < 1e-6, 1.0 - (kd ** 2) / 6.0, np.sin(kd) / kd)
    bose = 1.0 / np.expm1(u)
    integrand = (u ** 3) * bose * (1.0 - sinc_kd)
    return float((3.0 * C_LIGHT * v_mat * im_chi / (math.pi ** 2)) * (k_th ** 4) * np.sum(integrand) * du)


def bbr_scatt_rate_lw(d: float, v_eff: float, temp_k: float, re_chi: float) -> float:
    """Long-wavelength Rayleigh BBR scattering decoherence rate [s^-1] (Romero-Isart 2011)."""
    if d <= 0.0 or v_eff <= 0.0 or temp_k <= 0.0:
        return 0.0
    r_eff_6 = (3.0 * v_eff / (4.0 * math.pi)) ** 2
    k_th = K_B * temp_k / (HBAR * C_LIGHT)
    zeta9 = 1.0020083928260822
    lam_sc = (8.0 * math.factorial(8) * zeta9 / (9.0 * math.pi)) * C_LIGHT * r_eff_6 * (re_chi ** 2) * (k_th ** 9)
    return float(lam_sc * d * d)


def gas_rates(p_gas_pa: float, t_env_k: float, r_out: float, alpha_opt_1: float, alpha_opt_2: float) -> dict[str, float]:
    """Residual H2 collisional decoherence rates: geometric hard-sphere + point-dipole vdW upper bound."""
    n_gas = p_gas_pa / (K_B * t_env_k)
    v_bar = math.sqrt(8.0 * K_B * t_env_k / (math.pi * M_H2))
    sigma_geom = 2.0 * math.pi * (r_out ** 2)  # optical-theorem diffractive hard sphere

    def sigma_vdw(alpha_np: float) -> float:
        c6 = 1.5 * (alpha_np * ALPHA_H2 / ((4.0 * math.pi * EPS0) ** 2)) * (I_H2_J * I_SIO2_J / (I_H2_J + I_SIO2_J))
        return 8.0828 * ((c6 / (HBAR * v_bar)) ** 0.4)

    sv1 = sigma_vdw(alpha_opt_1)
    sv2 = sigma_vdw(alpha_opt_2)
    return {
        "n_gas_m3": n_gas,
        "v_bar_m_s": v_bar,
        "sigma_geom_m2": sigma_geom,
        "sigma_vdw_1_m2": sv1,
        "sigma_vdw_2_m2": sv2,
        "gamma_geom_s_inv": n_gas * v_bar * sigma_geom,
        "gamma_vdw_1_s_inv": n_gas * v_bar * sv1,
        "gamma_vdw_2_s_inv": n_gas * v_bar * sv2,
    }


def integrate_triangle_trajectory(d_max: float, t_half: float, rate_fn, n_t: int = 40) -> float:
    """Integrate Gamma(d(t)) over symmetric 3-grating Talbot-Lau trajectory t in [0, 2*t_half]."""
    dt = t_half / n_t
    total = 0.0
    for j in range(n_t):
        frac = (j + 0.5) / n_t
        total += rate_fn(d_max * frac)
    return 2.0 * total * dt


def evaluate_benchmark(cfg: BenchmarkConfig) -> dict[str, Any]:
    """Compute exact geometry, Talbot resonance, environmental budget, and CSL/DP kernels."""
    assert cfg.mass_ratio_k % 2 == 1 and cfg.mass_ratio_k >= 3, "Use odd integer k>=3 for half-Talbot resonance"
    r_out = cfg.r_out_m
    f_cav = 1.0 - 1.0 / cfg.mass_ratio_k
    r_in = r_out * (f_cav ** (1.0 / 3.0))
    wall_m = r_out - r_in
    v_tot = (4.0 / 3.0) * math.pi * (r_out ** 3)
    v_mat_1 = v_tot / cfg.mass_ratio_k
    v_mat_2 = v_tot

    m2 = RHO_SIO2 * v_mat_2
    m1 = RHO_SIO2 * v_mat_1

    t_t2 = m2 * (cfg.d_grating_m ** 2) / H_PLANCK
    t_t1 = m1 * (cfg.d_grating_m ** 2) / H_PLANCK
    t_half = 0.5 * t_t2  # Exact 1/2 Talbot time for M2, exact k/2 Talbot time for M1
    t_total = 2.0 * t_half

    # Verify exact half-Talbot phase-grating resonance: |sin(pi * T / T_T)| == 1 for both species
    sin_mod_1 = abs(math.sin(math.pi * t_half / t_t1))
    sin_mod_2 = abs(math.sin(math.pi * t_half / t_t2))

    d2_max = (t_half / t_t2) * cfg.d_grating_m  # 0.5 * d_g
    d1_max = (t_half / t_t1) * cfg.d_grating_m  # (k/2) * d_g

    a_opt_1 = polarizability_shell(r_out, f_cav, EPS_OPT_SIO2)
    a_opt_2 = polarizability_shell(r_out, 0.0, EPS_OPT_SIO2)
    a_stat_1 = polarizability_shell(r_out, f_cav, EPS_STAT_SIO2)
    a_stat_2 = polarizability_shell(r_out, 0.0, EPS_STAT_SIO2)

    # Environmental budget
    phi_bbr_1 = integrate_triangle_trajectory(
        d1_max,
        t_half,
        lambda d: bbr_ea_rate_at_sep(d, v_mat_1, cfg.t_int_k, IM_CHI_SIO2_IR_CONSERVATIVE)
        + bbr_ea_rate_at_sep(d, v_mat_1, cfg.t_env_k, IM_CHI_SIO2_IR_CONSERVATIVE)
        + bbr_scatt_rate_lw(d, v_mat_1, cfg.t_env_k, RE_CHI_SIO2_IR),
    )
    phi_bbr_2 = integrate_triangle_trajectory(
        d2_max,
        t_half,
        lambda d: bbr_ea_rate_at_sep(d, v_mat_2, cfg.t_int_k, IM_CHI_SIO2_IR_CONSERVATIVE)
        + bbr_ea_rate_at_sep(d, v_mat_2, cfg.t_env_k, IM_CHI_SIO2_IR_CONSERVATIVE)
        + bbr_scatt_rate_lw(d, v_mat_2, cfg.t_env_k, RE_CHI_SIO2_IR),
    )
    delta_bbr = phi_bbr_2 - phi_bbr_1  # Strictly negative (conservative)

    g = gas_rates(cfg.p_gas_pa, cfg.t_env_k, r_out, a_opt_1, a_opt_2)
    phi_gas_geom = t_total * g["gamma_geom_s_inv"]
    delta_vdw_upper = t_total * (g["gamma_vdw_2_s_inv"] - g["gamma_vdw_1_s_inv"])

    # Conservative environmental bounds on Delta_env = Phi_env_2 - Phi_env_1:
    # Upper bound for collapse detection: ignore helpful negative BBR shift, include full point-dipole vdW diff
    delta_env_max = max(0.0, delta_vdw_upper)
    # Lower bound for collapse exclusion: include full negative BBR shift, assume zero vdW diff
    delta_env_min = delta_bbr

    # CSL differential sensitivity kernel K_CSL(r_c) = (Phi_CSL_2 - Phi_CSL_1) / lambda [s]
    r_c_grid = [3.0e-8, 5.0e-8, 1.0e-7, 2.0e-7, 5.0e-7, 1.0e-6, 3.0e-6]
    csl_kernels = {}
    for r_c in r_c_grid:
        k1 = integrate_triangle_trajectory(
            d1_max, t_half, lambda d, rc=r_c: csl_rate_at_sep(d, r_out, r_in, RHO_SIO2, 1.0, rc, n_k=1200)
        )
        k2 = integrate_triangle_trajectory(
            d2_max, t_half, lambda d, rc=r_c: csl_rate_at_sep(d, r_out, 0.0, RHO_SIO2, 1.0, rc, n_k=1200)
        )
        csl_kernels[f"{r_c:.1e}"] = {
            "r_c_m": r_c,
            "k1_s": k1,
            "k2_s": k2,
            "k_diff_s": k2 - k1,
            "ratio_k2_k1": k2 / k1 if k1 > 0 else 0.0,
        }

    # Diosi-Penrose check at R0 = 3.0e-10 m (just above Majorana 2.54e-10 m bound)
    phi_dp_1 = integrate_triangle_trajectory(
        d1_max, t_half, lambda d: dp_rate_at_sep(d, r_out, r_in, RHO_SIO2, 3.0e-10, n_k=1200)
    )
    phi_dp_2 = integrate_triangle_trajectory(
        d2_max, t_half, lambda d: dp_rate_at_sep(d, r_out, 0.0, RHO_SIO2, 3.0e-10, n_k=1200)
    )

    return {
        "name": cfg.name,
        "facility_class": cfg.facility_class,
        "r_out_nm": r_out * 1e9,
        "r_in_nm": r_in * 1e9,
        "wall_thickness_nm": wall_m * 1e9,
        "mass_ratio_k": cfg.mass_ratio_k,
        "m1_amu": m1 / AMU,
        "m2_amu": m2 / AMU,
        "d_grating_nm": cfg.d_grating_m * 1e9,
        "t_half_s": t_half,
        "t_total_s": t_total,
        "sin_mod_1": sin_mod_1,
        "sin_mod_2": sin_mod_2,
        "d1_max_nm": d1_max * 1e9,
        "d2_max_nm": d2_max * 1e9,
        "alpha_opt_ratio_2_1": a_opt_2 / a_opt_1,
        "alpha_stat_over_m_ratio_2_1": (a_stat_2 / m2) / (a_stat_1 / m1),
        "p_gas_pa": cfg.p_gas_pa,
        "t_env_k": cfg.t_env_k,
        "t_int_k": cfg.t_int_k,
        "phi_gas_geom": phi_gas_geom,
        "sigma_geom_m2": g["sigma_geom_m2"],
        "sigma_vdw_1_m2": g["sigma_vdw_1_m2"],
        "sigma_vdw_2_m2": g["sigma_vdw_2_m2"],
        "delta_vdw_upper": delta_vdw_upper,
        "phi_bbr_1": phi_bbr_1,
        "phi_bbr_2": phi_bbr_2,
        "delta_bbr": delta_bbr,
        "delta_env_min": delta_env_min,
        "delta_env_max": delta_env_max,
        "csl_kernels": csl_kernels,
        "dp_r0_3e10": {
            "phi_dp_1": phi_dp_1,
            "phi_dp_2": phi_dp_2,
            "delta_dp": phi_dp_2 - phi_dp_1,
        },
    }


def hoeffding_radius(n: int, bound_b: float, alpha: float) -> float:
    """Exact coordinate-union Hoeffding radial bound: 2*B*sqrt(log(4/alpha)/n)."""
    return 2.0 * bound_b * math.sqrt(math.log(4.0 / alpha) / n)


def simulate_four_phase_stream(
    rng: np.random.Generator,
    n_shots: int,
    visibility: float,
    hidden_c: float,
    phase_offset: float = 0.0,
) -> np.ndarray:
    """Simulate 4-phase randomized demodulation Z = 2*Y*exp(i*phi) with adversarial hidden phase H.

    H takes +arccos(hidden_c) or -arccos(hidden_c) with probability 1/2 each,
    completely invisible to all instruments (exact Stage C adversarial model).
    """
    k_idx = rng.integers(0, 4, size=n_shots)
    phi = k_idx * (0.5 * math.pi)
    h_mag = math.acos(hidden_c)
    h_sign = rng.choice(np.array([-1.0, 1.0]), size=n_shots)
    theta_hidden = h_sign * h_mag
    p_plus = 0.5 + 0.5 * visibility * np.cos(phi - theta_hidden - phase_offset)
    y = np.where(rng.random(n_shots) < p_plus, 1.0, -1.0)
    phases = np.array([1.0 + 0.0j, 0.0 + 1.0j, -1.0 + 0.0j, 0.0 - 1.0j])[k_idx]
    return 2.0 * y * phases


def dual_species_certificate(
    z1: np.ndarray,
    z2: np.ndarray,
    r_b_low: float,
    r_b_high: float,
    delta_env_min: float,
    delta_env_max: float,
    k_csl_diff: float,
    alpha: float = 0.05,
) -> dict[str, Any]:
    """Finite-sample Hoeffding certificate for dual-species log-visibility ratio."""
    # Split alpha/2 equally between species 1 and species 2 streams
    r1 = hoeffding_radius(len(z1), 2.0, alpha / 2.0)
    r2 = hoeffding_radius(len(z2), 2.0, alpha / 2.0)
    m1 = float(abs(np.mean(z1)))
    m2 = float(abs(np.mean(z2)))
    l1, u1 = max(0.0, m1 - r1), min(1.0, m1 + r1)
    l2, u2 = max(0.0, m2 - r2), min(1.0, m2 + r2)

    delta_point = -math.log((m2 / m1) / (0.5 * (r_b_low + r_b_high))) if (m1 > 0 and m2 > 0) else float("inf")
    # Conservative lower bound on excess heavy-species attenuation Delta = Phi2 - Phi1
    delta_low = -math.log(u2 / (l1 * r_b_low)) if (l1 > 0 and u2 > 0) else float("-inf")
    # Conservative upper bound on Delta (for setting CSL exclusion limit when null holds)
    delta_high = -math.log(l2 / (u1 * r_b_high)) if (l2 > 0 and u1 > 0) else float("inf")

    excess_certified = bool(delta_low > delta_env_max)
    lam_excl = (
        max(0.0, delta_high - delta_env_min) / k_csl_diff
        if (math.isfinite(delta_high) and k_csl_diff > 0)
        else float("inf")
    )
    lam_lower = (
        max(0.0, delta_low - delta_env_max) / k_csl_diff
        if (math.isfinite(delta_low) and k_csl_diff > 0)
        else 0.0
    )

    return {
        "m1": m1,
        "l1": l1,
        "u1": u1,
        "m2": m2,
        "l2": l2,
        "u2": u2,
        "hoeffding_r": r1,
        "delta_point": delta_point,
        "delta_low_95": delta_low,
        "delta_high_95": delta_high,
        "delta_env_min": delta_env_min,
        "delta_env_max": delta_env_max,
        "excess_collapse_certified": excess_certified,
        "lambda_lower_95_s_inv": lam_lower,
        "lambda_excl_95_s_inv": lam_excl,
    }


def run_synthetic_scenarios(bench: dict[str, Any], cfg: BenchmarkConfig, seed: int = 20261130) -> dict[str, Any]:
    """Run adversarial hidden-phase and unexcluded-CSL scenarios with fixed seed."""
    rng = np.random.default_rng(seed)
    k1 = bench["csl_kernels"]["1.0e-07"]["k1_s"]
    k2 = bench["csl_kernels"]["1.0e-07"]["k2_s"]
    k_diff = bench["csl_kernels"]["1.0e-07"]["k_diff_s"]

    phi_env_1 = bench["phi_gas_geom"] + bench["phi_bbr_1"]
    phi_env_2 = bench["phi_gas_geom"] + bench["phi_bbr_2"]
    r_b_low = 1.0 - cfg.baseline_ratio_uncert
    r_b_high = 1.0 + cfg.baseline_ratio_uncert

    def eval_case(lam_true: float, hidden_c: float, mismatch_b2_factor: float = 1.0) -> dict[str, Any]:
        v1 = cfg.baseline_contrast_b * math.exp(-(phi_env_1 + lam_true * k1))
        v2 = (cfg.baseline_contrast_b * mismatch_b2_factor) * math.exp(-(phi_env_2 + lam_true * k2))
        z1 = simulate_four_phase_stream(rng, cfg.n_shots_per_species, v1, hidden_c)
        z2 = simulate_four_phase_stream(rng, cfg.n_shots_per_species, v2, hidden_c)
        cert = dual_species_certificate(
            z1, z2, r_b_low, r_b_high, bench["delta_env_min"], bench["delta_env_max"], k_diff, alpha=0.05
        )
        cert["true_lambda_s_inv"] = lam_true
        cert["hidden_classical_c"] = hidden_c
        cert["true_v1_before_hidden"] = v1
        cert["true_v2_before_hidden"] = v2
        cert["true_effective_v1"] = v1 * hidden_c
        cert["true_effective_v2"] = v2 * hidden_c
        return cert

    return {
        "seed": seed,
        "n_shots_per_species": cfg.n_shots_per_species,
        "qm_null_clean": eval_case(lam_true=0.0, hidden_c=1.0),
        "qm_null_adversarial_hidden_phase_c066": eval_case(lam_true=0.0, hidden_c=0.66),
        "csl_unexcluded_5e16_with_hidden_phase_c066": eval_case(lam_true=5.0e-16, hidden_c=0.66),
        "csl_unexcluded_1e15_clean": eval_case(lam_true=1.0e-15, hidden_c=1.0),
        "csl_grw_1e16_clean": eval_case(lam_true=1.0e-16, hidden_c=1.0),
    }


def compute_exclusion_curves(primary: dict[str, Any], terrestrial: dict[str, Any]) -> list[dict[str, Any]]:
    """Compute conservative 95% CSL exclusion reach across r_C vs published benchmarks."""
    # Reference published bounds at r_C = 1e-7 m (for summary comparison):
    # - Majorana Demonstrator X-ray (Arnquist et al., PRL 129, 080401 (2022)): 2.6e-11 s^-1 (white noise only)
    # - Layered cantilever (Vinante et al., PRL 125, 100404 (2020)): ~2.0e-11 to 3.0e-10 s^-1 (low freq)
    # - Toros & Bassi (J. Phys. A 51, 115302 (2018)) theoretical lower bound: ~1e-17 s^-1; GRW: 1e-16 s^-1
    rows = []
    # Conservative delta_high under clean null with 16,000 shots per species (v1~v2~0.65 -> r~0.070 -> delta_high ~ 0.48)
    # Compute exact expected clean-null exclusion limit for both benchmarks across r_C:
    for bench, cfg in ((primary, PRIMARY_BENCHMARK), (terrestrial, TERRESTRIAL_BENCHMARK)):
        phi_env_1 = bench["phi_gas_geom"] + bench["phi_bbr_1"]
        phi_env_2 = bench["phi_gas_geom"] + bench["phi_bbr_2"]
        v1 = cfg.baseline_contrast_b * math.exp(-phi_env_1)
        v2 = cfg.baseline_contrast_b * math.exp(-phi_env_2)
        r_hoeff = hoeffding_radius(cfg.n_shots_per_species, 2.0, 0.025)
        r_b_high = 1.0 + cfg.baseline_ratio_uncert
        delta_high_expected = -math.log(max(1e-9, v2 - r_hoeff) / ((v1 + r_hoeff) * r_b_high))
        delta_budget = delta_high_expected - bench["delta_env_min"]
        for key, item in bench["csl_kernels"].items():
            kd = item["k_diff_s"]
            rows.append({
                "benchmark": bench["name"],
                "r_c_m": item["r_c_m"],
                "k_diff_s": kd,
                "delta_high_expected_95": delta_high_expected,
                "lambda_excl_expected_95_s_inv": delta_budget / kd if kd > 0 else None,
            })
    return rows


def main() -> None:
    primary = evaluate_benchmark(PRIMARY_BENCHMARK)
    terrestrial = evaluate_benchmark(TERRESTRIAL_BENCHMARK)
    primary_sim = run_synthetic_scenarios(primary, PRIMARY_BENCHMARK, seed=20261130)
    terrestrial_sim = run_synthetic_scenarios(terrestrial, TERRESTRIAL_BENCHMARK, seed=20261131)
    exclusion_curves = compute_exclusion_curves(primary, terrestrial)

    out = {
        "schema": "phys-0002-dual-species-csl-v1",
        "published_reference_bounds_at_rc_1e7": {
            "majorana_xray_white_csl_s_inv": 2.6e-11,
            "majorana_citation": "Arnquist et al., Phys. Rev. Lett. 129, 080401 (2022); Erratum PRL 130, 239902 (2023)",
            "cantilever_layered_s_inv": 3.0e-10,
            "cantilever_citation": "Vinante et al., Phys. Rev. Lett. 125, 100404 (2020)",
            "grw_benchmark_s_inv": 1.0e-16,
            "theoretical_lower_bound_s_inv": 1.0e-17,
            "lower_bound_citation": "Toros & Bassi, J. Phys. A 51, 115302 (2018)",
        },
        "benchmarks": {
            "primary_20nm_microgravity": primary,
            "near_term_15nm_drop_tower": terrestrial,
        },
        "synthetic_verification": {
            "primary_20nm_microgravity": primary_sim,
            "near_term_15nm_drop_tower": terrestrial_sim,
        },
        "expected_95pct_exclusion_curves": exclusion_curves,
    }

    out_path = pathlib.Path(__file__).resolve().parent / "results.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}")
    print(f"Primary (20nm, 2T={primary['t_total_s']:.2f}s):")
    print(f"  QM null + hidden phase c=0.66 -> excess_certified={primary_sim['qm_null_adversarial_hidden_phase_c066']['excess_collapse_certified']}, "
          f"lambda_excl_95={primary_sim['qm_null_adversarial_hidden_phase_c066']['lambda_excl_95_s_inv']:.3e} s^-1")
    print(f"  CSL 5e-16 + hidden phase c=0.66 -> excess_certified={primary_sim['csl_unexcluded_5e16_with_hidden_phase_c066']['excess_collapse_certified']}, "
          f"delta_low={primary_sim['csl_unexcluded_5e16_with_hidden_phase_c066']['delta_low_95']:.4f} > env_max={primary['delta_env_max']:.4f}")
    print(f"  QM null clean -> lambda_excl_95={primary_sim['qm_null_clean']['lambda_excl_95_s_inv']:.3e} s^-1")
    print(f"Terrestrial (15nm, 2T={terrestrial['t_total_s']:.2f}s):")
    print(f"  QM null + hidden phase c=0.66 -> excess_certified={terrestrial_sim['qm_null_adversarial_hidden_phase_c066']['excess_collapse_certified']}, "
          f"lambda_excl_95={terrestrial_sim['qm_null_adversarial_hidden_phase_c066']['lambda_excl_95_s_inv']:.3e} s^-1")
    print(f"  QM null clean -> lambda_excl_95={terrestrial_sim['qm_null_clean']['lambda_excl_95_s_inv']:.3e} s^-1")


if __name__ == "__main__":
    main()
