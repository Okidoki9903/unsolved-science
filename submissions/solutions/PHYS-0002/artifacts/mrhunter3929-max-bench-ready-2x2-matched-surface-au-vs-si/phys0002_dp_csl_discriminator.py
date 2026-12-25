#!/usr/bin/env python3
"""
PHYS-0002: Quantitative Optomechanical Discriminator between
Unitary QM / Decoherence / Everettian Branching, Continuous Spontaneous
Localization (CSL), and Diósi-Penrose (DP) Gravitational Collapse.

Pure Python 3.10+ (standard library only).

Conventions (stated explicitly):
  1. Single-sided force-noise PSD S_FF^(1) satisfies
       S_FF^(1) = 4 D_p = 4 hbar^2 Lambda,
     matching the thermal fluctuation-dissipation relation
       S_FF^(1),th = 4 k_B T m omega_0 / Q.
  2. Standard mass-proportional CSL (reference nucleon mass m_0 = 1 amu):
       Lambda_CSL = (lambda / (4 r_C^2)) * (M / m_0)^2 * f_CSL(R / r_C),
       f_CSL(x)   = (6 / x^4) * [1 - 2/x^2 + (1 + 2/x^2) * exp(-x^2)].
     Equivalently, in k-space for a uniform sphere of radius R and density rho:
       Lambda_CSL = (lambda * r_C^3) / (3 pi^(3/2) m_0^2) * int_0^inf dk k^4 exp(-k^2 r_C^2) |rho_tilde(k)|^2.
  3. Gaussian-smeared Diósi-Penrose (DP) model with cutoff length R_0:
       Gamma_DP(dx) = (G / (hbar (2 pi)^3)) * int d^3k (4 pi / k^2) exp(-k^2 R_0^2) |rho_tilde(k)|^2 (1 - cos(k.dx)),
       Lambda_DP    = (G / (3 pi hbar)) * int_0^inf dk k^2 exp(-k^2 R_0^2) |rho_tilde(k)|^2,
       S_FF^(1),DP  = (4 hbar G / (3 pi)) * int_0^inf dk k^2 exp(-k^2 R_0^2) |rho_tilde(k)|^2.
     (Note: factor-of-2 conventions exist in the literature for Gamma_DP; here
     the prefactor is G/hbar, giving point-mass limit Lambda_DP = G M^2 / (12 sqrt(pi) hbar R_0^3).)
  4. Thermal PSD sensitivity floor for integration time tau at SNR = 5 (5-sigma)
     using the radiometer/periodogram uncertainty on white force noise PSD
     (sigma_S / S_th = 1 / sqrt(B * tau), taking effective measurement bandwidth B = omega_0 / Q):
       Delta_S_min(5 sigma) = 5 * S_FF^(1),th / sqrt(B * tau).
     (Wait: for a high-Q resonator driven by white noise over bandwidth B >> omega_0/Q
     in resonant detection, the force-noise estimate variance obeys
     sigma_S / S_th ~ sqrt(2 / (N_modes * tau * gamma)) with gamma = omega_0/Q; we use
     the conservative single-mode scaling 1 / sqrt(f_0 * tau / Q).)

Usage:
  python phys0002_dp_csl_discriminator.py
"""
from __future__ import annotations

import json
import math
import sys

# Physical constants (SI, CODATA 2018)
HBAR = 1.054571817e-34      # J s
G_NEWTON = 6.67430e-11      # m^3 kg^-1 s^-2
K_B = 1.380649e-23          # J K^-1
AMU = 1.66053906660e-27     # kg

# Material mass densities (kg / m^3)
RHO_AU = 19300.0
RHO_SI = 2329.0
RHO_W = 19250.0


def sphere_form_factor(u: float) -> float:
    """Normalized uniform-sphere Fourier form factor: 3*(sin u - u*cos u)/u^3."""
    if u < 1e-3:
        u2 = u * u
        return 1.0 - u2 / 10.0 + (u2 * u2) / 280.0 - (u2 * u2 * u2) / 15120.0
    return 3.0 * (math.sin(u) - u * math.cos(u)) / (u * u * u)


def csl_f_analytic(x: float) -> float:
    """Closed-form geometric suppression factor f_CSL(x) for x = R / r_C."""
    if x < 1e-2:
        x2 = x * x
        return 1.0 - (3.0 / 5.0) * x2 + (3.0 / 14.0) * x2 * x2
    x2 = x * x
    return (6.0 / (x2 * x2)) * (1.0 - 2.0 / x2 + (1.0 + 2.0 / x2) * math.exp(-x2))


def csl_sff_analytic(R: float, rho: float, lam: float, r_C: float) -> float:
    M = (4.0 / 3.0) * math.pi * (R ** 3) * rho
    lam_rate = (lam / (4.0 * r_C * r_C)) * ((M / AMU) ** 2) * csl_f_analytic(R / r_C)
    return 4.0 * HBAR * HBAR * lam_rate


def simpson_log_and_lin(func, a: float, b: float, n: int) -> float:
    """Composite Simpson rule on [a, b] with even n."""
    if n % 2:
        n += 1
    h = (b - a) / n
    s = func(a) + func(b)
    for i in range(1, n):
        x = a + i * h
        s += (4.0 if i % 2 else 2.0) * func(x)
    return s * h / 3.0


def csl_sff_quad(R: float, rho: float, lam: float, r_C: float) -> float:
    """Direct k-space quadrature verification of S_FF^(1),CSL."""
    M = (4.0 / 3.0) * math.pi * (R ** 3) * rho
    k_max = 10.0 / r_C
    # Use enough panels to resolve sin(kR) accurately
    n_osc = int(math.ceil(k_max * R / math.pi))
    n = max(400, 40 * n_osc)
    def integrand(k: float) -> float:
        ff = sphere_form_factor(k * R)
        return (k ** 4) * math.exp(-(k * r_C) ** 2) * (ff * ff)
    integral = simpson_log_and_lin(integrand, 0.0, k_max, n)
    lam_rate = (2.0 * lam * (r_C ** 3) / (3.0 * math.sqrt(math.pi))) * ((M / AMU) ** 2) * integral
    return 4.0 * HBAR * HBAR * lam_rate


def dp_sff_continuum(R: float, rho: float, R_0: float) -> float:
    """
    Exact k-space quadrature for S_FF^(1),DP (uniform continuum sphere of radius R, density rho).
    Splits integration into [0, k_split] (resolving oscillations) and tail [k_split, k_max].
    """
    M = (4.0 / 3.0) * math.pi * (R ** 3) * rho
    k_max = 8.0 / R_0
    # For R >> R_0, the exact asymptotic continuum result of
    # int_0^inf dk k^2 exp(-k^2 R_0^2) |3(sin kR - kR cos kR)/(kR)^3|^2
    # uses sin^2(kR) -> 1/2 for k*R >> 1!
    # Split cleanly at k_split = min(k_max, max(300.0 / R, 0.0)):
    k_split = 300.0 / R
    if k_max <= k_split:
        n_osc = int(math.ceil(k_max * R / math.pi))
        n = max(800, 48 * n_osc)
        def ig(k: float) -> float:
            ff = sphere_form_factor(k * R)
            return (k * k) * math.exp(-(k * R_0) ** 2) * (ff * ff)
        integral = simpson_log_and_lin(ig, 0.0, k_max, n)
    else:
        # Oscillatory low-k part [0, k_split]
        n1 = max(2400, 32 * int(math.ceil(k_split * R / math.pi)))
        def ig1(k: float) -> float:
            ff = sphere_form_factor(k * R)
            return (k * k) * math.exp(-(k * R_0) ** 2) * (ff * ff)
        part1 = simpson_log_and_lin(ig1, 0.0, k_split, n1)
        # Smooth envelope for k >= k_split:
        # ff(kR)^2 ~ (9 / (kR)^6) * [(kR)^2 cos^2(kR) + sin^2(kR) - kR sin(2kR)]
        # Phase-averaged over one oscillation: cos^2 -> 1/2, sin^2 -> 1/2, sin(2kR) -> 0:
        # k^2 * ff^2 -> (9 / (2 R^4 k^2)) + (9 / (2 R^6 k^4))
        # Integrating [k_split, inf) with exp(-k^2 R_0^2):
        # I_2(a) = int_a^inf dk exp(-k^2 R_0^2) / k^2 = exp(-a^2 R_0^2)/a - sqrt(pi) R_0 erfc(a R_0)
        a = k_split
        ar = a * R_0
        i2 = math.exp(-ar * ar) / a - math.sqrt(math.pi) * R_0 * math.erfc(ar)
        # I_4(a) = int_a^inf dk exp(-k^2 R_0^2) / k^4 = exp(-a^2 R_0^2)/(3 a^3) - (2 R_0^2 / 3) I_2(a)
        i4 = math.exp(-ar * ar) / (3.0 * a ** 3) - (2.0 * R_0 * R_0 / 3.0) * i2
        part2 = (9.0 / (2.0 * R ** 4)) * i2 + (9.0 / (2.0 * R ** 6)) * i4
        integral = part1 + part2

    return (4.0 * HBAR * G_NEWTON / (3.0 * math.pi)) * (M * M) * integral


def dp_sff_continuum_parseval(R: float, rho: float) -> float:
    """
    Exact R >> R_0 Parseval limit of continuum DP for a uniform sphere:
      int_0^inf dk k^2 |rho_tilde(k)|^2 = 2 pi^2 rho^2 V = (8 pi^3 / 3) rho^2 R^3
      => S_FF^(1),DP_cont = (32 pi^2 / 9) * hbar * G * rho^2 * R^3.
    """
    return (32.0 * (math.pi ** 2) / 9.0) * HBAR * G_NEWTON * (rho ** 2) * (R ** 3)


def dp_continuum_over_sth_analytic(rho: float, f_0: float, Q: float, T: float) -> float:
    """
    Exact R-independent thermal-noise ratio for a uniform continuum sphere (R >> R_0):
      S_FF^(1),DP_cont / S_FF^(1),th = (2 pi / 3) * (hbar * G * rho * Q) / (k_B * T * omega_0).
    """
    omega_0 = 2.0 * math.pi * f_0
    return (2.0 * math.pi / 3.0) * (HBAR * G_NEWTON * rho * Q) / (K_B * T * omega_0)


def dp_sff_point_limit(M: float, R_0: float) -> float:
    """Exact R << R_0 point-mass limit."""
    lam_dp = G_NEWTON * M * M / (12.0 * math.sqrt(math.pi) * HBAR * (R_0 ** 3))
    return 4.0 * HBAR * HBAR * lam_dp


def dp_sff_granular_nuclei(R: float, rho: float, R_0: float, A_mass: float = 197.0) -> float:
    """
    Granular (nuclear) DP limit when R_0 << a_lattice: N_atoms = M / (A_mass * AMU)
    independent nuclei, each of mass m_N = A_mass * AMU (with R_0 >> R_nuc).
    """
    M = (4.0 / 3.0) * math.pi * (R ** 3) * rho
    m_N = A_mass * AMU
    N_atoms = M / m_N
    return N_atoms * dp_sff_point_limit(m_N, R_0)


def thermal_sff(R: float, rho: float, f_0: float, Q: float, T: float) -> float:
    M = (4.0 / 3.0) * math.pi * (R ** 3) * rho
    omega_0 = 2.0 * math.pi * f_0
    return 4.0 * K_B * T * M * omega_0 / Q


def delta_sff_5sigma(S_th: float, f_0: float, Q: float, tau: float) -> float:
    """5-sigma resolvable excess white force-noise PSD in integration time tau."""
    gamma_hz = f_0 / Q
    # Conservative single-mode radiometer uncertainty: sigma_S = S_th / sqrt(gamma_hz * tau)
    return 5.0 * S_th / math.sqrt(max(gamma_hz * tau, 1e-30))


def main() -> int:
    # 1. Self-consistency checks
    # 1a. CSL analytic vs k-space quadrature
    max_csl_rel_err = 0.0
    for R, r_C in [(1e-8, 1e-7), (1e-7, 1e-7), (5e-7, 1e-7), (1e-6, 1e-7), (5e-6, 1e-7)]:
        a = csl_sff_analytic(R, RHO_AU, 1e-11, r_C)
        q = csl_sff_quad(R, RHO_AU, 1e-11, r_C)
        err = abs(a - q) / a
        max_csl_rel_err = max(max_csl_rel_err, err)
    assert max_csl_rel_err < 1e-6, f"CSL quadrature mismatch: {max_csl_rel_err}"

    # 1b. DP point-mass limit (R << R_0)
    R_small = 1e-9
    R_0_big = 1e-7
    M_small = (4.0 / 3.0) * math.pi * (R_small ** 3) * RHO_AU
    dp_q = dp_sff_continuum(R_small, RHO_AU, R_0_big)
    dp_p = dp_sff_point_limit(M_small, R_0_big)
    dp_pt_err = abs(dp_q - dp_p) / dp_p
    assert dp_pt_err < 1e-3, f"DP point-mass mismatch: {dp_pt_err}"

    # 2. Exact scaling ratios at benchmark geometry: 2x2 matched-surface spheres
    R1 = 10e-6   # 10 um
    R2 = 20e-6   # 20 um
    r_C = 1e-7   # 100 nm (standard CSL correlation length)
    lam_ref = 1e-11  # s^-1 (within unexcluded region below Adler / cantilever bounds)

    # CSL scaling at (R1, R2) and (Au, Si)
    csl_au_r1 = csl_sff_analytic(R1, RHO_AU, lam_ref, r_C)
    csl_si_r1 = csl_sff_analytic(R1, RHO_SI, lam_ref, r_C)
    csl_au_r2 = csl_sff_analytic(R2, RHO_AU, lam_ref, r_C)
    csl_rho_ratio = csl_au_r1 / csl_si_r1
    csl_r_ratio = csl_au_r2 / csl_au_r1

    # Continuum DP scaling for R_0 in [5e-10, 1e-7] m
    dp_scaling = []
    for R_0 in [5e-10, 1e-9, 1e-8, 1e-7]:
        d_au_1 = dp_sff_continuum(R1, RHO_AU, R_0)
        d_si_1 = dp_sff_continuum(R1, RHO_SI, R_0)
        d_au_2 = dp_sff_continuum(R2, RHO_AU, R_0)
        dp_scaling.append({
            "R_0_m": R_0,
            "S_FF_Au_R1_N2_per_Hz": d_au_1,
            "S_FF_Si_R1_N2_per_Hz": d_si_1,
            "S_FF_Au_R2_N2_per_Hz": d_au_2,
            "Au_over_Si_ratio": d_au_1 / d_si_1,
            "R2_over_R1_ratio": d_au_2 / d_au_1,
            "R_exponent": math.log(d_au_2 / d_au_1) / math.log(R2 / R1),
        })

    # Verify continuum DP converges to R^3 (NOT R^2!) for R >> R_0:
    # Exact theorem: for a uniform sphere of radius R >> R_0,
    # int_0^inf dk k^2 |rho_tilde(k)|^2 = 2 pi^2 int d^3r rho(r)^2 = 2 pi^2 rho^2 V = (8 pi^3 / 3) rho^2 R^3,
    # Wait: by Parseval, (1/(2pi)^3) int d^3k |rho_tilde(k)|^2 = int d^3r rho^2 = rho^2 * (4/3 pi R^3),
    # so int_0^inf dk k^2 |rho_tilde(k)|^2 = 2 pi^2 rho^2 * (4/3 pi R^3) / 1? -> Check ratio against dp_scaling!
    # Therefore: S_FF^(1),DP_cont(R >> R_0) = (4 hbar G / (3 pi)) * (2 pi^2 rho^2 * (4/3 pi R^3)) = (32 pi^2 / 9) hbar G rho^2 R^3? Wait let's check Parseval against numerical!
    dp_parseval_limit = dp_sff_continuum_parseval(R1, RHO_AU)
    dp_cont_r1_smallR0 = dp_sff_continuum(R1, RHO_AU, 5e-10)
    dp_parseval_rel_err = abs(dp_cont_r1_smallR0 - dp_parseval_limit) / dp_parseval_limit
    assert dp_parseval_rel_err < 1e-3, f"DP Parseval mismatch: {dp_parseval_rel_err}"

    # Verify R-independent analytic DP/S_th ratio matches quadrature at 10 mK, 10 Hz, Q=1e7
    ratio_quad = dp_sff_continuum(100e-6, RHO_AU, 5e-10) / thermal_sff(100e-6, RHO_AU, 10.0, 1e7, 0.010)
    ratio_ana = dp_continuum_over_sth_analytic(RHO_AU, 10.0, 1e7, 0.010)
    ratio_rel_err = abs(ratio_quad - ratio_ana) / ratio_ana
    assert ratio_rel_err < 1e-3, f"DP/S_th analytic mismatch: {ratio_rel_err}"

    # 3. Experimental sensitivity for a realistic cryogenic optomechanical / levitated-or-tethered 2x2 protocol
    # Compare two concrete experimental regimes:
    regimes = [
        {"name": "cryo_cantilever_10mK_100s", "T_K": 0.010, "f_0_Hz": 100.0, "Q": 1e6, "tau_s": 1e5, "R1_m": 10e-6, "R2_m": 20e-6},
        {"name": "cryo_cantilever_10mK_Q1e7", "T_K": 0.010, "f_0_Hz": 30.0,  "Q": 1e7, "tau_s": 1e6, "R1_m": 10e-6, "R2_m": 20e-6},
        {"name": "cryo_magnetic_lev_10mK",    "T_K": 0.010, "f_0_Hz": 10.0,  "Q": 1e7, "tau_s": 1e6, "R1_m": 50e-6, "R2_m": 100e-6},
        {"name": "ultralow_T_5mK_Q1e8",       "T_K": 0.005, "f_0_Hz": 1.0,   "Q": 1e8, "tau_s": 1e6, "R1_m": 50e-6, "R2_m": 100e-6},
    ]
    regime_reports = []
    for reg in regimes:
        R_a, R_b = reg["R1_m"], reg["R2_m"]
        S_th_au_1 = thermal_sff(R_a, RHO_AU, reg["f_0_Hz"], reg["Q"], reg["T_K"])
        S_th_si_1 = thermal_sff(R_a, RHO_SI, reg["f_0_Hz"], reg["Q"], reg["T_K"])
        S_th_au_2 = thermal_sff(R_b, RHO_AU, reg["f_0_Hz"], reg["Q"], reg["T_K"])
        dS_5_au_1 = delta_sff_5sigma(S_th_au_1, reg["f_0_Hz"], reg["Q"], reg["tau_s"])
        dS_5_au_2 = delta_sff_5sigma(S_th_au_2, reg["f_0_Hz"], reg["Q"], reg["tau_s"])
        # Reachable CSL lambda at r_C = 1e-7 m (5-sigma, using R2 Au resonator)
        csl_unit_2 = csl_sff_analytic(R_b, RHO_AU, 1.0, r_C)
        lam_5sig_2 = dS_5_au_2 / csl_unit_2
        # Reachable CSL lambda using R1 Au (single-sensor 5-sigma)
        csl_unit_1 = csl_sff_analytic(R_a, RHO_AU, 1.0, r_C)
        lam_5sig_1 = dS_5_au_1 / csl_unit_1
        # Reachable thermal-limited CSL lambda (direct S_CSL = S_th, conservative)
        lam_th_2 = S_th_au_2 / csl_unit_2
        # Compare continuum DP (R_0 = 5e-10 m) vs S_th and dS_5sigma
        dp_cont_2 = dp_sff_continuum(R_b, RHO_AU, 5e-10)
        dp_gran_2 = dp_sff_granular_nuclei(R_b, RHO_AU, 5e-10, A_mass=197.0)
        regime_reports.append({
            **reg,
            "S_th_Au_R1_N2_per_Hz": S_th_au_1,
            "S_th_Si_R1_N2_per_Hz": S_th_si_1,
            "S_th_Au_R2_N2_per_Hz": S_th_au_2,
            "dS_5sigma_Au_R2_N2_per_Hz": dS_5_au_2,
            "CSL_lambda_min_5sigma_at_100nm": lam_5sig_2,
            "CSL_lambda_thermal_eq_at_100nm": lam_th_2,
            "CSL_lambda_min_5sigma_R1_at_100nm": lam_5sig_1,
            "DP_continuum_R0_5e-10_Au_R2_N2_per_Hz": dp_cont_2,
            "DP_continuum_SNR_R2": dp_cont_2 / (dS_5_au_2 / 5.0),
            "DP_granular_Au197_R0_5e-10_Au_R2_N2_per_Hz": dp_gran_2,
            "DP_granular_SNR_R2": dp_gran_2 / (dS_5_au_2 / 5.0),
            "DP_continuum_over_S_th_R2": dp_cont_2 / S_th_au_2,
            "DP_continuum_over_S_th_analytic": dp_continuum_over_sth_analytic(RHO_AU, reg["f_0_Hz"], reg["Q"], reg["T_K"]),
            "Q_required_for_DP_cont_eq_S_th": 1.0 / dp_continuum_over_sth_analytic(RHO_AU, reg["f_0_Hz"], 1.0, reg["T_K"]),
            "DP_granular_over_S_th_R2": dp_gran_2 / S_th_au_2,
        })

    # 4. Exact discriminator table (normalized observables)
    out = {
        "problem_id": "PHYS-0002",
        "checks": {
            "csl_analytic_vs_quadrature_max_rel_err": max_csl_rel_err,
            "dp_point_mass_limit_rel_err": dp_pt_err,
            "dp_continuum_parseval_limit_N2_per_Hz": dp_parseval_limit,
            "dp_continuum_R1_R0_5e-10_N2_per_Hz": dp_cont_r1_smallR0,
            "dp_continuum_vs_parseval_rel_err": dp_parseval_rel_err,
        },
        "scaling_signatures_R1_10um_R2_20um": {
            "density_ratio_Au_over_Si": RHO_AU / RHO_SI,
            "density_ratio_squared": (RHO_AU / RHO_SI) ** 2,
            "unitary_QM_decoherence_Everett": {
                "excess_nonthermal_S_FF": 0.0,
                "Au_minus_Si_surface_matched_excess": 0.0,
            },
            "CSL_rC_100nm": {
                "Au_over_Si_ratio": csl_rho_ratio,
                "R2_over_R1_ratio": csl_r_ratio,
                "R_exponent": math.log(csl_r_ratio) / math.log(R2 / R1),
                "density_exponent": math.log(csl_rho_ratio) / math.log(RHO_AU / RHO_SI),
            },
            "DP_continuum_sphere": dp_scaling,
            "DP_granular_nuclei_Au197_vs_Si28": {
                "Au_over_Si_ratio": (
                    dp_sff_granular_nuclei(R1, RHO_AU, 5e-10, 197.0)
                    / dp_sff_granular_nuclei(R1, RHO_SI, 5e-10, 28.0)
                ),
                "R2_over_R1_ratio": (
                    dp_sff_granular_nuclei(R2, RHO_AU, 5e-10, 197.0)
                    / dp_sff_granular_nuclei(R1, RHO_AU, 5e-10, 197.0)
                ),
                "R_exponent": 3.0,
                "density_exponent": 1.0,
                "note": "Exact DP scaling for R_0 << a_lattice includes A_Au/A_Si mass-number factor!",
            },
        },
        "experimental_regimes": regime_reports,
    }
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
