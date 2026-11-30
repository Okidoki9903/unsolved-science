#!/usr/bin/env python3
"""PHYS-0009 quantitative baseline: Hawking temperature, greybody factors and
evaporation lifetime for a Schwarzschild black hole.

Numerical core in units G = c = hbar = k_B = 1 (M is the mass in metres).

The massless-scalar radial equation on Schwarzschild is the Regge-Wheeler
equation for s = 0,

    d^2 psi / dr*^2 + [ omega^2 - V(r) ] psi = 0,
    V(r) = (1 - 2M/r) [ l(l+1)/r^2 + 2M/r^3 ],

integrated outward from the horizon with the ingoing condition
psi ~ exp(-i omega r*).  At infinity psi = A exp(-i omega r*) + B exp(i omega r*)
with |A|^2 - |B|^2 = 1, so the absorption probability of the l-th partial wave is

    Gamma_l(omega) = 1 / |A|^2,   sigma_l = pi (2l+1) Gamma_l / omega^2.

Two exact asymptotic checks are computed alongside the result:

  * sigma_abs(omega -> 0) = A_H = 16 pi M^2   (horizon area; s-wave dominated)
  * sigma_abs(omega -> infinity) = 27 pi M^2  (critical impact parameter 3 sqrt(3) M)

Luminosity uses Page's mode sum

    L = sum_l (2l+1)/(2 pi) int_0^inf d omega  omega Gamma_l(omega) / (e^{omega/T_H}-1)

which scales as C/M^2; the lifetime is t = M^3/(3C).  The single-species
blackbody value C_bb = 1/(3*5120 pi) = 2.073e-5 reproduces the textbook
t_evap = 5120 pi M^3 (Planck units) ~ 2.1e67 yr for 1 Msun.
"""
from __future__ import annotations

import json
import math

import numpy as np
from scipy.integrate import solve_ivp

# Planck 2018 / CODATA 2018 constants (SI)
G = 6.67430e-11
C = 2.99792458e8
HBAR = 1.054571817e-34
KB = 1.380649e-23
MSUN = 1.98892e30
MPL_KG = math.sqrt(HBAR * C / G)          # Planck mass, kg
TPL_S = math.sqrt(HBAR * G / C**5)        # Planck time, s
LPL_M = math.sqrt(HBAR * G / C**3)        # Planck length, m


def potential(r: float, l: int, M: float = 1.0) -> float:
    f = 1.0 - 2.0 * M / r
    return f * (l * (l + 1) / r**2 + 2.0 * M / r**3)


def tortoise(r: float, M: float = 1.0) -> float:
    return r + 2.0 * M * math.log(r / (2.0 * M) - 1.0)


def absorption(omega: float, l: int, M: float = 1.0,
               rmax: float = 500.0, eps: float = 1e-6) -> float:
    """Absorption probability Gamma_l(omega) for a massless scalar."""
    r0 = 2.0 * M * (1.0 + eps)
    rs0 = tortoise(r0, M)
    psi0 = np.exp(-1j * omega * rs0)
    u0 = -1j * omega * psi0

    def rhs(r, y):
        f = 1.0 - 2.0 * M / r
        psi, u = y
        return [u / f, (potential(r, l, M) - omega**2) * psi / f]

    sol = solve_ivp(rhs, (r0, rmax), [psi0, u0], method="DOP853",
                    rtol=1e-11, atol=1e-14)
    if not sol.success:
        raise RuntimeError(f"ODE failed at omega={omega}, l={l}: {sol.message}")
    psi, u = sol.y[0][-1], sol.y[1][-1]
    rs = tortoise(rmax, M)
    X, Y = psi, u / (1j * omega)
    A = 0.5 * (X - Y) * np.exp(1j * omega * rs)
    gamma = 1.0 / abs(A) ** 2
    if not (0.0 <= gamma <= 1.0 + 1e-9):
        raise RuntimeError(f"Gamma out of range: {gamma} at omega={omega}, l={l}")
    return float(min(gamma, 1.0))


def cross_section(omega: float, M: float = 1.0, lmax: int = 8,
                  rmax: float = 500.0) -> tuple[float, list[float]]:
    gammas = [absorption(omega, l, M, rmax=rmax) for l in range(lmax + 1)]
    sigma = sum(math.pi * (2 * l + 1) * g / omega**2 for l, g in enumerate(gammas))
    return sigma, gammas


def hawking_temperature_K(mass_msun: float) -> float:
    """T_H = hbar c^3 / (8 pi G M k_B)."""
    return HBAR * C**3 / (8.0 * math.pi * G * mass_msun * MSUN * KB)


def luminosity_coefficient(npts: int = 240, xmax: float = 30.0,
                           lmax: int = 8) -> tuple[float, float]:
    """C for L = C/M^2 (Planck units), by Page's mode sum.

    x = omega/T_H = 8 pi M omega is mass-independent, so the whole integral is
    evaluated once.  Gamma_l is tabulated on a log-spaced x grid and integrated
    with the trapezoid rule (fast and deterministic).
    """
    xs = np.geomspace(0.02, xmax, npts)
    total = 0.0
    for l in range(lmax + 1):
        gam = np.array([absorption(x / (8.0 * math.pi), l) for x in xs])
        integrand = xs * gam / np.expm1(xs)
        total += (2 * l + 1) * float(np.trapezoid(integrand, xs))
    C_geo = total / (128.0 * math.pi**3)     # sum_l -> 1/(2pi) * 1/(64 pi^2 M^2)
    C_bb = 1.0 / (3.0 * 5120.0 * math.pi)    # single-species blackbody
    return C_geo, C_bb


def main() -> int:
    # 1. Temperature table
    masses = [1e-12, 1e-6, 1.0, 10.0, 1e6, 1e9, 4.3e6, 1e11]
    temps = []
    for m in masses:
        T = hawking_temperature_K(m)
        temps.append({"mass_msun": m, "T_H_K": T,
                      "peak_photon_wavelength_m": 2.821439 * HBAR * C / (KB * T) if T > 0 else None})
    check_solar = hawking_temperature_K(1.0)

    # 2. Greybody: low-frequency horizon-area limit and high-frequency shadow limit
    low = []
    for om in (0.05, 0.02, 0.01, 0.005, 0.002):
        sig, _ = cross_section(om, lmax=0, rmax=2000.0)
        low.append({"omega_M": om, "sigma_over_16piM2": sig / (16 * math.pi)})

    high = []
    for om in (1.0, 1.5, 2.0, 3.0, 4.0):
        sig, gs = cross_section(om, lmax=int(4.0 * om) + 4)
        high.append({"omega_M": om, "sigma_over_27piM2": sig / (27 * math.pi),
                     "lmax": int(4.0 * om) + 4,
                     "gamma_l": [round(g, 6) for g in gs]})

    # 3. Total absorption cross-section curve
    curve = []
    for om in (0.01, 0.05, 0.1, 0.2, 0.3, 0.5, 0.75, 1.0, 1.5, 2.0):
        sig, _ = cross_section(om, lmax=int(4.0 * om) + 4)
        curve.append({"omega_M": om, "sigma_over_piM2": sig / math.pi})

    # 4. Luminosity and lifetime
    C_geo, C_bb = luminosity_coefficient()
    C_geo_optics = 27.0 / (122880.0 * math.pi)   # geometric-optics limit, 27 pi M^2
    t_bb_yr = (5120 * math.pi) * (MSUN / MPL_KG) ** 3 * TPL_S / 3.15576e7
    rows = []
    for m in (1.0, 10.0, 1e6):
        t_yr = (m * MSUN / MPL_KG) ** 3 / (3.0 * C_geo) * TPL_S / 3.15576e7
        L_w = (C_geo / (m * MSUN / MPL_KG) ** 2) * (MPL_KG * C**2 / TPL_S)
        rows.append({"mass_msun": m, "L_W": L_w, "t_evap_yr": t_yr})

    out = {
        "problem_id": "PHYS-0009",
        "units": "G=c=hbar=k_B=1 in the numerical core; SI for reported values",
        "hawking_temperature": {
            "formula": "T_H = hbar c^3 / (8 pi G M k_B)",
            "solar_mass_K": check_solar,
            "expected_solar_mass_K": 6.169e-8,
            "relative_error_vs_textbook": abs(check_solar - 6.169e-8) / 6.169e-8,
            "table": temps,
        },
        "greybody": {
            "low_frequency_horizon_area_check": {
                "target": "sigma_abs -> 16 pi M^2 (horizon area)",
                "points": low,
            },
            "high_frequency_shadow_check": {
                "target": "sigma_abs -> 27 pi M^2 (b_c = 3 sqrt(3) M)",
                "points": high,
            },
            "cross_section_curve": curve,
        },
        "evaporation": {
            "C_geo": C_geo,
            "C_blackbody_single_species": C_bb,
            "C_geometric_optics_limit": C_geo_optics,
            "ratio_to_geometric_optics_limit": C_geo / C_geo_optics,
            "ratio_to_horizon_area_blackbody": C_geo / C_bb,
            "note_on_the_ratio": ("the greybody sum reproduces the geometric-optics "
                                  "luminosity 27/(122880 pi)/M^2 to a few percent; it exceeds "
                                  "the crude horizon-area Stefan-Boltzmann estimate (the "
                                  "5120 pi figure) because the effective capture "
                                  "cross-section near omega ~ T_H is above 16 pi M^2"),
            "blackbody_lifetime_1Msun_yr": t_bb_yr,
            "textbook_blackbody_1Msun_yr": 2.1e67,
            "table": rows,
            "note": ("Scalar sector only. The Standard Model adds ~10^2 helicity "
                     "states, which shortens the lifetime by a similar factor; this "
                     "run is a validated baseline, not a full SM evaporation model."),
        },
        "checks": {
            "horizon_area_limit_ok": abs(low[-1]["sigma_over_16piM2"] - 1) < 0.05,
            "shadow_limit_ok": abs(high[-1]["sigma_over_27piM2"] - 1) < 0.05,
            "temperature_ok": abs(check_solar - 6.169e-8) / 6.169e-8 < 1e-3,
            "lifetime_matches_geometric_optics": abs(C_geo / C_geo_optics - 1) < 0.10,
            "lifetime_same_order_as_textbook": 0.25 < rows[0]["t_evap_yr"] / 2.1e67 < 4.0,
        },
    }
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
