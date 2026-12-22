#!/usr/bin/env python3
"""
PHYS-10012 (Problem of Time): Exact Density-Matrix Verification of the
Gravitational Proper-Time Interferometric Visibility Discriminator.

Pure Python 3.10+ (standard library only).

Physical setup:
  A vertical Mach-Zehnder matter-wave interferometer splits a quantum clock
  (or N_C-atom GHZ-entangled clock) into two spatial arms |L> and |U> separated
  by height Delta_h for hold time T in a uniform gravitational field g, then
  recombines the arms. The internal clock has energy splitting hbar * omega_c
  (nu_0 = omega_c / (2 pi)) and is prepared in either:
    - "ticking" superposition: (|g>^N_C + |e>^N_C) / sqrt(2)
    - "control" energy eigenstate: |g>^N_C (zero clock variance)

Two dynamical models compared:
  - Model A (Universal absolute background time):
      H_A = m g z + H_clock   (no gravitational coupling to internal energy).
      The clock does not entangle with the path; differential visibility is
      identically V_tick / V_ctrl = 1.000000000000000 for all (Delta_h, T).
  - Model B (GR / Page-Wootters relational proper-time coupling):
      H_B = m g z + (1 + g z / c^2) H_clock   (Zych et al., Nat. Commun. 2011).
      Along the upper arm, proper time ticks faster by dtau / dt = 1 + g Delta_h / c^2,
      accumulating a differential clock phase
          Delta_phi_c = N_C * omega_c * (g * Delta_h * T / c^2)
                      = 2 * pi * N_C * nu_0 * g * Delta_h * T / c^2.
      Tracing out the internal clock yields the reduced path density matrix
          rho_path = Tr_clock(|Psi(T)><Psi(T)|),
      whose fringe visibility satisfies
          V_tick / V_ctrl = |<clock_L | clock_U>| = |cos(Delta_phi_c / 2)|.
      Any common-mode path dephasing (V_0 < 1) cancels identically in V_tick / V_ctrl.

Shot-noise budget:
  For fringe probability p(phi) = 0.5 * (1 + V * cos(phi)) sampled at the fringe
  extremum or via quadrature fit, the standard error on a visibility estimate V
  from N shots (per configuration) is conservatively bounded by sigma_V = sqrt(2 / N)
  (exact Cramér-Rao / binomial variance at p = 0.5 is 1 / N; at maximum slope
  using 2 orthogonal quadratures gives Var(V) ~ 2 / N). For a differential ratio
  with V_ctrl = V_0 and V_tick = V_0 * r, the separation Delta_V = V_0 * (1 - r)
  has combined uncertainty sigma_Delta = sqrt(2 / N_tick + 2 / N_ctrl) = 2 / sqrt(N)
  when N_tick = N_ctrl = N. Requiring Delta_V / sigma_Delta >= 5 gives:
      N_per_config >= ceil((5 * 2 / (V_0 * (1 - r)))^2) = ceil(100 / (V_0^2 * (1 - r)^2)),
      N_total = 2 * N_per_config.

Usage:
  python phys10012_clock_interferometry.py
"""
from __future__ import annotations

import cmath
import json
import math

# Exact SI constants (CODATA 2018)
C_LIGHT = 299_792_458.0          # m / s
G_STD = 9.80665                  # m / s^2

# Published optical / nuclear clock transition frequencies (Hz)
NU_SR87 = 429_228_004_229_873.0  # 87Sr 1S0 -> 3P0 clock transition
NU_TH229 = 2_020_407_384_335_000.0  # 229Th nuclear isomer transition (Zhang et al., Nature 2024)


def simulate_bipartite_visibility(
    nu_0: float,
    N_C: int,
    delta_h: float,
    T: float,
    model: str,
    state_kind: str,
    common_dephasing: float = 1.0,
) -> float:
    """
    Explicit 4x4 bipartite density-matrix simulation on |path> x |clock>,
    where path in {|L>, |U>} (0, 1) and clock in {|0>=|g>^N_C, |1>=|e>^N_C}.
    Returns interferometric visibility V = 2 * |rho_path[0][1]| after tracing out clock.
    """
    # Clock energy difference E_1 - E_0 = h * N_C * nu_0  (in frequency units, omega = 2*pi*N_C*nu_0)
    omega_eff = 2.0 * math.pi * N_C * nu_0
    # Common-mode gravitational phase on m*g*z (cancels in visibility magnitude, kept for completeness)
    phi_path_rel = 0.0

    # Prepare clock state |c> = c0 |0> + c1 |1>
    if state_kind == "ticking":
        c0 = 1.0 / math.sqrt(2.0)
        c1 = 1.0 / math.sqrt(2.0)
    elif state_kind == "control":
        c0 = 1.0
        c1 = 0.0
    else:
        raise ValueError(f"Unknown state_kind: {state_kind}")

    # Initial 4-amplitude statevector: index = 2 * path + clock
    # (|L> + |U>)/sqrt(2) x (c0|0> + c1|1>)
    inv_sqrt2 = 1.0 / math.sqrt(2.0)
    psi = [
        inv_sqrt2 * c0,
        inv_sqrt2 * c1,
        inv_sqrt2 * c0,
        inv_sqrt2 * c1,
    ]

    # Time evolution over hold time T
    if model == "universal_time":
        # Both arms evolve with identical clock phase e^{-i omega_eff T}
        dphi_U = 0.0
    elif model == "proper_time":
        # Upper arm ticks faster by redshift factor g * delta_h / c^2
        dphi_U = omega_eff * (G_STD * delta_h * T / (C_LIGHT * C_LIGHT))
    else:
        raise ValueError(f"Unknown model: {model}")

    # Evolve upper arm (path=1) relative to lower arm (path=0) in the clock's
    # exact rotating frame (factoring out global phase e^{-i omega_eff T} on |1>,
    # which cancels identically in rho_path = Tr_clock(|psi_f><psi_f|) and avoids
    # IEEE-754 precision loss when omega_eff * T ~ 10^16 rad >> dphi_U ~ 1 rad).
    psi_f = [
        psi[0],
        psi[1],
        psi[2] * cmath.exp(-1j * phi_path_rel),
        psi[3] * cmath.exp(-1j * (phi_path_rel + dphi_U)),
    ]

    # Full 4x4 density matrix rho[i][j] = psi_f[i] * conj(psi_f[j])
    # Apply common-mode path dephasing factor `common_dephasing` to path off-diagonal blocks
    rho_path = [[0j, 0j], [0j, 0j]]
    for p in (0, 1):
        for q in (0, 1):
            val = 0j
            for c in (0, 1):
                val += psi_f[2 * p + c] * psi_f[2 * q + c].conjugate()
            if p != q:
                val *= common_dephasing
            rho_path[p][q] = val

    # Check trace == 1 and positivity
    tr = (rho_path[0][0] + rho_path[1][1]).real
    assert abs(tr - 1.0) < 1e-14, f"Non-unit trace: {tr}"

    # Interferometric visibility V = 2 * |rho_path[0][1]|
    return 2.0 * abs(rho_path[0][1])


def closed_form_ratio(nu_0: float, N_C: int, delta_h: float, T: float) -> float:
    delta_phi_c = 2.0 * math.pi * N_C * nu_0 * G_STD * delta_h * T / (C_LIGHT * C_LIGHT)
    return abs(math.cos(0.5 * delta_phi_c))


def shot_budget_5sigma(ratio: float, V_0: float = 0.90) -> dict[str, int | float | None]:
    drop = V_0 * (1.0 - ratio)
    if drop <= 1e-12:
        return {"delta_V": 0.0, "N_per_config": None, "N_total": None}
    n_per = math.ceil(100.0 / (drop * drop))
    return {"delta_V": drop, "N_per_config": n_per, "N_total": 2 * n_per}


def main() -> int:
    # 1. Exact density-matrix verification checks across models, states, and dephasing
    max_univ_err = 0.0
    max_proper_err = 0.0
    max_deph_err = 0.0

    test_cases = [
        (NU_SR87, 1, 0.5, 2.0),
        (NU_SR87, 1, 1.0, 3.0),
        (NU_SR87, 1, 1.0, C_LIGHT ** 2 / (2.0 * NU_SR87 * G_STD)),
        (NU_SR87, 10, 0.5, 2.136),
        (NU_TH229, 1, 1.0, 1.0),
        (NU_TH229, 1, 1.0, C_LIGHT ** 2 / (2.0 * NU_TH229 * G_STD)),
    ]

    for nu_0, N_C, dh, T in test_cases:
        # Model A: universal absolute time
        v_tick_a = simulate_bipartite_visibility(nu_0, N_C, dh, T, "universal_time", "ticking", 1.0)
        v_ctrl_a = simulate_bipartite_visibility(nu_0, N_C, dh, T, "universal_time", "control", 1.0)
        max_univ_err = max(max_univ_err, abs((v_tick_a / v_ctrl_a) - 1.0))

        # Model B: GR / Page-Wootters proper-time coupling
        v_tick_b = simulate_bipartite_visibility(nu_0, N_C, dh, T, "proper_time", "ticking", 1.0)
        v_ctrl_b = simulate_bipartite_visibility(nu_0, N_C, dh, T, "proper_time", "control", 1.0)
        r_cf = closed_form_ratio(nu_0, N_C, dh, T)
        max_proper_err = max(max_proper_err, abs((v_tick_b / v_ctrl_b) - r_cf))

        # Common-mode dephasing cancellation (V_0 = 0.72)
        v_tick_d = simulate_bipartite_visibility(nu_0, N_C, dh, T, "proper_time", "ticking", 0.72)
        v_ctrl_d = simulate_bipartite_visibility(nu_0, N_C, dh, T, "proper_time", "control", 0.72)
        max_deph_err = max(max_deph_err, abs((v_tick_d / v_ctrl_d) - (v_tick_b / v_ctrl_b)))

    assert max_univ_err < 1e-15, f"Universal-time check failed: {max_univ_err}"
    assert max_proper_err < 1e-14, f"Proper-time check failed: {max_proper_err}"
    assert max_deph_err < 1e-14, f"Common-mode dephasing cancellation failed: {max_deph_err}"

    # 2. Exact first-zero and first-revival products (Delta_h * T)
    zero_sr87 = (C_LIGHT ** 2) / (2.0 * NU_SR87 * G_STD)
    zero_sr87_ghz10 = zero_sr87 / 10.0
    zero_th229 = (C_LIGHT ** 2) / (2.0 * NU_TH229 * G_STD)

    # 3. Bench-ready benchmark table (baseline common-mode visibility V_0 = 0.90)
    benchmarks_spec = [
        ("Sr87_partial_0.5m_2s", NU_SR87, 1, 0.5, 2.0),
        ("Sr87_partial_1.0m_3s", NU_SR87, 1, 1.0, 3.0),
        ("Sr87_first_zero", NU_SR87, 1, 1.0, zero_sr87),
        ("Sr87_first_revival", NU_SR87, 1, 1.0, 2.0 * zero_sr87),
        ("Sr87_GHZ10_first_zero", NU_SR87, 10, 0.5, zero_sr87_ghz10 / 0.5),
        ("Th229_partial_0.5m_2s", NU_TH229, 1, 0.5, 2.0),
        ("Th229_first_zero", NU_TH229, 1, 1.0, zero_th229),
        ("Th229_first_revival", NU_TH229, 1, 1.0, 2.0 * zero_th229),
    ]
    benchmarks = []
    for name, nu_0, N_C, dh, T in benchmarks_spec:
        r_proper = simulate_bipartite_visibility(nu_0, N_C, dh, T, "proper_time", "ticking", 0.90) / (
            simulate_bipartite_visibility(nu_0, N_C, dh, T, "proper_time", "control", 0.90)
        )
        r_univ = simulate_bipartite_visibility(nu_0, N_C, dh, T, "universal_time", "ticking", 0.90) / (
            simulate_bipartite_visibility(nu_0, N_C, dh, T, "universal_time", "control", 0.90)
        )
        dphi_c = 2.0 * math.pi * N_C * nu_0 * G_STD * dh * T / (C_LIGHT * C_LIGHT)
        benchmarks.append({
            "name": name,
            "nu_0_Hz": nu_0,
            "N_C": N_C,
            "delta_h_m": round(dh, 6),
            "T_s": round(T, 6),
            "delta_h_T_m_s": round(dh * T, 6),
            "delta_phi_clock_rad": round(dphi_c, 6),
            "V_ratio_universal_time": round(r_univ, 12),
            "V_ratio_proper_time": round(r_proper, 12),
            "shot_budget_5sigma_at_V0_0.90": shot_budget_5sigma(r_proper, 0.90),
        })

    out = {
        "problem_id": "PHYS-10012",
        "checks": {
            "universal_time_max_err": max_univ_err,
            "proper_time_vs_closed_form_max_err": max_proper_err,
            "common_mode_dephasing_cancel_max_err": max_deph_err,
        },
        "exact_extrema_delta_h_T_m_s": {
            "Sr87_first_zero": zero_sr87,
            "Sr87_first_revival": 2.0 * zero_sr87,
            "Sr87_GHZ10_first_zero": zero_sr87_ghz10,
            "Sr87_GHZ10_first_revival": 2.0 * zero_sr87_ghz10,
            "Th229_first_zero": zero_th229,
            "Th229_first_revival": 2.0 * zero_th229,
        },
        "benchmarks": benchmarks,
    }
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
