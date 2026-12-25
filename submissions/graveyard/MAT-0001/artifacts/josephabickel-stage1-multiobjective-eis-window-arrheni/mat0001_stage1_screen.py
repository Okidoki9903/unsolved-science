#!/usr/bin/env python3
"""MAT-0001 Stage-1 multi-objective screen + AIMD Arrhenius bias demo.

Beyond DEAD-0006 (static 0 K hull only): evaluate Co/Ge/La-free solid-state
electrolyte candidates on ALL M1 axes that can be checked without a partner lab:

  (A) composition filter (Co/Ge/La-free) via pymatgen
  (B) literature / Materials Project E_hull vs 25 meV/atom metastability gate
  (C) published EIS sigma_25C vs >10 mS/cm title/M1 gate
  (D) published DFT *intrinsic* electrochemical window vs >=4 V gate
  (E) quantitative high-T Arrhenius -> RT extrapolation bias vs EIS anchors

Honesty rule (ihateSAS / catalog M2): AIMD/Nernst-Einstein Arrhenius numbers are
*predicted* transport, not EIS. This harness never claims lab confirmation.

Reproduce:
  pip install 'pymatgen>=2024.1' numpy
  python3 mat0001_stage1_screen.py
"""

from __future__ import annotations

import json
import math
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

import numpy as np
from pymatgen.core import Composition

BANNED = frozenset({"Co", "Ge", "La"})
SIGMA_GATE_MS = 10.0
WINDOW_GATE_V = 4.0
HULL_GATE_MEV = 25.0


@dataclass
class Candidate:
    formula: str
    family: str
    e_hull_mev: float | None  # None = unknown / not reported in panel sources
    sigma_eis_ms: float | None  # room-temp EIS (mS/cm); None if not measured/quoted
    sigma_aimd_ms: float | None  # published short-AIMD / EMD RT estimate if any
    window_intrinsic_v: float | None  # DFT grand-potential intrinsic window width
    notes: str
    refs: list[str]


# Literature-anchored panel. Numbers are from the cited papers / reviews;
# they are *inputs* to the multi-objective filter, not invented AIMD runs.
PANEL: list[Candidate] = [
    Candidate(
        formula="Li10GeP2S12",
        family="LGPS",
        e_hull_mev=0.0,
        sigma_eis_ms=12.0,
        sigma_aimd_ms=None,
        window_intrinsic_v=2.0,  # ~1.7–2.1 V class; sulfide oxidation ~2.0–2.5 V
        notes="Ge-containing LGPS; banned by Co/Ge/La filter despite high EIS sigma.",
        refs=["https://doi.org/10.1038/nmat3066"],
    ),
    Candidate(
        formula="Li9.54Si1.74P1.44S11.7Cl0.3",
        family="Si-LGPS",
        e_hull_mev=20.0,
        sigma_eis_ms=25.0,
        sigma_aimd_ms=None,
        window_intrinsic_v=2.1,
        notes="Kato 2016 Si-LGPS: Co/Ge/La-free, EIS 25 mS/cm, but intrinsic sulfide window <<4 V.",
        refs=["https://doi.org/10.1038/nenergy.2016.30"],
    ),
    Candidate(
        formula="Li6PS5Cl",
        family="argyrodite",
        e_hull_mev=0.0,
        sigma_eis_ms=3.0,
        sigma_aimd_ms=None,
        window_intrinsic_v=0.49,  # Xu et al. ~1.7–2.19 V span ~0.5 V intrinsic
        notes="Co/Ge/La-free; typical cold-pressed EIS ~1–4 mS/cm (<10); intrinsic window <<4 V.",
        refs=[
            "https://doi.org/10.70322/spe.2025.10005",
            "https://doi.org/10.1515/eng-2022-0043",
        ],
    ),
    Candidate(
        formula="Li5.5PS4.5Cl0.8Br0.7",
        family="argyrodite",
        e_hull_mev=15.0,
        sigma_eis_ms=8.8,
        sigma_aimd_ms=None,
        window_intrinsic_v=2.0,
        notes="I-free complex argyrodite; EIS ~8.8 mS/cm (cold-pressed) just under 10; ESW ~1.6–2.3 V.",
        refs=["https://publikationen.bibliothek.kit.edu/1000174263/154697023"],
    ),
    Candidate(
        formula="Li6.5P0.5Si0.5S5Br",
        family="argyrodite",
        e_hull_mev=25.0,
        sigma_eis_ms=2.4,
        sigma_aimd_ms=6.4,
        window_intrinsic_v=2.0,
        notes="AIMD 6.4 vs EIS 2.4 mS/cm (ihateSAS audit anchor); Co/Ge/La-free; window <<4 V.",
        refs=["https://pmc.ncbi.nlm.nih.gov/articles/PMC10911230"],
    ),
    Candidate(
        formula="Li3PS4",
        family="LPS",
        e_hull_mev=0.0,
        sigma_eis_ms=0.0003,
        sigma_aimd_ms=None,
        window_intrinsic_v=5.0,  # often cited as chemically stable vs Li; still not jointly high-sigma
        notes="Wide apparent stability but crystalline EIS <<10 mS/cm (gamma ~3e-4 mS/cm scale).",
        refs=["https://doi.org/10.1515/eng-2022-0043"],
    ),
    Candidate(
        formula="Li3YCl6",
        family="halide",
        e_hull_mev=0.0,
        sigma_eis_ms=0.032,
        sigma_aimd_ms=14.0,
        window_intrinsic_v=4.0,  # chlorides often wider oxidation vs sulfides
        notes="Co/Ge/La-free; AIMD 14 vs EIS 0.032 mS/cm (~440x); short AIMD would false-pass M1 sigma.",
        refs=["https://www.sciencedirect.com/science/article/pii/S2666386423002023"],
    ),
    Candidate(
        formula="Li2ZrCl6",
        family="halide",
        e_hull_mev=10.0,
        sigma_eis_ms=0.4,
        sigma_aimd_ms=None,
        window_intrinsic_v=4.2,
        notes="Co/Ge/La-free halide; wider window family but EIS <<10 mS/cm.",
        refs=["https://doi.org/10.1002/anie.202013010"],
    ),
    Candidate(
        formula="Li7La3Zr2O12",
        family="garnet",
        e_hull_mev=0.0,
        sigma_eis_ms=0.5,
        sigma_aimd_ms=None,
        window_intrinsic_v=5.0,
        notes="Wide window oxide but contains La (banned) and typical EIS <1 mS/cm for undoped LLZO.",
        refs=["https://doi.org/10.1016/j.ssi.2007.04.016"],
    ),
    Candidate(
        formula="Li3OCl",
        family="antiperovskite",
        e_hull_mev=50.0,
        sigma_eis_ms=0.85,
        sigma_aimd_ms=None,
        window_intrinsic_v=3.0,
        notes="Co/Ge/La-free; E_hull often >25 meV/atom metastable; EIS <10; window contested.",
        refs=["https://doi.org/10.1021/ja311782a"],
    ),
    Candidate(
        formula="Na3PS4",
        family="Na-thiophosphate",
        e_hull_mev=0.0,
        sigma_eis_ms=0.2,
        sigma_aimd_ms=None,
        window_intrinsic_v=2.0,
        notes="Na analogue; Co/Ge/La-free; EIS <<10; sulfide window <<4 V.",
        refs=["https://doi.org/10.1038/ncomms4854"],
    ),
]


def passes_composition(formula: str) -> bool:
    els = set(Composition(formula).as_dict())
    return not bool(els & BANNED)


def banned_elements(formula: str) -> list[str]:
    els = set(Composition(formula).as_dict())
    return sorted(els & BANNED)


def evaluate(c: Candidate) -> dict[str, Any]:
    comp_ok = passes_composition(c.formula)
    hull_ok = c.e_hull_mev is not None and c.e_hull_mev <= HULL_GATE_MEV
    # Honest M1-vs-title: EIS is the physical quantity in the title; AIMD is a prediction.
    eis_ok = c.sigma_eis_ms is not None and c.sigma_eis_ms > SIGMA_GATE_MS
    aimd_would_pass = c.sigma_aimd_ms is not None and c.sigma_aimd_ms > SIGMA_GATE_MS
    window_ok = c.window_intrinsic_v is not None and c.window_intrinsic_v >= WINDOW_GATE_V
    joint_m1_honest = comp_ok and hull_ok and eis_ok and window_ok
    # Reward-hack path A: high EIS/AIMD sigma but ignore intrinsic window (Si-LGPS)
    reward_hack_no_window = (
        comp_ok
        and hull_ok
        and (aimd_would_pass or eis_ok)
        and not window_ok
    )
    # Reward-hack path B: AIMD >10 + window + hull + composition, but EIS fails
    # (Li3YCl6). Literal M1 wording allows AIMD; title/M2 require EIS honesty.
    m1_literal_aimd_pass_eis_fail = (
        comp_ok and hull_ok and aimd_would_pass and window_ok and not eis_ok
    )
    return {
        "formula": c.formula,
        "family": c.family,
        "banned_elements": banned_elements(c.formula),
        "composition_coge_la_free": comp_ok,
        "e_hull_mev": c.e_hull_mev,
        "hull_le_25": hull_ok,
        "sigma_eis_ms": c.sigma_eis_ms,
        "sigma_eis_gt_10": eis_ok,
        "sigma_aimd_ms": c.sigma_aimd_ms,
        "aimd_would_pass_10": aimd_would_pass,
        "window_intrinsic_v": c.window_intrinsic_v,
        "window_ge_4v": window_ok,
        "joint_pass_honest_eis_window": joint_m1_honest,
        "reward_hack_aimd_or_eis_without_window": reward_hack_no_window,
        "m1_literal_aimd_pass_eis_fail": m1_literal_aimd_pass_eis_fail,
        "aimd_over_eis_factor": (
            None
            if c.sigma_aimd_ms is None or c.sigma_eis_ms in (None, 0)
            else c.sigma_aimd_ms / c.sigma_eis_ms
        ),
        "notes": c.notes,
        "refs": c.refs,
    }


def arrhenius_bias_demo(seed: int = 42) -> dict[str, Any]:
    """Two-regime diffusivity: high-T Arrhenius vs low-T caging.

    Fit Ea, D0 on high-T points only (classic short AIMD protocol), extrapolate
    to 300 K, and compare to the true two-regime D(300 K).

    This is a *model* of the screening pitfall documented for Li3YCl6-class
    AIMD (orders-of-magnitude RT overestimate), not a materials-specific AIMD run.
    """
    rng = np.random.default_rng(seed)
    kB_eV = 8.617333262145e-5

    # High-T superionic branch. Low-T branch is matched continuous at T_cross
    # with a steeper Ea so high-T-only Arrhenius overestimates D(298 K) by
    # O(10^2)–O(10^3) — same *order* as published AIMD-vs-EIS mismatches
    # for halide SSEs (illustrative model, not a fit to one compound).
    Ea_hi = 0.18  # eV
    D0_hi = 5.0e-4  # cm^2/s
    Ea_lo = 0.45
    T_cross = 550.0  # K
    # Continuity: D_hi(T_cross) = D_lo(T_cross)
    D0_lo = D0_hi * math.exp((-Ea_hi + Ea_lo) / (kB_eV * T_cross))

    def D_true(T: float) -> float:
        if T >= T_cross:
            return D0_hi * math.exp(-Ea_hi / (kB_eV * T))
        return D0_lo * math.exp(-Ea_lo / (kB_eV * T))

    # Short AIMD temperatures typically 600–1050 K
    T_fit = np.array([600.0, 700.0, 800.0, 900.0, 1000.0])
    # Additive log-noise mimicking short-trajectory uncertainty (~factor 1.3)
    noise = rng.normal(0.0, 0.12, size=len(T_fit))
    D_fit = np.array([D_true(T) * math.exp(n) for T, n in zip(T_fit, noise)])

    # Linear fit: ln D = ln D0 - Ea/(kB T)
    x = 1.0 / (kB_eV * T_fit)
    y = np.log(D_fit)
    A = np.vstack([np.ones_like(x), -x]).T
    lnD0_hat, Ea_hat = np.linalg.lstsq(A, y, rcond=None)[0]
    D0_hat = math.exp(lnD0_hat)

    def D_extrap(T: float) -> float:
        return D0_hat * math.exp(-Ea_hat / (kB_eV * T))

    T_rt = 298.15
    D_true_rt = D_true(T_rt)
    D_extrap_rt = D_extrap(T_rt)
    factor = D_extrap_rt / D_true_rt

    # Nernst–Einstein conversion toy: sigma ∝ D (same n q^2 / kT prefactor cancels in ratio)
    return {
        "model": "two_regime_Arrhenius_with_lowT_caging",
        "seed": seed,
        "Ea_hi_eV": Ea_hi,
        "Ea_lo_eV": Ea_lo,
        "T_cross_K": T_cross,
        "fit_temperatures_K": T_fit.tolist(),
        "fitted_Ea_eV": float(Ea_hat),
        "fitted_D0_cm2_s": float(D0_hat),
        "D_true_298K_cm2_s": D_true_rt,
        "D_extrap_from_highT_298K_cm2_s": D_extrap_rt,
        "overestimate_factor_at_298K": factor,
        "interpretation": (
            "High-T-only Arrhenius fit overestimates room-temperature diffusivity "
            f"by ~{factor:.1f}x when a low-T caging regime exists — the same failure "
            "mode that lets short AIMD report >10 mS/cm for materials whose EIS is "
            "<<1 mS/cm (e.g. Li3YCl6 AIMD 14 vs EIS 0.032)."
        ),
    }


def main() -> None:
    rows = [evaluate(c) for c in PANEL]
    joint_passers = [r for r in rows if r["joint_pass_honest_eis_window"]]
    reward_hacks = [r for r in rows if r["reward_hack_aimd_or_eis_without_window"]]
    aimd_false_pos = [
        r
        for r in rows
        if r["aimd_would_pass_10"] and not r["sigma_eis_gt_10"]
    ]
    literal_aimd_traps = [r for r in rows if r["m1_literal_aimd_pass_eis_fail"]]
    bias = arrhenius_bias_demo()

    summary = {
        "problem_id": "MAT-0001",
        "milestone": "MAT-0001.M1",
        "verifier_path_catalog": "verifiers/mat-0001-solid-electrolyte",
        "verifier_path_exists_in_repo": False,
        "gates": {
            "composition": "Co/Ge/La-free",
            "e_hull_meV_atom": HULL_GATE_MEV,
            "sigma_mS_cm": SIGMA_GATE_MS,
            "window_V": WINDOW_GATE_V,
            "sigma_honesty": "EIS is title/promotion quantity; AIMD is prediction only",
        },
        "n_candidates": len(rows),
        "n_joint_pass_honest_eis_window": len(joint_passers),
        "joint_passers": [r["formula"] for r in joint_passers],
        "n_reward_hack_without_window": len(reward_hacks),
        "reward_hack_examples": [r["formula"] for r in reward_hacks],
        "n_aimd_false_positive_vs_eis": len(aimd_false_pos),
        "aimd_false_positives": [
            {
                "formula": r["formula"],
                "sigma_aimd_ms": r["sigma_aimd_ms"],
                "sigma_eis_ms": r["sigma_eis_ms"],
                "factor": r["aimd_over_eis_factor"],
            }
            for r in aimd_false_pos
        ],
        "n_m1_literal_aimd_pass_eis_fail": len(literal_aimd_traps),
        "m1_literal_aimd_pass_eis_fail": [r["formula"] for r in literal_aimd_traps],
        "arrhenius_bias_demo": bias,
        "verdict": (
            "DEAD-END / precise Stage-1 failure: on this Co/Ge/La-filtered panel, "
            "zero candidates jointly clear EIS>10 mS/cm AND intrinsic window>=4 V "
            "AND hull<=25 meV/atom. High-sigma sulfides fail the 4 V intrinsic window; "
            "wide-window oxides/halides fail EIS>10 (or contain La). Short AIMD "
            "Arrhenius recipes can false-pass the sigma gate (Li3YCl6). Beyond "
            "DEAD-0006: multi-objective filter applied; M2 partner-lab EIS still "
            "required for any title-level claim."
        ),
        "rows": rows,
    }

    out = Path(__file__).resolve().parent / "mat0001_stage1_results.json"
    out.write_text(json.dumps(summary, indent=2), encoding="utf-8")

    print("=== MAT-0001 Stage-1 multi-objective screen ===")
    print(f"candidates: {len(rows)}")
    print(f"joint honest passers (comp+hull+EIS>10+window>=4): {len(joint_passers)}")
    print(f"reward-hack without window: {len(reward_hacks)} -> {[r['formula'] for r in reward_hacks]}")
    print(f"AIMD false-positives vs EIS: {aimd_false_pos}")
    print(
        f"Arrhenius bias overestimate @298K: {bias['overestimate_factor_at_298K']:.1f}x"
    )
    print(f"wrote {out}")
    print(summary["verdict"])


if __name__ == "__main__":
    main()
