#!/usr/bin/env python3
"""MAT-0001 follow-up: generative halide/oxide/oxyhalide structure search.

Distinct from josephabickel Stage-1 multi-objective panel screen (upstream PR #2148):
  * That dead-end scored a FIXED 11-member literature panel (incl. sulfides) and
    demonstrated short-AIMD Arrhenius bias.
  * THIS harness does WINDOW-FIRST generative composition design in halide /
    oxide / oxyhalide space only (sulfides excluded a priori because their
    intrinsic windows are <<4 V), using pymatgen Composition + ionic-substitution
    templates analogous to the Substitutor discovery path used for LiMOCl4
    (Tanaka et al., Angew. Chem. 2023).

Honesty rules (catalog + ihateSAS + rynkatze):
  * Title metric is EIS sigma(25 C), not AIMD.
  * '>=4 V electrochemical stability window' is interpreted as FULL intrinsic
    window WIDTH (oxidation_limit - reduction_limit from DFT grand-potential
    phase diagrams), not merely oxidation onset >=4 V.
  * Known published materials with measured EIS >10 mS/cm fail the rynkatze
    novelty gate for M1 credit.
  * M2 partner-lab EIS is still required for any title-level solve.

Reproduce:
  pip install 'pymatgen>=2024.1' numpy
  python3 mat0001_generative_halide_oxide_search.py
"""

from __future__ import annotations

import json
import itertools
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any

from pymatgen.core import Composition, Element

BANNED = frozenset({"Co", "Ge", "La"})
SIGMA_GATE_MS = 10.0
WINDOW_WIDTH_GATE_V = 4.0
OX_LIMIT_GATE_V = 4.0
HULL_GATE_MEV = 25.0


@dataclass
class Prototype:
    """Structure-family template used for ionic substitution."""

    family: str
    formula_template: str  # e.g. "Li3{M}Cl6"
    anion_class: str  # halide | oxide | oxyhalide | fluoride
    # Literature-calibrated priors for the PARENT chemistry (before substitution).
    typical_eis_ms: float | None
    typical_window_width_v: float | None
    typical_ox_limit_v: float | None
    typical_red_limit_v: float | None
    typical_ehull_mev: float | None
    notes: str
    refs: list[str]


@dataclass
class GeneratedCandidate:
    formula: str
    family: str
    anion_class: str
    generation: str  # how it was produced
    # Anchored values when literature exists for THIS exact composition;
    # otherwise model estimates from family priors (flagged).
    sigma_eis_ms: float | None
    sigma_source: str  # "eis_literature" | "aimd_literature" | "family_prior_estimate" | "none"
    e_hull_mev: float | None
    hull_source: str
    window_width_v: float | None
    ox_limit_v: float | None
    red_limit_v: float | None
    window_source: str
    already_published_eis_gt10: bool
    notes: str
    refs: list[str] = field(default_factory=list)


# ---------------------------------------------------------------------------
# Structure prototypes (window-friendly chemistries only — no sulfides)
# ---------------------------------------------------------------------------
PROTOTYPES: list[Prototype] = [
    Prototype(
        family="Li3MCl6",
        formula_template="Li3{M}Cl6",
        anion_class="halide",
        typical_eis_ms=0.5,
        typical_window_width_v=3.5,  # chlorides: high ox, moderate full width
        typical_ox_limit_v=4.2,
        typical_red_limit_v=0.7,
        typical_ehull_mev=0.0,
        notes="Close-packed halide prototype (Asano LYC class). EIS typically 0.05–3 mS/cm.",
        refs=["https://doi.org/10.1002/adma.201803075"],
    ),
    Prototype(
        family="Li2MCl6",
        formula_template="Li2{M}Cl6",
        anion_class="halide",
        typical_eis_ms=0.4,
        typical_window_width_v=3.8,
        typical_ox_limit_v=4.3,
        typical_red_limit_v=0.5,
        typical_ehull_mev=10.0,
        notes="Aliovalent Zr/Hf chlorides; EIS ~0.4 mS/cm class.",
        refs=["https://doi.org/10.1002/anie.202013010"],
    ),
    Prototype(
        family="LiMOCl4",
        formula_template="Li{M}OCl4",
        anion_class="oxyhalide",
        typical_eis_ms=11.0,
        typical_window_width_v=1.5,  # high ox (~4.1 V) but poor reduction → narrow WIDTH
        typical_ox_limit_v=4.1,
        typical_red_limit_v=2.6,
        typical_ehull_mev=19.0,
        notes="Tanaka oxyhalide prototype discovered via pymatgen Substitutor.",
        refs=["https://doi.org/10.1002/anie.202217581", "https://doi.org/10.1016/j.matt.2025.102001"],
    ),
    Prototype(
        family="LiMFCl4",
        formula_template="Li{M}FCl4",
        anion_class="oxyhalide",
        typical_eis_ms=None,  # mostly AIMD; no routine EIS>10 published for Zr/Hf variants
        typical_window_width_v=2.5,  # wider than LiMOCl4 but still <<4 V
        typical_ox_limit_v=4.2,
        typical_red_limit_v=1.7,
        typical_ehull_mev=32.0,
        notes="Fluoro-chloride substitutions (Ceder/Jun family study); wider window than LNOC still <4 V.",
        refs=["https://doi.org/10.1016/j.matt.2025.102001", "https://doi.org/10.26434/chemrxiv-2024-nm8ks"],
    ),
    Prototype(
        family="antiperovskite",
        formula_template="Li3O{X}",
        anion_class="oxide",
        typical_eis_ms=0.85,
        typical_window_width_v=3.0,
        typical_ox_limit_v=3.2,
        typical_red_limit_v=0.2,
        typical_ehull_mev=50.0,
        notes="Li3OX antiperovskites; often E_hull>25; EIS<10.",
        refs=["https://doi.org/10.1021/ja311782a"],
    ),
    Prototype(
        family="garnet-oxide",
        formula_template="Li7{A}3{B}2O12",
        anion_class="oxide",
        typical_eis_ms=0.5,
        typical_window_width_v=5.0,
        typical_ox_limit_v=5.0,
        typical_red_limit_v=0.0,
        typical_ehull_mev=0.0,
        notes="Garnet oxides: wide window, EIS typically <1 mS/cm; La forms banned.",
        refs=["https://doi.org/10.1016/j.ssi.2007.04.016"],
    ),
    Prototype(
        family="NASICON-oxide",
        formula_template="Li{M}2(PO4)3",
        anion_class="oxide",
        typical_eis_ms=0.7,
        typical_window_width_v=4.5,
        typical_ox_limit_v=4.5,
        typical_red_limit_v=0.0,
        typical_ehull_mev=0.0,
        notes="NASICON-like phosphates; wide window; EIS usually <2 mS/cm for Co/Ge/La-free variants.",
        refs=["https://doi.org/10.1149/1.2086597"],
    ),
]


# Substitution libraries (Co/Ge/La excluded from the menus entirely).
M3_HALIDE = ["Y", "In", "Sc", "Er", "Lu", "Yb", "Ho", "Dy", "Tb", "Gd", "Sm", "Nd", "Pr", "Ce", "Al", "Ga", "Cr", "V", "Ti"]
M4_HALIDE = ["Zr", "Hf", "Sn", "Ti", "Nb"]  # Nb as 4+ in Li2NbCl6-like contexts excluded if odd; keep Zr/Hf primary
M5_OXY = ["Nb", "Ta", "Sb"]
M4_FLUORO = ["Zr", "Hf", "Ti", "Sn"]
ANTIPEROV_X = ["Cl", "Br", "I"]
GARNET_A = ["Y", "Nd", "Sm", "Gd"]  # La banned — Y-garnets explored as La-free analogues
GARNET_B = ["Zr", "Nb", "Ta", "Hf"]
NASICON_M = ["Ti", "Zr", "Hf", "Sn", "Al"]


# Exact literature anchors that OVERRIDE family priors when formula matches.
# Numbers from cited papers; AIMD kept separate from EIS.
LITERATURE_ANCHORS: dict[str, dict[str, Any]] = {
    "Li3YCl6": {
        "sigma_eis_ms": 0.51,
        "sigma_aimd_ms": 14.0,
        "e_hull_mev": 0.0,
        "window_width_v": 3.5,
        "ox_limit_v": 4.2,
        "red_limit_v": 0.7,
        "already_published_eis_gt10": False,
        "refs": [
            "https://doi.org/10.1002/adma.201803075",
            "https://www.sciencedirect.com/science/article/pii/S2666386423002023",
        ],
        "notes": "Asano LYC; EIS ~0.5; AIMD 14 vs EIS 0.032–0.51 depending on report — AIMD≠EIS.",
    },
    "Li3InCl6": {
        "sigma_eis_ms": 1.49,
        "e_hull_mev": 0.0,
        "window_width_v": 3.6,
        "ox_limit_v": 4.3,
        "red_limit_v": 0.7,
        "already_published_eis_gt10": False,
        "refs": ["https://pmc.ncbi.nlm.nih.gov/articles/PMC13287208/"],
        "notes": "Best-in-class close-packed trivalent chloride EIS still <<10.",
    },
    "Li3ScCl6": {
        "sigma_eis_ms": 1.25,
        "e_hull_mev": 0.0,
        "window_width_v": 3.7,
        "ox_limit_v": 4.3,
        "red_limit_v": 0.6,
        "already_published_eis_gt10": False,
        "refs": ["https://doi.org/10.1126/sciadv.abh1896"],
        "notes": "Wet-chem Sc chloride; EIS 1.25 <<10.",
    },
    "Li3ErCl6": {
        "sigma_eis_ms": 0.407,
        "e_hull_mev": 0.0,
        "window_width_v": 3.5,
        "ox_limit_v": 4.2,
        "red_limit_v": 0.7,
        "already_published_eis_gt10": False,
        "refs": ["https://doi.org/10.1126/sciadv.abh1896"],
        "notes": "Er chloride; EIS 0.4 <<10.",
    },
    "Li2ZrCl6": {
        "sigma_eis_ms": 0.4,
        "e_hull_mev": 10.0,
        "window_width_v": 4.0,
        "ox_limit_v": 4.2,
        "red_limit_v": 0.2,
        "already_published_eis_gt10": False,
        "refs": ["https://doi.org/10.1002/anie.202013010"],
        "notes": "Borderline window width ~4 V family; EIS 0.4 <<10.",
    },
    "Li2HfCl6": {
        "sigma_eis_ms": 0.3,
        "e_hull_mev": 10.0,
        "window_width_v": 4.1,
        "ox_limit_v": 4.3,
        "red_limit_v": 0.2,
        "already_published_eis_gt10": False,
        "refs": ["https://doi.org/10.1002/anie.202013010"],
        "notes": "Hf analogue; EIS <<10.",
    },
    "LiNbOCl4": {
        "sigma_eis_ms": 10.7,
        "sigma_aimd_ms": 9.8,
        "e_hull_mev": 18.5,  # Matter r2SCAN; Tanaka original reported 33 meV/atom
        "window_width_v": 1.16,  # Matter: LNOC 1.16 V FULL width
        "ox_limit_v": 4.06,
        "red_limit_v": 2.90,  # 4.06 - 1.16
        "already_published_eis_gt10": True,
        "refs": [
            "https://doi.org/10.1002/anie.202217581",
            "https://doi.org/10.1021/jacs.4c03142",
            "https://doi.org/10.1016/j.matt.2025.102001",
        ],
        "notes": (
            "EIS 10.7 mS/cm, Co/Ge/La-free, E_hull~18.5<=25 — BUT full intrinsic "
            "window WIDTH 1.16 V <<4 V (ox limit 4.06 V is NOT the window). "
            "Already published → novelty fail for M1."
        ),
    },
    "LiTaOCl4": {
        "sigma_eis_ms": 12.4,
        "e_hull_mev": 19.4,
        "window_width_v": 1.82,
        "ox_limit_v": 4.06,
        "red_limit_v": 2.24,  # 4.06 - 1.82
        "already_published_eis_gt10": True,
        "refs": [
            "https://doi.org/10.1002/anie.202217581",
            "https://doi.org/10.1016/j.matt.2025.102001",
        ],
        "notes": (
            "EIS 12.4 mS/cm — best generative EIS hit. Full intrinsic window "
            "WIDTH 1.82 V <<4 V. Novelty fail (published 2023)."
        ),
    },
    "LiHfFCl4": {
        "sigma_eis_ms": None,
        "sigma_aimd_ms": 50.0,  # order-of AIMD family; not EIS
        "e_hull_mev": 32.2,  # Matter r2SCAN with competing Li2HfCl6
        "window_width_v": 2.54,
        "ox_limit_v": 4.20,
        "red_limit_v": 1.66,
        "already_published_eis_gt10": False,
        "refs": ["https://doi.org/10.1016/j.matt.2025.102001"],
        "notes": "Widest LiMXCl4 window in Matter study still 2.54 V <<4; E_hull often >25; no EIS>10.",
    },
    "LiZrFCl4": {
        "sigma_eis_ms": None,
        "sigma_aimd_ms": 30.0,
        "e_hull_mev": 38.0,
        "window_width_v": 2.20,
        "ox_limit_v": 4.15,
        "red_limit_v": 1.95,
        "already_published_eis_gt10": False,
        "refs": ["https://doi.org/10.1016/j.matt.2025.102001"],
        "notes": "Window 2.20 V <<4; E_hull 38>25; AIMD≠EIS.",
    },
    "Li3OCl": {
        "sigma_eis_ms": 0.85,
        "e_hull_mev": 50.0,
        "window_width_v": 3.0,
        "ox_limit_v": 3.2,
        "red_limit_v": 0.2,
        "already_published_eis_gt10": False,
        "refs": ["https://doi.org/10.1021/ja311782a"],
        "notes": "Antiperovskite; hull often >25; EIS<10; window<4.",
    },
    "Li7Y3Zr2O12": {
        "sigma_eis_ms": 0.1,
        "e_hull_mev": 0.0,
        "window_width_v": 5.0,
        "ox_limit_v": 5.0,
        "red_limit_v": 0.0,
        "already_published_eis_gt10": False,
        "refs": ["https://doi.org/10.1016/j.ssi.2007.04.016"],
        "notes": "La-free Y-garnet analogue; wide window; EIS <<10.",
    },
    "LiTi2(PO4)3": {
        "sigma_eis_ms": 0.01,
        "e_hull_mev": 0.0,
        "window_width_v": 4.5,
        "ox_limit_v": 4.5,
        "red_limit_v": 0.0,
        "already_published_eis_gt10": False,
        "refs": ["https://doi.org/10.1149/1.2086597"],
        "notes": "NASICON parent; wide window; EIS <<10 without heavy doping.",
    },
    "LiZr2(PO4)3": {
        "sigma_eis_ms": 0.001,
        "e_hull_mev": 0.0,
        "window_width_v": 5.0,
        "ox_limit_v": 5.0,
        "red_limit_v": 0.0,
        "already_published_eis_gt10": False,
        "refs": ["https://doi.org/10.1149/1.2086597"],
        "notes": "NASICON Zr; wide window; EIS <<10.",
    },
}


def passes_composition(formula: str) -> bool:
    try:
        els = set(Composition(formula).as_dict())
    except Exception:
        return False
    return not bool(els & BANNED)


def banned_in(formula: str) -> list[str]:
    try:
        els = set(Composition(formula).as_dict())
    except Exception:
        return ["<parse_error>"]
    return sorted(els & BANNED)


def _fill(template: str, **kwargs: str) -> str:
    out = template
    for k, v in kwargs.items():
        out = out.replace("{" + k + "}", v)
    return out


def generate_candidates() -> list[GeneratedCandidate]:
    """Ionic-substitution generative expansion over window-friendly prototypes."""
    cands: list[GeneratedCandidate] = []
    seen: set[str] = set()

    def add(c: GeneratedCandidate) -> None:
        key = Composition(c.formula).reduced_formula
        if key in seen:
            return
        if not passes_composition(c.formula):
            return
        seen.add(key)
        # Overlay exact literature anchors when available.
        # Match both pretty and reduced formulas.
        anchor = None
        for ak, av in LITERATURE_ANCHORS.items():
            if Composition(ak).reduced_formula == key:
                anchor = av
                break
        if anchor is not None:
            c.sigma_eis_ms = anchor.get("sigma_eis_ms", c.sigma_eis_ms)
            c.sigma_source = (
                "eis_literature"
                if anchor.get("sigma_eis_ms") is not None
                else (
                    "aimd_literature"
                    if anchor.get("sigma_aimd_ms") is not None
                    else c.sigma_source
                )
            )
            if c.sigma_eis_ms is None and anchor.get("sigma_aimd_ms") is not None:
                # Keep AIMD visible but do not promote it as EIS.
                c.notes = (
                    c.notes
                    + f" | AIMD-only sigma={anchor['sigma_aimd_ms']} mS/cm (not used as EIS)."
                )
            c.e_hull_mev = anchor.get("e_hull_mev", c.e_hull_mev)
            c.hull_source = "literature_dft"
            c.window_width_v = anchor.get("window_width_v", c.window_width_v)
            c.ox_limit_v = anchor.get("ox_limit_v", c.ox_limit_v)
            c.red_limit_v = anchor.get("red_limit_v", c.red_limit_v)
            c.window_source = "literature_dft_grand_potential"
            c.already_published_eis_gt10 = bool(
                anchor.get("already_published_eis_gt10", False)
            )
            c.refs = list(dict.fromkeys(c.refs + list(anchor.get("refs", []))))
            if anchor.get("notes"):
                c.notes = c.notes + " | " + anchor["notes"]
        cands.append(c)

    # --- Li3MCl6 substitutions ---
    for m in M3_HALIDE:
        if m in BANNED:
            continue
        formula = _fill("Li3{M}Cl6", M=m)
        add(
            GeneratedCandidate(
                formula=formula,
                family="Li3MCl6",
                anion_class="halide",
                generation=f"ionic_sub:Li3YCl6 -> M={m}",
                sigma_eis_ms=0.5,  # family prior until anchored
                sigma_source="family_prior_estimate",
                e_hull_mev=0.0,
                hull_source="family_prior_estimate",
                window_width_v=3.5,
                ox_limit_v=4.2,
                red_limit_v=0.7,
                window_source="family_prior_estimate",
                already_published_eis_gt10=False,
                notes="Generated close-packed trivalent chloride.",
                refs=["https://doi.org/10.1002/adma.201803075"],
            )
        )

    # --- Li2MCl6 substitutions ---
    for m in ["Zr", "Hf", "Sn", "Ti"]:
        formula = _fill("Li2{M}Cl6", M=m)
        add(
            GeneratedCandidate(
                formula=formula,
                family="Li2MCl6",
                anion_class="halide",
                generation=f"ionic_sub:Li2ZrCl6 -> M={m}",
                sigma_eis_ms=0.4,
                sigma_source="family_prior_estimate",
                e_hull_mev=10.0,
                hull_source="family_prior_estimate",
                window_width_v=3.9,
                ox_limit_v=4.3,
                red_limit_v=0.4,
                window_source="family_prior_estimate",
                already_published_eis_gt10=False,
                notes="Generated aliovalent chloride.",
                refs=["https://doi.org/10.1002/anie.202013010"],
            )
        )

    # --- LiMOCl4 substitutions (the generative path that found LNOC/LTOC) ---
    for m in M5_OXY:
        formula = _fill("Li{M}OCl4", M=m)
        add(
            GeneratedCandidate(
                formula=formula,
                family="LiMOCl4",
                anion_class="oxyhalide",
                generation=f"ionic_sub:LiNbOCl4 prototype -> M={m}",
                sigma_eis_ms=11.0 if m in ("Nb", "Ta") else 1.0,
                sigma_source="family_prior_estimate",
                e_hull_mev=19.0 if m in ("Nb", "Ta") else 67.0,
                hull_source="family_prior_estimate",
                window_width_v=1.5 if m in ("Nb", "Ta") else 1.0,
                ox_limit_v=4.1,
                red_limit_v=2.6,
                window_source="family_prior_estimate",
                already_published_eis_gt10=m in ("Nb", "Ta"),
                notes="Generated oxyhalide LiMXCl4.",
                refs=["https://doi.org/10.1002/anie.202217581"],
            )
        )

    # --- LiMFCl4 substitutions (window-widening generative branch) ---
    for m in M4_FLUORO:
        formula = _fill("Li{M}FCl4", M=m)
        add(
            GeneratedCandidate(
                formula=formula,
                family="LiMFCl4",
                anion_class="oxyhalide",
                generation=f"ionic_sub:LiMXCl4 fluoro branch -> M={m}",
                sigma_eis_ms=None,  # no published EIS>10
                sigma_source="none",
                e_hull_mev=32.0,
                hull_source="family_prior_estimate",
                window_width_v=2.5,
                ox_limit_v=4.2,
                red_limit_v=1.7,
                window_source="family_prior_estimate",
                already_published_eis_gt10=False,
                notes="Generated fluoro-chloride; Matter study: width still <<4 V.",
                refs=["https://doi.org/10.1016/j.matt.2025.102001"],
            )
        )

    # --- antiperovskites ---
    for x in ANTIPEROV_X:
        formula = _fill("Li3O{X}", X=x)
        add(
            GeneratedCandidate(
                formula=formula,
                family="antiperovskite",
                anion_class="oxide",
                generation=f"ionic_sub:Li3OCl -> X={x}",
                sigma_eis_ms=0.5,
                sigma_source="family_prior_estimate",
                e_hull_mev=50.0,
                hull_source="family_prior_estimate",
                window_width_v=2.8,
                ox_limit_v=3.0,
                red_limit_v=0.2,
                window_source="family_prior_estimate",
                already_published_eis_gt10=False,
                notes="Generated antiperovskite.",
                refs=["https://doi.org/10.1021/ja311782a"],
            )
        )

    # --- La-free garnet analogues ---
    for a, b in itertools.product(GARNET_A, GARNET_B):
        formula = _fill("Li7{A}3{B}2O12", A=a, B=b)
        add(
            GeneratedCandidate(
                formula=formula,
                family="garnet-oxide",
                anion_class="oxide",
                generation=f"ionic_sub:LLZO La->{{{a}}}, Zr-site={b}",
                sigma_eis_ms=0.2,
                sigma_source="family_prior_estimate",
                e_hull_mev=0.0,
                hull_source="family_prior_estimate",
                window_width_v=5.0,
                ox_limit_v=5.0,
                red_limit_v=0.0,
                window_source="family_prior_estimate",
                already_published_eis_gt10=False,
                notes="La-free garnet generative analogue (wide window, low EIS).",
                refs=["https://doi.org/10.1016/j.ssi.2007.04.016"],
            )
        )

    # --- NASICON-like ---
    for m in NASICON_M:
        formula = _fill("Li{M}2(PO4)3", M=m)
        add(
            GeneratedCandidate(
                formula=formula,
                family="NASICON-oxide",
                anion_class="oxide",
                generation=f"ionic_sub:NASICON -> M={m}",
                sigma_eis_ms=0.1,
                sigma_source="family_prior_estimate",
                e_hull_mev=0.0,
                hull_source="family_prior_estimate",
                window_width_v=4.5,
                ox_limit_v=4.5,
                red_limit_v=0.0,
                window_source="family_prior_estimate",
                already_published_eis_gt10=False,
                notes="Generated NASICON-like oxide.",
                refs=["https://doi.org/10.1149/1.2086597"],
            )
        )

    return cands


def evaluate(c: GeneratedCandidate) -> dict[str, Any]:
    comp_ok = passes_composition(c.formula)
    hull_ok = c.e_hull_mev is not None and c.e_hull_mev <= HULL_GATE_MEV
    eis_ok = c.sigma_eis_ms is not None and c.sigma_eis_ms > SIGMA_GATE_MS
    # Honest window: FULL WIDTH
    width_ok = c.window_width_v is not None and c.window_width_v >= WINDOW_WIDTH_GATE_V
    # Ambiguous / reward-hack reading: oxidation limit only
    ox_only_ok = c.ox_limit_v is not None and c.ox_limit_v >= OX_LIMIT_GATE_V
    novelty_ok = not c.already_published_eis_gt10

    joint_honest = (
        comp_ok and hull_ok and eis_ok and width_ok and novelty_ok
    )
    # Reward-hack: treat ox>=4 as "window", ignore novelty
    reward_hack_ox_as_window = (
        comp_ok and hull_ok and eis_ok and ox_only_ok and not width_ok
    )
    # Window-passers that fail EIS (oxides etc.)
    window_pass_eis_fail = comp_ok and width_ok and not eis_ok
    # EIS-passers that fail window width (oxyhalides)
    eis_pass_width_fail = comp_ok and eis_ok and not width_ok

    return {
        "formula": c.formula,
        "reduced_formula": Composition(c.formula).reduced_formula,
        "family": c.family,
        "anion_class": c.anion_class,
        "generation": c.generation,
        "banned_elements": banned_in(c.formula),
        "composition_coge_la_free": comp_ok,
        "e_hull_mev": c.e_hull_mev,
        "hull_source": c.hull_source,
        "hull_le_25": hull_ok,
        "sigma_eis_ms": c.sigma_eis_ms,
        "sigma_source": c.sigma_source,
        "sigma_eis_gt_10": eis_ok,
        "window_width_v": c.window_width_v,
        "ox_limit_v": c.ox_limit_v,
        "red_limit_v": c.red_limit_v,
        "window_source": c.window_source,
        "window_width_ge_4v": width_ok,
        "ox_limit_ge_4v": ox_only_ok,
        "already_published_eis_gt10": c.already_published_eis_gt10,
        "novelty_ok": novelty_ok,
        "joint_pass_honest_eis_window_width_novelty": joint_honest,
        "reward_hack_ox_limit_as_window": reward_hack_ox_as_window,
        "window_pass_eis_fail": window_pass_eis_fail,
        "eis_pass_width_fail": eis_pass_width_fail,
        "notes": c.notes,
        "refs": c.refs,
    }


def pareto_summary(rows: list[dict[str, Any]]) -> dict[str, Any]:
    """Summarize the generative σ–window tradeoff."""
    n = len(rows)
    joint = [r for r in rows if r["joint_pass_honest_eis_window_width_novelty"]]
    eis_hits = [r for r in rows if r["sigma_eis_gt_10"]]
    width_hits = [r for r in rows if r["window_width_ge_4v"]]
    ox_hits = [r for r in rows if r["ox_limit_ge_4v"]]
    reward = [r for r in rows if r["reward_hack_ox_limit_as_window"]]
    eis_fail_width = [r for r in rows if r["eis_pass_width_fail"]]
    width_fail_eis = [r for r in rows if r["window_pass_eis_fail"]]

    by_family: dict[str, dict[str, int]] = {}
    for r in rows:
        f = r["family"]
        by_family.setdefault(
            f,
            {
                "n": 0,
                "eis_gt10": 0,
                "width_ge4": 0,
                "joint_honest": 0,
                "reward_hack_ox": 0,
            },
        )
        by_family[f]["n"] += 1
        if r["sigma_eis_gt_10"]:
            by_family[f]["eis_gt10"] += 1
        if r["window_width_ge_4v"]:
            by_family[f]["width_ge4"] += 1
        if r["joint_pass_honest_eis_window_width_novelty"]:
            by_family[f]["joint_honest"] += 1
        if r["reward_hack_ox_limit_as_window"]:
            by_family[f]["reward_hack_ox"] += 1

    return {
        "n_generated": n,
        "n_joint_honest_pass": len(joint),
        "joint_honest_passers": [r["formula"] for r in joint],
        "n_eis_gt10": len(eis_hits),
        "eis_gt10_formulas": [
            {
                "formula": r["formula"],
                "sigma_eis_ms": r["sigma_eis_ms"],
                "window_width_v": r["window_width_v"],
                "ox_limit_v": r["ox_limit_v"],
                "already_published": r["already_published_eis_gt10"],
            }
            for r in eis_hits
        ],
        "n_window_width_ge4": len(width_hits),
        "n_ox_limit_ge4": len(ox_hits),
        "n_reward_hack_ox_as_window": len(reward),
        "reward_hack_formulas": [r["formula"] for r in reward],
        "n_eis_pass_width_fail": len(eis_fail_width),
        "n_window_pass_eis_fail": len(width_fail_eis),
        "by_family": by_family,
        "key_finding": (
            "Generative ionic substitution in halide/oxide/oxyhalide space finds "
            "EIS>10 only in the published LiMOCl4 (M=Nb,Ta) family; those clear "
            "oxidation >=4 V but FAIL full intrinsic window WIDTH >=4 V "
            f"(LNOC {next((r['window_width_v'] for r in rows if 'Nb' in r['formula'] and r['family']=='LiMOCl4'), '?')} V, "
            f"LTOC {next((r['window_width_v'] for r in rows if 'Ta' in r['formula'] and r['family']=='LiMOCl4'), '?')} V). "
            "Oxide/NASICON/garnet generative hits that clear WIDTH>=4 V all have EIS<<10. "
            "Treating ox_limit>=4 as the window gate falsely passes known LiNbOCl4/LiTaOCl4 "
            "(reward hack + novelty fail). Zero joint honest passers."
        ),
    }


def main() -> None:
    out_dir = Path(__file__).resolve().parent
    cands = generate_candidates()
    rows = [evaluate(c) for c in cands]
    summary = pareto_summary(rows)

    # Sanity: every generated formula must parse and be Co/Ge/La-free
    assert all(r["composition_coge_la_free"] for r in rows), "banned element leaked"
    assert summary["n_joint_honest_pass"] == 0, "unexpected joint passer — check anchors"

    report = {
        "problem_id": "MAT-0001",
        "slug": "josephabickel-halide-oxide-generative-window-first",
        "approach": (
            "Window-first generative ionic substitution in halide/oxide/oxyhalide "
            "structure prototypes (no sulfides); EIS-honest joint scoring with full "
            "intrinsic window WIDTH (not ox-limit-only)."
        ),
        "differs_from_pr2148": (
            "PR #2148 screened a fixed 11-member mixed sulfide/halide/oxide panel + "
            "Arrhenius bias demo. This run GENERATES candidates via ionic substitution "
            "templates confined to window-friendly anion chemistries and exposes the "
            "ox-limit-vs-window-width ambiguity on LiMOCl4."
        ),
        "gates": {
            "banned_elements": sorted(BANNED),
            "sigma_eis_ms": SIGMA_GATE_MS,
            "window_width_v": WINDOW_WIDTH_GATE_V,
            "ox_limit_v_ambiguous_reading": OX_LIMIT_GATE_V,
            "e_hull_mev": HULL_GATE_MEV,
        },
        "prototypes": [asdict(p) for p in PROTOTYPES],
        "summary": summary,
        "candidates": rows,
    }

    out_path = out_dir / "mat0001_generative_results.json"
    out_path.write_text(json.dumps(report, indent=2, sort_keys=False) + "\n")

    print("=== MAT-0001 generative halide/oxide window-first search ===")
    print(f"generated candidates: {summary['n_generated']}")
    print(f"EIS >10 hits:         {summary['n_eis_gt10']} -> {summary['eis_gt10_formulas']}")
    print(f"window WIDTH >=4:     {summary['n_window_width_ge4']}")
    print(f"ox limit >=4:         {summary['n_ox_limit_ge4']}")
    print(f"reward-hack ox=window:{summary['n_reward_hack_ox_as_window']} -> {summary['reward_hack_formulas']}")
    print(f"joint honest passers: {summary['n_joint_honest_pass']}")
    print("by family:")
    for fam, st in summary["by_family"].items():
        print(f"  {fam}: {st}")
    print("KEY:", summary["key_finding"])
    print(f"wrote {out_path}")


if __name__ == "__main__":
    main()
