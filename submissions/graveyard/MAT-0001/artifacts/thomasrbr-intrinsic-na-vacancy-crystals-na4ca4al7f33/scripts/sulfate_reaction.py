"""Reaction energies of the sulfate antiperovskites Na3SO4X (X = Cl, F, Br) and two REAL controls, with two MLIPs.

Guan et al. 2024 (ACS AMI 16, 70665) predict Na3ClSO4 on the hull with 9.38 mS/cm. Controls: kogarkoite Na3SO4F (mp-560222,
a real mineral: must come out stable or nearly so) and sulfohalite Na6ClF(SO4)2 (mp-23657, real). Reactions:
  Na3SO4X        -> NaX + Na2SO4                 (per atom of Na3SO4X, 9 atoms/f.u.)
  Na6ClF(SO4)2   -> NaCl + NaF + 2 Na2SO4        (per atom, 18 atoms/f.u.)
Every structure is fully relaxed (positions + cell). For Na3SO4Cl, 3 extra 2x2x2 cells with randomly rotated SO4 tetrahedra
are relaxed too (orientational order may lower the energy). Two models (default mace-omat-d3 and mace-d3) give the
independent repeat required on this machine (faulty RAM: no single-calculation number is quoted).
Usage: python sulfate_reaction.py [--models mace-omat-d3 mace-d3]
"""
from __future__ import annotations

import argparse
import json
import pathlib
import sys

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from md_conductivity import make_calculator  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parent.parent
AP = ROOT / "explorateur" / "structures" / "ap_sulfate"
FILES = {
    "NaCl": ROOT / "structures" / "mp-22862_NaCl.cif",
    "NaF": ROOT / "structures" / "ref_NaF_mp-682.cif",
    "NaBr": ROOT / "structures" / "ref_NaBr_mp-22916.cif",
    "Na2SO4": ROOT / "structures" / "ref_Na2SO4_mp-4770.cif",
    "Na3SO4Cl_ap": AP / "Na3SO4Cl_secoue.cif",
    "Na3SO4F_ap": AP / "Na3SO4F_secoue.cif",
    "Na3SO4Br_ap": AP / "Na3SO4Br_secoue.cif",
    "Na3SO4F_kogarkoite": ROOT / "candidates" / "fw_mp-560222_Na3SO4F.cif",
    "Na6ClF(SO4)2_sulfohalite": ROOT / "candidates" / "fw_mp-23657_Na6ClFSO42.cif",
}


def rot(rng):
    q = rng.normal(size=4)
    q /= np.linalg.norm(q)
    w, x, y, z = q
    return np.array([[1 - 2 * (y * y + z * z), 2 * (x * y - z * w), 2 * (x * z + y * w)],
                     [2 * (x * y + z * w), 1 - 2 * (x * x + z * z), 2 * (y * z - x * w)],
                     [2 * (x * z - y * w), 2 * (y * z + x * w), 1 - 2 * (x * x + y * y)]])


def random_so4(at, seed):
    from ase.neighborlist import neighbor_list
    at = at.repeat((2, 2, 2))
    rng = np.random.default_rng(seed)
    sym = np.array(at.get_chemical_symbols())
    i, j, D = neighbor_list("ijD", at, 1.75)
    pos = at.positions.copy()
    for s in np.where(sym == "S")[0]:
        R = rot(rng)
        for o, v in zip(j[i == s], D[i == s]):
            if sym[o] == "O":
                pos[o] = pos[s] + R @ v
    at.positions = pos
    return at


def relax_full(at, calc):
    from ase.filters import FrechetCellFilter
    from ase.optimize import FIRE
    at.calc = calc
    FIRE(FrechetCellFilter(at), logfile=None).run(fmax=0.01, steps=2000)
    return at.get_potential_energy(), at


def per_fu(at, e):
    from pymatgen.core import Composition
    c = Composition(at.get_chemical_formula())
    n = c.get_reduced_composition_and_factor()[1]
    return e / n, c.reduced_formula, c.reduced_composition.num_atoms


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--models", nargs="+", default=["mace-omat-d3", "mace-omat", "mace-d3", "mace"])
    a = ap.parse_args()
    from ase.io import read
    out = {}
    for model in a.models:
        calc = make_calculator(model)
        E = {}
        for name, f in FILES.items():
            e, at = relax_full(read(f), calc)
            efu, form, nfu = per_fu(at, e)
            E[name] = {"E_fu": efu, "formula": form, "atoms_per_fu": nfu,
                       "V_fu_A3": round(float(at.get_volume() / (at.get_global_number_of_atoms() / nfu)), 2)}
            print(f"[{model}] {name:26s} {form:14s} E/fu = {efu:.4f} eV", flush=True)
        for k in range(3):
            e, at = relax_full(random_so4(read(FILES["Na3SO4Cl_ap"]), 100 + k), calc)
            efu, form, nfu = per_fu(at, e)
            E[f"Na3SO4Cl_ap_222_rot{k}"] = {"E_fu": efu, "formula": form, "atoms_per_fu": nfu,
                                            "V_fu_A3": round(float(at.get_volume() / (len(at) / nfu)), 2)}
            print(f"[{model}] Na3SO4Cl 2x2x2 rot{k}          E/fu = {efu:.4f} eV", flush=True)
        best_cl = min(v["E_fu"] for k, v in E.items() if k.startswith("Na3SO4Cl_ap"))
        rx = {}
        for X, ap_key in (("Cl", None), ("F", "Na3SO4F_ap"), ("Br", "Na3SO4Br_ap")):
            e3 = best_cl if X == "Cl" else E[ap_key]["E_fu"]
            rx[f"Na3SO4{X}_ap -> Na{X} + Na2SO4"] = 1000 * (e3 - E[f"Na{X}"]["E_fu"] - E["Na2SO4"]["E_fu"]) / 9
        rx["kogarkoite Na3SO4F -> NaF + Na2SO4"] = 1000 * (E["Na3SO4F_kogarkoite"]["E_fu"] - E["NaF"]["E_fu"]
                                                         - E["Na2SO4"]["E_fu"]) / 9
        rx["sulfohalite -> NaCl + NaF + 2 Na2SO4"] = 1000 * (E["Na6ClF(SO4)2_sulfohalite"]["E_fu"] - E["NaCl"]["E_fu"]
                                                           - E["NaF"]["E_fu"] - 2 * E["Na2SO4"]["E_fu"]) / 18
        rx["Na3SO4F_ap minus kogarkoite"] = 1000 * (E["Na3SO4F_ap"]["E_fu"] - E["Na3SO4F_kogarkoite"]["E_fu"]) / 9
        out[model] = {"energies": E, "reactions_meV_per_atom": {k: round(v, 1) for k, v in rx.items()}}
        print(f"[{model}] reactions (meV/atom): " + json.dumps(out[model]["reactions_meV_per_atom"], ensure_ascii=False), flush=True)
        del calc
    # theorist's hypothesis (2026-11-30): published -51 meV/atom = candidate WITH D3 vs references WITHOUT D3.
    # Same base model with/without D3 -> the "inconsistent" number is E_cand(base-d3) - E_refs(base).
    for base in ("mace-omat", "mace"):
        if base in out and base + "-d3" in out:
            Ed, En = out[base + "-d3"]["energies"], out[base]["energies"]
            best_d = min(v["E_fu"] for k, v in Ed.items() if k.startswith("Na3SO4Cl_ap"))
            out[f"inconsistent_{base}"] = {
                "Na3SO4Cl(D3) - NaCl - Na2SO4 (no D3), meV/atom": round(1000 * (best_d - En["NaCl"]["E_fu"] - En["Na2SO4"]["E_fu"]) / 9, 1),
                "kogarkoite(D3) - NaF - Na2SO4 (no D3), meV/atom": round(1000 * (Ed["Na3SO4F_kogarkoite"]["E_fu"] - En["NaF"]["E_fu"]
                                                                              - En["Na2SO4"]["E_fu"]) / 9, 1)}
            print(f"inconsistent ({base}): {out[f'inconsistent_{base}']}", flush=True)
    for model in a.models:
        E = out[model]["energies"]
        vcl = min((v for k, v in E.items() if k.startswith("Na3SO4Cl_ap")), key=lambda v: v["E_fu"])["V_fu_A3"]
        vr = E["NaCl"]["V_fu_A3"] + E["Na2SO4"]["V_fu_A3"]
        out[model]["volumes"] = {"Na3SO4Cl_best": vcl, "NaCl+Na2SO4": round(vr, 2), "density_ratio_cand_over_products": round(vr / vcl, 3),
                                 "kogarkoite": E["Na3SO4F_kogarkoite"]["V_fu_A3"],
                                 "NaF+Na2SO4": round(E["NaF"]["V_fu_A3"] + E["Na2SO4"]["V_fu_A3"], 2)}
        print(f"[{model}] volumes per f.u. (A3): {out[model]['volumes']}", flush=True)
    (ROOT / "results" / "sulfate_reaction.json").write_text(json.dumps(out, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
