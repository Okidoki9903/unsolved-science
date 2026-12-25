"""DFT (PBE, QE) check of a solid-state reaction energy, compared with the MLIP value on the SAME geometries.
Reaction checked first: NaAlCl4 + AlOCl -> NaAl2OCl5 (anion corrections cancel exactly: same atoms both sides).
Usage: python dft_reaction.py
"""
import json, pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from ase.io import read
from dft_qe import run_scf, sssp_table
from md_conductivity import make_calculator

ROOT = pathlib.Path(__file__).resolve().parent.parent
# geometries relaxed with MACE-OMat + D3 (validated: NaAlCl4 152.9 A3/Na vs 157.3 measured; ORB/no-D3 cells were
# 7-13 % too large, which biases a reaction between a layered (AlOCl) and two molecular-anion salts)
PH = {"AlOCl": ROOT / "structures/relaxed_mace-omat-d3_AlOCl.cif",
      "NaAlCl4": ROOT / "structures/relaxed_mace-omat-d3_NaAlCl4.cif",
      "NaAl2OCl5": ROOT / "structures/relaxed_mace-omat-d3_NaAl2OCl5.cif"}
FU = {"AlOCl": 3, "NaAlCl4": 6, "NaAl2OCl5": 9}   # atoms per formula unit
sssp = sssp_table()
res = {}
atoms_by_name = {}
for name, path in PH.items():
    at = read(path)
    nfu = len(at) / FU[name]
    kp = "gamma" if name == "NaAl2OCl5" else None   # 72 atoms at 2x2x2 needs 12.6 GB (OOM-killed in WSL)
    d0 = run_scf(at, "rxn-NaAl2OCl5-d3geo", name + "_pbe", sssp, kpts=kp)
    d3 = run_scf(at, "rxn-NaAl2OCl5-d3geo", name + "_pbed3", sssp, kpts=kp, d3=True)
    atoms_by_name[name] = at
    res[name] = {"natoms": len(at), "nfu": nfu, "E_pbe_fu": d0["E"] / nfu, "E_pbed3_fu": d3["E"] / nfu,
                 "kpts": d0["kpts"]}
    print(name, res[name], flush=True)
# k-point error estimate for a Gamma-only cell of the candidate's size: NaAlCl4 2x1x1 at Gamma vs converged grid
sc = read(PH["NaAlCl4"]).repeat((2, 1, 1))
for tag, use_d3 in (("NaAlCl4_211_gamma_pbe", False), ("NaAlCl4_211_gamma_pbed3", True)):
    dg = run_scf(sc, "rxn-NaAl2OCl5-d3geo", tag, sssp, kpts="gamma", d3=use_d3)
    key = "E_pbed3_fu" if use_d3 else "E_pbe_fu"
    res[tag] = {"E_fu": dg["E"] / 8, "error_vs_converged_meV_per_atom": 1000 * (dg["E"] / 8 - res["NaAlCl4"][key]) / 6}
    print(tag, res[tag], flush=True)
# the MLIP is loaded only now: keeping a 1.4 GB model idle during hours of QE starved the 16 GB machine
calc = make_calculator("mace-omat-d3")
for name, at in atoms_by_name.items():
    at.calc = calc
    res[name]["E_ml_fu"] = at.get_potential_energy() / res[name]["nfu"]
for k in ("E_pbe_fu", "E_pbed3_fu", "E_ml_fu"):
    dE = res["NaAl2OCl5"][k] - res["NaAlCl4"][k] - res["AlOCl"][k]
    res[f"dE_rxn_{k}_eV_per_fu"] = dE
    res[f"dE_rxn_{k}_meV_per_atom"] = 1000 * dE / 9
print(json.dumps({k: v for k, v in res.items() if k.startswith("dE")}, indent=2))
(ROOT / "dft_runs" / "rxn-NaAl2OCl5-d3geo" / "reaction.json").write_text(json.dumps(res, indent=2))
