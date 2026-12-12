"""DFT (QE, PBE and PBE-D3(BJ), SSSP 1.3 efficiency, k = ceil(15/L)) of Na3SO4Cl -> NaCl + Na2SO4 for the ordered P4/nmm
cell (18 atoms) and the cubic parallel-sulfate cell (9 atoms, Guan-like), on MACE-OMat-0 + D3 geometries
(sulfate_hull_prep.py, run first in its own process). Compares with MACE on the same geometries.
Output: results/dft_sulfate/hull.json. Usage: QE_NP=2 python dft_sulfate_hull.py"""
import json, pathlib, subprocess, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from dft_qe import run_scf, sssp_table  # noqa: E402
from ase.io import read
from pymatgen.core import Composition
ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "results" / "dft_sulfate"
if not (OUT / "geometries.json").exists():
    subprocess.run([sys.executable, "-u", "-X", "utf8", "-W", "ignore", str(pathlib.Path(__file__).with_name("sulfate_hull_prep.py"))], check=True)
geo = json.loads((OUT / "geometries.json").read_text())
sssp = sssp_table()
E = {}
for k, g in geo.items():
    at = read(OUT / f"{k}.cif")
    nfu = Composition(at.get_chemical_formula()).get_reduced_composition_and_factor()[1]
    E[k] = {"nfu": nfu, "mace": g["E_mace_eV"] / nfu}
    for tag, d3 in (("pbe", False), ("pbed3", True)):
        r = run_scf(at, "hull-Na3SO4Cl", f"{k}_{tag}", sssp, d3=d3)
        E[k][tag] = r["E"] / nfu
    print(k, E[k], flush=True)
rx = {}
for cand in ("Na3SO4Cl_P4nmm", "Na3SO4Cl_cubic_parallel"):
    for m in ("pbe", "pbed3", "mace"):
        rx[f"{cand} -> NaCl + Na2SO4, {m}, meV/atom"] = round(1000 * (E[cand][m] - E["NaCl"][m] - E["Na2SO4"][m]) / 9, 1)
    rx[f"{cand} minus P4nmm, pbed3, meV/atom"] = round(1000 * (E[cand]["pbed3"] - E["Na3SO4Cl_P4nmm"]["pbed3"]) / 9, 1)
print(json.dumps(rx, indent=1, ensure_ascii=False), flush=True)
(OUT / "hull.json").write_text(json.dumps({"E_per_fu": E, "reactions": rx}, indent=2, ensure_ascii=False))
