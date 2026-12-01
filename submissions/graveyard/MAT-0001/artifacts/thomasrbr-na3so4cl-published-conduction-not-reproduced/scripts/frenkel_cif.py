"""Rebuild and relax the 'distant' Frenkel pair of exchange_neb.py (void 0, Na at the median distance), exactly as there,
and write it (and the relaxed perfect crystal) as CIF for the DFT check. Runs MACE in its own process so its memory is
released before QE starts. Output: results/exchange_neb/frenkel_distant.cif, perfect_relaxed.cif"""
import pathlib, sys
import numpy as np
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from md_conductivity import make_calculator  # noqa: E402
from neb_na import relax_fixed_cell, find_voids, _mic  # noqa: E402
from ase.io import read, write
ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "results" / "exchange_neb"
calc = make_calculator("mace-omat-d3")
perfect = read(ROOT / "results" / "sulfate_md_start" / "Na3SO4Cl_222_best.cif")
e0 = relax_fixed_cell(perfect, calc); write(OUT / "perfect_relaxed.cif", perfect)
cell = perfect.cell.array
na = np.where(np.array(perfect.get_chemical_symbols()) == "Na")[0]
vp, rad = find_voids(perfect, 1.9)[0]
dn = sorted((float(np.linalg.norm(_mic(perfect.positions[i] - vp, cell))), int(i)) for i in na)
_, i = dn[len(dn) // 2]
at = perfect.copy(); at.positions[i] = vp
e = relax_fixed_cell(at, calc); write(OUT / "frenkel_distant.cif", at)
print(f"Frenkel distant (Na {i}): E_F(MACE) = {e - e0:.3f} eV", flush=True)
