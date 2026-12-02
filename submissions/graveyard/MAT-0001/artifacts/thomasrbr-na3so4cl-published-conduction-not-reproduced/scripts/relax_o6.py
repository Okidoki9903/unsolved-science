"""Relax the explorer's O6 start (K3SO4F-type ordering) of Na3SO4Cl with MACE-OMat-0 + D3 (full cell) and compare with the
best 2x2x2 order (-47.383 eV/f.u.). Usage: python relax_o6.py"""
import pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from md_conductivity import make_calculator  # noqa: E402
from sulfate_reaction import relax_full, per_fu  # noqa: E402
from ase.io import read, write
ROOT = pathlib.Path(__file__).resolve().parent.parent
D = ROOT / "explorateur" / "structures" / "ap_sulfate"
calc = make_calculator("mace-omat-d3")
for f in (D / "orientations" / "O6_type_K3SO4F_primitive.cif", D / "Na3SO4Cl_ordre_O4_primitif.cif"):
    e, at = relax_full(read(f), calc)
    efu, form, nfu = per_fu(at, e)
    write(ROOT / "results" / "sulfate_md_start" / f"relaxed_{f.stem}.cif", at)
    print(f"{f.stem}: {len(at)} atoms {form}  E/fu = {efu:.4f} eV  ({1000*(efu+47.383)/9:+.1f} meV/atom vs -47.383)  V/fu = {at.get_volume()/(len(at)/9):.2f} A3", flush=True)
