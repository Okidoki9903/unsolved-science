"""Convex hull from CACHED MLIP energies only (no model loaded): reference phases from data/hull_cache/<model>.json and
the MP system file, candidate energy given on the command line (relaxed cell energy). Same MP2020 logic as hull.py.
Usage: python hull_offline.py cand.cif E_eV --model mace-omat-d3 [--raw]"""
import argparse, json, pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import hull  # noqa: E402
from ase.io import read
from pymatgen.analysis.phase_diagram import PDEntry, PhaseDiagram
from pymatgen.core import Composition, Structure
from pymatgen.io.ase import AseAtomsAdaptor
ap = argparse.ArgumentParser(); ap.add_argument("cif"); ap.add_argument("E", type=float); ap.add_argument("--model", default="mace-omat-d3")
ap.add_argument("--raw", action="store_true")
a = ap.parse_args()
cache = json.loads((hull.CACHE / f"{a.model}.json").read_text())
at = read(a.cif); els = sorted(set(at.get_chemical_symbols()))
refs, missing = [], []
for d in hull.mp_phases(els):
    if d["id"] not in cache:
        missing.append(d["id"]); continue
    st = Structure.from_dict(d["structure"]); cE = cache[d["id"]]["E"]
    ent = PDEntry(Composition(cache[d["id"]]["formula"]), cE, name=d["id"]) if a.raw else hull.mp2020_entry(st, cE, d["id"])
    if a.raw and (d["id"] in hull.EXCLUDE_IDS):
        ent = None
    if ent is not None:
        refs.append(ent)
st_c = AseAtomsAdaptor.get_structure(at); comp = st_c.composition
cand = PDEntry(comp, a.E, name="cand") if a.raw else hull.mp2020_entry(st_c, a.E, "cand", candidate=True)
pd = PhaseDiagram(refs + [cand])
eh = pd.get_e_above_hull(cand, allow_negative=True)
dec = pd.get_decomposition(comp) if eh > 0 else {}
print(f"{comp.reduced_formula}: E_hull = {1000*eh:.1f} meV/atom ({'raw' if a.raw else 'MP2020'}); refs used {len(refs)}, missing from cache {len(missing)} {missing}")
print("decomposes to: " + ", ".join(f"{e.composition.reduced_formula} ({e.name}) {w:.3f}" for e, w in dec.items()))
