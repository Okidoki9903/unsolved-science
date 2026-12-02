"""Inherent-structure analysis of an MD run: relax frames every --every-ps (fixed cell) and track (i) the relaxed energy
vs time and (ii) how many Na sit > 2 A from every Na site of the starting structure (col / interstitial population).
If the inherent energy drops then plateaus, early 'hops' were relaxation of a random vacancy arrangement, not
diffusion; diffusion must then be measured after the plateau.
Uses the all-atom checkpoint results/<label>/<model>/partial_<T>.npz and the starting structure (for the cell).
Usage: python inherent.py candidates/X.cif results/<label>/mace-omat-d3/partial_400.npz [--every-ps 10]
"""
from __future__ import annotations

import argparse
import json
import pathlib
import sys

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from md_conductivity import make_calculator  # noqa: E402
from neb_na import _mic, relax_fixed_cell  # noqa: E402


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("start")
    ap.add_argument("partial")
    ap.add_argument("--every-ps", type=float, default=10.0)
    ap.add_argument("--frame-ps", type=float, default=0.1)
    ap.add_argument("--model", default="mace-omat-d3")
    a = ap.parse_args()
    from ase.io import read
    start = read(a.start)
    d = np.load(a.partial)
    traj, symbols = d["traj"], list(d["symbols"])
    cell = start.cell.array
    calc = make_calculator(a.model)
    na = [i for i, s in enumerate(symbols) if s == "Na"]
    sites0 = start.positions[[i for i, s in enumerate(start.get_chemical_symbols()) if s == "Na"]]
    step = int(round(a.every_ps / a.frame_ps))
    rows = []
    for k in list(range(0, len(traj), step)) + [len(traj) - 1]:
        at = start.copy()
        at.set_chemical_symbols(symbols)
        at.positions = traj[k]
        at.wrap()
        e = relax_fixed_cell(at, calc, fmax=0.03, steps=800)
        off = [min(np.linalg.norm(_mic(at.positions[i] - s, cell)) for s in sites0) for i in na]
        rows.append({"t_ps": round(k * a.frame_ps, 1), "E_inherent_eV": round(float(e), 4),
                     "n_Na_off_site_gt2A": int(sum(o > 2.0 for o in off)),
                     "max_off_A": round(float(max(off)), 2)})
        print(rows[-1], flush=True)
    e0 = rows[0]["E_inherent_eV"]
    for r in rows:
        r["dE_meV_per_atom"] = round(1000 * (r["E_inherent_eV"] - e0) / len(start), 2)
    out = pathlib.Path(a.partial).with_name("inherent.json")
    out.write_text(json.dumps(rows, indent=2))
    print(json.dumps([(r["t_ps"], r["dE_meV_per_atom"], r["n_Na_off_site_gt2A"]) for r in rows]))


if __name__ == "__main__":
    main()
