"""Build an aliovalently doped supercell and keep the lowest-energy configuration (MLIP single points + relax).

Example (Na2.875Sb0.875W0.125S4 from tetragonal Na3SbS4, 2x2x2 supercell):
  python make_doped.py structures/mp-10167_Na3SbS4.cif --supercell 2 2 2 --sub Sb:W:2 --remove Na:2 \
      --samples 24 --out structures/Na2.875Sb0.875W0.125S4.cif

--sub A:B:n     replace n atoms of element A by B (repeatable)
--remove X:n    remove n atoms of element X (repeatable), e.g. Na vacancies for charge balance
--add-anion     (not used yet)
Charge neutrality is checked with nominal oxidation states (--ox, default Na+1 S-2 Se-2 Cl-1 Br-1 O-2 P+5 Sb+5
Sn+4 Si+4 W+6 Mo+6 Zr+4 Al+3 Ti+4 Ge+4 B+3 N-3 I-1 F-1 Ca+2 Mg+2 Zn+2 Fe+2 Ga+3 Ta+5 Nb+5).
"""
from __future__ import annotations

import argparse
import json
import pathlib
import sys

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from md_conductivity import make_calculator, relax  # noqa: E402

OX = {"Na": 1, "K": 1, "Li": 1, "S": -2, "Se": -2, "O": -2, "Cl": -1, "Br": -1, "I": -1, "F": -1, "N": -3,
      "P": 5, "Sb": 5, "Sn": 4, "Si": 4, "Ge": 4, "W": 6, "Mo": 6, "Zr": 4, "Ti": 4, "Al": 3, "B": 3, "Ga": 3,
      "Ca": 2, "Mg": 2, "Zn": 2, "Fe": 2, "Ta": 5, "Nb": 5, "Hf": 4, "Y": 3}


def charge(symbols) -> int:
    return sum(OX[s] for s in symbols)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("structure")
    ap.add_argument("--supercell", type=int, nargs=3, default=[1, 1, 1])
    ap.add_argument("--sub", action="append", default=[])
    ap.add_argument("--remove", action="append", default=[])
    ap.add_argument("--samples", type=int, default=16)
    ap.add_argument("--keep", type=int, default=3, help="relax the K lowest single-point configurations")
    ap.add_argument("--model", default="orb")
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--out", required=True)
    a = ap.parse_args()

    from ase.io import read, write
    base = read(a.structure).repeat(a.supercell)
    calc = make_calculator(a.model)
    rng = np.random.default_rng(a.seed)
    cands = []
    for i in range(a.samples):
        at = base.copy()
        sym = at.get_chemical_symbols()
        for spec in a.sub:
            A, B, n = spec.split(":")
            idx = [j for j, s in enumerate(sym) if s == A]
            for j in rng.choice(idx, int(n), replace=False):
                sym[j] = B
        at.set_chemical_symbols(sym)
        drop = []
        for spec in a.remove:
            X, n = spec.split(":")
            idx = [j for j, s in enumerate(at.get_chemical_symbols()) if s == X]
            drop += list(rng.choice(idx, int(n), replace=False))
        del at[sorted(drop)]
        q = charge(at.get_chemical_symbols())
        if q != 0:
            raise SystemExit(f"configuration is not charge neutral (q={q:+d}); adjust --sub / --remove")
        at.calc = calc
        e = at.get_potential_energy() / len(at)
        cands.append((e, i, at))
        print(f"sample {i:3d}: E_sp = {e:.5f} eV/atom", flush=True)
    cands.sort(key=lambda c: c[0])
    best = None
    for e0, i, at in cands[: a.keep]:
        at.calc = calc
        relax(at)
        e = at.get_potential_energy() / len(at)
        print(f"relaxed sample {i}: {e0:.5f} -> {e:.5f} eV/atom", flush=True)
        if best is None or e < best[0]:
            best = (e, i, at.copy())
    e, i, at = best
    out = pathlib.Path(a.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    write(out, at)
    meta = {"source": a.structure, "supercell": a.supercell, "sub": a.sub, "remove": a.remove, "samples": a.samples,
            "model": a.model, "seed": a.seed, "best_sample": i, "E_eV_per_atom": e,
            "spread_sp_meV_per_atom": 1000 * (cands[-1][0] - cands[0][0]), "formula": at.get_chemical_formula()}
    out.with_suffix(".json").write_text(json.dumps(meta, indent=2))
    print(json.dumps(meta, indent=2))


if __name__ == "__main__":
    main()
