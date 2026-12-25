"""Static Na+ defect energetics with the MLIP (default MACE-OMat-D3): voids, Frenkel energy, vacancy-hop NEB barriers.

Why: in the ordered stoichiometric crystal no Na hop occurs in tens of ps of MD (rare events), so barriers are
computed directly. Steps, in a supercell with every width >= --min-width (fixed cell, positions relaxed):
 1. voids = grid points >= --void-min (A) from every atom, clustered; the ones within 4 A of a Na are hop targets;
 2. Frenkel pair: the Na closest to a void is moved into it and relaxed; E_F = E(Frenkel) - E(perfect). If it slides back
    (ends < 1 A from its original site), the interstitial is not metastable and that is reported instead;
 3. charge-neutral vacancy: remove one Na and the Cl FARTHEST from it (keeps the Na vacancy free of a bound Cl vacancy);
    relax; then, for the --n-hops nearest Na neighbours of the vacant site, climbing-image NEB (IDPP interpolation)
    for the hop into the vacancy. Barrier = E(saddle) - E(initial).
Usage: python neb_na.py structures/relaxed_mace-omat-d3_NaAl2OCl5.cif --label NaAl2OCl5 [--model mace-omat-d3]
Writes results/neb_<label>.json.
"""
from __future__ import annotations

import argparse
import json
import math
import pathlib
import sys

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from md_conductivity import make_calculator, supercell  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parent.parent


def relax_fixed_cell(atoms, calc, fmax=0.03, steps=600):
    from ase.optimize import FIRE
    atoms.calc = calc
    FIRE(atoms, logfile=None).run(fmax=fmax, steps=steps)
    return atoms.get_potential_energy()


def find_voids(atoms, void_min: float, spacing: float = 0.35):
    cell = atoms.cell.array
    n = [max(4, int(math.ceil(L / spacing))) for L in atoms.cell.lengths()]
    g = np.stack(np.meshgrid(*[np.arange(k) / k for k in n], indexing="ij"), -1).reshape(-1, 3)
    pts = g @ cell
    frac_at = atoms.get_scaled_positions()
    best = np.full(len(pts), 1e9)
    for fa in frac_at:                               # min-image distance from each grid point to each atom
        d = g - fa
        d -= np.round(d)
        r = np.linalg.norm(d @ cell, axis=1)
        best = np.minimum(best, r)
    keep = best >= void_min
    cand, rad = pts[keep], best[keep]
    order = np.argsort(-rad)
    voids = []
    for k in order:                                  # greedy clustering: keep local maxima >= 1.5 A apart
        p = cand[k]
        if all(np.linalg.norm(_mic(p - v, cell)) > 1.5 for v, _ in voids):
            voids.append((p, rad[k]))
    return voids


def _mic(v, cell):
    f = np.linalg.solve(cell.T, v)
    f -= np.round(f)
    return f @ cell


def neb_barrier(init, final, calc, n_images: int = 7, fmax: float = 0.05):
    from ase.mep import NEB
    from ase.optimize import FIRE
    images = [init.copy()] + [init.copy() for _ in range(n_images)] + [final.copy()]
    for im in images:
        im.calc = calc
    neb = NEB(images, climb=True, allow_shared_calculator=True)
    neb.interpolate("idpp", mic=True)
    FIRE(neb, logfile=None).run(fmax=fmax, steps=800)
    e = [im.get_potential_energy() for im in images]
    return max(e) - e[0], e[-1] - e[0], e


def fcomp_landscape(perfect, calc, a) -> dict:
    """O(2-) -> F(-) on one cluster core + one Na removed. Energy of the Na vacancy on every Na site (relaxed), then
    climbing-image NEB between the two lowest-energy sites that are nearest neighbours (<= 7 A)."""
    cell = perfect.cell.array
    base = perfect.copy()
    sym = np.array(base.get_chemical_symbols())
    o_idx = np.where(sym == "O")[0]
    i_o = int(o_idx[0])
    s2 = list(sym)
    s2[i_o] = "F"
    base.set_chemical_symbols(s2)
    na_idx = np.where(np.array(s2) == "Na")[0]
    sites = []
    for i in na_idx:
        at = base.copy()
        pos_i = at.positions[i].copy()
        del at[[int(i)]]
        e = relax_fixed_cell(at, calc)
        dF = float(np.linalg.norm(_mic(pos_i - base.positions[i_o], cell)))
        sites.append({"na_index": int(i), "E_eV": float(e), "dist_to_F_A": round(dF, 2), "pos": pos_i.tolist(), "atoms": at})
        print(f"  V_Na at site {i}: d(F)={dF:.2f} A  E={e:.4f}", flush=True)
    emin = min(x["E_eV"] for x in sites)
    land = sorted(({"na_index": x["na_index"], "dist_to_F_A": x["dist_to_F_A"],
                    "E_rel_eV": round(x["E_eV"] - emin, 3)} for x in sites), key=lambda r: r["E_rel_eV"])
    # NEB between the lowest site A and its lowest-energy neighbour B within 7 A
    by = {x["na_index"]: x for x in sites}
    A = by[land[0]["na_index"]]
    neigh = [x for x in sites if x is not A and np.linalg.norm(_mic(np.array(x["pos"]) - np.array(A["pos"]), cell)) <= 7.0]
    out = {"landscape": land}
    if neigh:
        B = min(neigh, key=lambda x: x["E_eV"])
        ini = A["atoms"].copy()                 # vacancy at A, a Na sits at B
        sym_i = np.array(ini.get_chemical_symbols())
        nas = np.where(sym_i == "Na")[0]
        j = int(min(nas, key=lambda k: np.linalg.norm(_mic(ini.positions[k] - np.array(B["pos"]), cell))))
        fin = ini.copy()
        fin.positions[j] = np.array(A["pos"])
        relax_fixed_cell(fin, calc)
        barrier, de, prof = neb_barrier(ini, fin, calc)
        out["neb_lowest_pair"] = {"hop_length_A": round(float(np.linalg.norm(_mic(np.array(B["pos"]) - np.array(A["pos"]), cell))), 2),
                                  "barrier_eV": round(float(barrier), 3), "dE_eV": round(float(de), 3),
                                  "profile_eV": [round(float(x - prof[0]), 3) for x in prof]}
        print("F-compensated hop:", out["neb_lowest_pair"], flush=True)
    return out


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("structure")
    ap.add_argument("--label", required=True)
    ap.add_argument("--model", default="mace-omat-d3")
    ap.add_argument("--min-width", type=float, default=12.0)
    ap.add_argument("--void-min", type=float, default=2.4)
    ap.add_argument("--n-hops", type=int, default=3)
    ap.add_argument("--fcomp", action="store_true", help="Na vacancy compensated by F on a core O (buried defect)")
    ap.add_argument("--skip-neutral", action="store_true", help="skip the Na+Cl-vacancy hops (bound-pair artefact)")
    a = ap.parse_args()
    from ase.io import read
    calc = make_calculator(a.model)
    base, reps = supercell(read(a.structure), a.min_width)
    out = {"label": a.label, "model": a.model, "supercell": reps, "natoms": len(base)}
    perfect = base.copy()
    e0 = relax_fixed_cell(perfect, calc)
    sym = np.array(perfect.get_chemical_symbols())
    na_idx = np.where(sym == "Na")[0]
    cell = perfect.cell.array

    # 1-2. voids and Frenkel pair
    voids = find_voids(perfect, a.void_min)
    out["n_voids"] = len(voids)
    out["void_radii_A"] = [round(float(r), 2) for _, r in voids[:12]]
    best = None
    for p, r in voids:
        d = [np.linalg.norm(_mic(perfect.positions[i] - p, cell)) for i in na_idx]
        k = int(np.argmin(d))
        if best is None or d[k] < best[0]:
            best = (d[k], na_idx[k], p, r)
    if best:
        dist, i_na, p, r = best
        fr = perfect.copy()
        orig = fr.positions[i_na].copy()
        fr.positions[i_na] = p
        ef = relax_fixed_cell(fr, calc) - e0
        back = np.linalg.norm(_mic(fr.positions[i_na] - orig, cell))
        out["frenkel"] = {"hop_length_A": round(float(dist), 2), "void_radius_A": round(float(r), 2),
                          "E_F_eV": round(float(ef), 3), "final_dist_from_origin_A": round(float(back), 2),
                          "interstitial_metastable": bool(back > 1.0)}
        print("Frenkel:", out["frenkel"], flush=True)

    # 3. neutral vacancy (remove Na + farthest Cl) and NEB hops into it
    if a.skip_neutral:
        a.n_hops = 0
    i_v = int(na_idx[0])
    cl_idx = np.where(sym == "Cl")[0]
    dcl = [np.linalg.norm(_mic(perfect.positions[c] - perfect.positions[i_v], cell)) for c in cl_idx]
    i_cl = int(cl_idx[int(np.argmax(dcl))])
    site_v = perfect.positions[i_v].copy()
    vac = perfect.copy()
    del vac[[i_v, i_cl]]
    e_vac = relax_fixed_cell(vac, calc)
    sym_v = np.array(vac.get_chemical_symbols())
    na_v = np.where(sym_v == "Na")[0]
    dists = sorted((np.linalg.norm(_mic(vac.positions[j] - site_v, cell)), j) for j in na_v)
    hops = []
    for dist, j in dists[: a.n_hops]:
        fin = vac.copy()
        fin.positions[j] = site_v
        e_fin = relax_fixed_cell(fin, calc)
        ini = vac.copy()
        barrier, de, prof = neb_barrier(ini, fin, calc)
        rec = {"hop_length_A": round(float(dist), 2), "barrier_eV": round(float(barrier), 3),
               "dE_final_minus_initial_eV": round(float(de), 3),
               "profile_eV": [round(float(x - prof[0]), 3) for x in prof]}
        hops.append(rec)
        print("vacancy hop:", rec, flush=True)
    out["vacancy_hops"] = hops
    if a.fcomp:
        out["fcomp"] = fcomp_landscape(perfect, calc, a)
    f = ROOT / "results" / f"neb_{a.label}.json"
    f.write_text(json.dumps(out, indent=2))
    print(json.dumps({k: v for k, v in out.items() if k != "vacancy_hops"}, indent=2))


if __name__ == "__main__":
    main()
