"""Build Na_{2n-m}[Al4O2Cl10]_{n-m}[Al4OFCl10]_m: exactly one F on m chosen [Al4O2Cl10] clusters, m Na removed.

Cluster ordering matters (percolation of the fluorinated clusters' adjacent-site shells), so the m clusters are chosen
explicitly: among all C(n, m) choices, 'spread' maximises and 'clumped' minimises the sum of 1/r between the chosen
cluster centroids. Na vacancies: --samples random removal sets drawn from Na adjacent to fluorinated clusters,
single-point energies, the --keep lowest relaxed (fixed cell), lowest kept.
Usage: python build_mixed_clusters.py structures/relaxed_mace-omat-d3_NaAl2OCl5.cif --m-frac 0.5 --order spread \
          --out candidates/cr_Na3Al8O3FCl20_spread.cif
"""
from __future__ import annotations

import argparse
import itertools
import json
import pathlib
import sys

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from md_conductivity import make_calculator, supercell  # noqa: E402
from neb_na import _mic, relax_fixed_cell  # noqa: E402


def clusters(at):
    from ase.neighborlist import neighbor_list
    sym = np.array(at.get_chemical_symbols())
    i, j, d = neighbor_list("ijd", at, 2.4)
    al = set(np.where(sym == "Al")[0])
    nb = {a: [b for b, r in zip(j[i == a], d[i == a]) if r < 2.2] for a in range(len(at))}
    seen, out = set(), []
    for a in sorted(al):
        if a in seen:
            continue
        core, stack = {a}, [a]
        while stack:
            x = stack.pop()
            for o in nb[x]:
                if sym[o] in ("O", "F"):
                    for y in nb[o]:
                        if sym[y] == "Al" and y not in core:
                            core.add(y)
                            stack.append(y)
        seen |= core
        oxy = sorted({o for x in core for o in nb[x] if sym[o] == "O"})
        cl = sorted({c for x in core for c, r in zip(j[i == x], d[i == x]) if sym[c] == "Cl" and r < 2.4})
        out.append({"Al": sorted(core), "O": oxy, "Cl": cl})
    return out


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("structure")
    ap.add_argument("--m-frac", type=float, default=0.5)
    ap.add_argument("--order", choices=["spread", "clumped"], default="spread")
    ap.add_argument("--min-width", type=float, default=12.0)
    ap.add_argument("--samples", type=int, default=16)
    ap.add_argument("--keep", type=int, default=3)
    ap.add_argument("--model", default="mace-omat-d3")
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    from ase.io import read, write
    at, reps = supercell(read(a.structure), a.min_width)
    cell = at.cell.array
    cl = clusters(at)
    n = len(cl)
    m = int(round(a.m_frac * n))
    # cluster centroids with minimum-image unwrapping (a cluster straddling the cell boundary otherwise gets a
    # meaningless centroid; first version produced 1/r sums of ~1.5e4)
    cent = []
    for c in cl:
        ref = at.positions[c["Al"][0]]
        cent.append(ref + np.mean([_mic(at.positions[x] - ref, cell) for x in c["Al"]], axis=0))
    dmin = min(np.linalg.norm(_mic(cent[p] - cent[q], cell)) for p, q in itertools.combinations(range(len(cent)), 2))
    print(f"{len(cl)} clusters, closest centroid pair {dmin:.2f} A", flush=True)
    if dmin < 3.0:
        raise SystemExit("cluster centroids too close: cluster detection failed")

    def score(sel):
        return sum(1.0 / np.linalg.norm(_mic(cent[p] - cent[q], cell)) for p, q in itertools.combinations(sel, 2))
    choices = sorted(itertools.combinations(range(n), m), key=score)
    sel = choices[0] if a.order == "spread" else choices[-1]
    sym = at.get_chemical_symbols()
    f_sites = []
    for k in sel:
        o = cl[k]["O"][0]
        sym[o] = "F"
        f_sites.append(o)
    at.set_chemical_symbols(sym)
    # Na adjacent to fluorinated clusters (has a Cl of such a cluster within 3.1 A)
    fcl = {c for k in sel for c in cl[k]["Cl"]}
    na = [q for q, s in enumerate(sym) if s == "Na"]
    adj = [q for q in na if any(np.linalg.norm(_mic(at.positions[q] - at.positions[c], cell)) < 3.1 for c in fcl)]
    calc = make_calculator(a.model)
    rng = np.random.default_rng(a.seed)
    cands = []
    for s in range(a.samples):
        rem = sorted(rng.choice(adj, m, replace=False).tolist())
        t = at.copy()
        del t[rem]
        t.calc = calc
        cands.append((t.get_potential_energy(), rem, t))
        print(f"sample {s}: removed {rem}  E_sp={cands[-1][0]:.3f}", flush=True)
    cands.sort(key=lambda c: c[0])
    best = None
    for e0, rem, t in cands[: a.keep]:
        e = relax_fixed_cell(t, calc)
        print(f"relaxed {rem}: {e:.3f} eV", flush=True)
        if best is None or e < best[0]:
            best = (e, rem, t.copy())
    e, rem, t = best
    out = pathlib.Path(a.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    write(out, t)
    meta = {"source": a.structure, "supercell": reps, "n_clusters": n, "m_fluorinated": m, "order": a.order,
            "fluorinated_clusters": list(sel), "order_score_1_over_r": round(score(sel), 4),
            "removed_Na": rem, "E_eV": e, "formula": t.get_chemical_formula(), "model": a.model,
            "n_adjacent_Na_sites": len(adj)}
    out.with_suffix(".json").write_text(json.dumps(meta, indent=2))
    print(json.dumps(meta, indent=2))


if __name__ == "__main__":
    main()
