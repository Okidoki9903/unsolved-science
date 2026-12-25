"""Fiche 004 (theorist, 2026-12-01 04:45): Na2Mg2(SO4)3, NASICON-type in MP (mp-2714819, C2/c, 114 atoms, 12 Na on 24 sites).
Sites = the 12 Na of the MP structure + the 12 largest voids (radius 2.42 A, 6 O at 2.42-2.80 A: Na-like; the next voids,
2.19 A, touch occupied Na and are not sites).
1. Full relaxation (MACE-OMat-0 + D3) of the MP arrangement, then other arrangements of the 12 Na on the 24 sites (all-swap,
   5 random): spread in meV per Na.
2. NEB (climbing image, IDPP, 7 images, start paths checked: finite, moving atom >= 1.25 A from others, FIRE <= 300 steps,
   profile kept even if not converged = upper bound of that path) for 3 hops Na -> neighbouring empty site with distinct
   lengths, in the lowest arrangement.
3. Gate for the 800 K MD (queue): marker summary.json "skipped" written if the LOWEST of the three barriers > 0.40 eV
   (the MD decides percolation; deviation noted: the theorist's 'limiting hop' is ambiguous for 3 distinct hops).
Pre-registered (theorist): limiting hop > 0.50 eV -> sheet closed without MD; <= 0.35 eV -> MD at 600 and 800 K; target
needs ~0.20 eV in dynamics. Prognosis: limiting hop 0.45-0.70 eV; <= 0.35: 20 %; target 1 %.
Output: results/nasicon/{configs.json, neb.json, best.cif}. Usage: python nasicon_screen.py"""
import json, pathlib, sys
import numpy as np
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from md_conductivity import make_calculator  # noqa: E402
from sulfate_reaction import relax_full  # noqa: E402
from neb_na import relax_fixed_cell, find_voids, _mic  # noqa: E402
from ase import Atoms
from ase.io import read, write
from ase.geometry import get_distances
ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "results" / "nasicon"; OUT.mkdir(parents=True, exist_ok=True)
mp = read(ROOT / "structures" / "mp-2714819_Na2Mg2S3O12.cif")
sym = np.array(mp.get_chemical_symbols()); na = np.where(sym == "Na")[0]
voids = find_voids(mp, 1.9, spacing=0.25)[:12]
assert all(abs(r - voids[0][1]) < 0.05 for _, r in voids), "the 12 largest voids are not equivalent"
site_frac = np.vstack([mp.get_scaled_positions()[na], np.array([p for p, _ in voids]) @ np.linalg.inv(mp.cell.array)]) % 1.0
frame = mp[[i for i in range(len(mp)) if sym[i] != "Na"]]
calc = make_calculator("mace-omat-d3")
cf = OUT / "configs.json"; res = json.loads(cf.read_text()) if cf.exists() else {}
rng = np.random.default_rng(11)
arr = {"mp_order": list(range(12)), "all_swap": list(range(12, 24))}
for k in range(5):
    arr[f"rand{k}"] = sorted(rng.choice(24, 12, replace=False).tolist())
for name, occ in arr.items():
    if name in res:
        continue
    at = frame + Atoms(["Na"] * 12, scaled_positions=site_frac[occ], cell=mp.cell, pbc=True)
    D = get_distances(at.positions, cell=at.cell, pbc=True)[1]; np.fill_diagonal(D, 9)
    if D.min() < 1.3:
        res[name] = {"occupied": occ, "skipped": f"min distance {D.min():.2f} A"}; cf.write_text(json.dumps(res, indent=2)); continue
    e, at = relax_full(at, calc)
    write(OUT / f"{name}.cif", at)
    res[name] = {"occupied": occ, "E_eV": float(e), "V_A3": float(at.get_volume())}
    cf.write_text(json.dumps(res, indent=2))
    print(f"{name:10s} E = {e:.4f} eV  V = {at.get_volume():.1f} A3", flush=True)
ok = {k: v for k, v in res.items() if "E_eV" in v}
emin = min(v["E_eV"] for v in ok.values()); best = min(ok, key=lambda k: ok[k]["E_eV"])
print("relative (meV per Na): " + " ".join(f"{k}:{1000*(v['E_eV']-emin)/12:+.0f}" for k, v in sorted(ok.items(), key=lambda kv: kv[1]['E_eV'])), flush=True)
B = read(OUT / f"{best}.cif"); write(OUT / "best.cif", B); write(OUT / "Na2Mg2S3O12_best.cif", B)   # unique stem for hull.py
print(f"best: {best}", flush=True)

nf = OUT / "neb.json"
if not nf.exists():
    from ase.mep import NEB
    from ase.optimize import FIRE
    c = B.cell.array; sites = site_frac @ c
    bna = np.where(np.array(B.get_chemical_symbols()) == "Na")[0]
    occ_site = {int(np.argmin([np.linalg.norm(_mic(sites[k] - B.positions[i], c)) for k in range(24)])): int(i) for i in bna}
    empty = [k for k in range(24) if k not in occ_site]
    pairs = sorted((float(np.linalg.norm(_mic(sites[v] - sites[k], c))), k, v) for k in occ_site for v in empty)
    chosen, seen = [], []
    for dist, k, v in pairs:
        if dist > 6.0:
            break
        if all(abs(dist - s) > 0.1 for s in seen):
            chosen.append((dist, k, v)); seen.append(dist)
        if len(chosen) == 3:
            break
    init = B.copy(); init.calc = calc; relax_fixed_cell(init, calc)
    out = {"hops": []}
    for dist, k, v in chosen:
        i = occ_site[k]
        fin = init.copy(); fin.positions[i] = init.positions[i] + _mic(sites[v] - init.positions[i], c); relax_fixed_cell(fin, calc)
        ims = [init.copy()] + [init.copy() for _ in range(7)] + [fin.copy()]
        NEB(ims).interpolate("idpp", mic=True)
        dm = 99.0
        for im in ims:
            assert np.all(np.isfinite(im.positions))
            Dm = get_distances(im.positions, cell=c, pbc=True)[1]; np.fill_diagonal(Dm, 99)
            dm = min(dm, float(Dm[i].min()))
        if dm < 1.25:
            out["hops"].append({"site": k, "to": v, "d_A": round(dist, 2), "skipped": f"start path too tight ({dm:.2f} A)"}); continue
        for im in ims:
            im.calc = calc
        neb = NEB(ims, climb=True, allow_shared_calculator=True)
        conv = FIRE(neb, logfile=str(OUT / f"neb_{k}_{v}.log")).run(fmax=0.05, steps=300)
        e = np.array([im.get_potential_energy() for im in ims])
        r = {"na": i, "site": k, "to": v, "d_A": round(dist, 2), "barrier_eV": round(float(e.max() - e[0]), 3),
             "dE_eV": round(float(e[-1] - e[0]), 3), "profile_eV": [round(float(x - e[0]), 3) for x in e], "converged": bool(conv)}
        out["hops"].append(r)
        print(f"NEB site {k} -> empty {v} ({dist:.2f} A): barrier {r['barrier_eV']} eV, dE {r['dE_eV']}, converged {conv}", flush=True)
    nf.write_text(json.dumps(out, indent=2))
    bars = [h["barrier_eV"] for h in out["hops"] if "barrier_eV" in h]
    if not bars or min(bars) > 0.40:
        md = ROOT / "results" / "nasicon-800" / "mace-omat-d3"; md.mkdir(parents=True, exist_ok=True)
        (md / "summary.json").write_text(json.dumps({"skipped": "800", "reason": "lowest NEB barrier > 0.40 eV (gate)", "neb": out}, indent=2))
        print("lowest barrier > 0.40 eV -> 800 K MD skipped", flush=True)
