"""Na4Ca4Al7F33 (COD 1000418, Im-3m, a = 10.781 A; theorist's test 2026-12-01 01:25). The single Na site (12 positions,
8 Na) and the central AlF6 octahedra (12 F on 48 positions) are disordered. Builds ordered approximants (96 atoms) and
relaxes them fully (positions + cell) with MACE-OMat-0 + D3:
  - Na: the explorer's choice (empty sites 8-11), vacancies maximally spread, vacancies clustered, 5 random choices;
  - central F: the explorer's choice, plus two other orientations of the octahedra (from the 48 cubic operations).
Reading (pre-registered): several Na arrangements within 50 meV per Na of each other -> real disorder; one clearly
lowest -> ordered vacancies (frozen).
Output: results/na4ca/{configs.json, <name>.cif, best.cif}. Usage: python na4ca_configs.py"""
import itertools, json, pathlib, sys
import numpy as np
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from md_conductivity import make_calculator  # noqa: E402
from sulfate_reaction import relax_full  # noqa: E402
from ase import Atoms
from ase.io import read, write

ROOT = pathlib.Path(__file__).resolve().parent.parent
COD = ROOT / "explorateur" / "structures" / "cod"
OUT = ROOT / "results" / "na4ca"; OUT.mkdir(parents=True, exist_ok=True)
A = read(COD / "1000418_Na4Ca4Al7F33.cif"); T = read(COD / "1000418_tous_sites.cif")
cell = A.cell.array; inv = np.linalg.inv(cell)
mic = lambda v: (lambda q: (q - np.round(q)) @ cell)(v @ inv)
s = np.array(A.get_chemical_symbols())
frame = A[[i for i in range(len(A)) if s[i] != "Na"]]                 # 88 atoms: Ca8 Al14 F66
sites = T.positions[np.array(T.get_chemical_symbols()) == "Na"]        # 12 Na positions
D = np.array([[np.linalg.norm(mic(sites[i] - sites[j])) for j in range(12)] for i in range(12)])

# --- Na arrangements (choice of the 4 empty sites)
quads = list(itertools.combinations(range(12), 4))
score = lambda q: min(D[i, j] for i, j in itertools.combinations(q, 2))
na_choices = {"na_explorer": (8, 9, 10, 11), "na_spread": max(quads, key=score), "na_cluster": min(quads, key=lambda q: sum(D[i, j] for i, j in itertools.combinations(q, 2)))}
rng = np.random.default_rng(7)
for k in range(5):
    na_choices[f"na_rand{k}"] = tuple(sorted(rng.choice(12, 4, replace=False).tolist()))

# --- central octahedra orientations: the 6 F around Al at (0,0,0) and (1/2,1/2,1/2)
al = np.where(np.array(frame.get_chemical_symbols()) == "Al")[0]
centres = [i for i in al if np.allclose(frame.get_scaled_positions()[i] % 1, 0, atol=1e-3) or
           np.allclose(frame.get_scaled_positions()[i] % 1, 0.5, atol=1e-3)]
fs = np.where(np.array(frame.get_chemical_symbols()) == "F")[0]
oct_f = {c: fs[np.argsort(np.linalg.norm([mic(frame.positions[f] - frame.positions[c]) for f in fs], axis=1))[:6]] for c in centres}
ops = [np.diag(sg) @ np.eye(3)[list(p)] for p in itertools.permutations(range(3)) for sg in itertools.product((1, -1), repeat=3)]


def orientations(c):
    V = np.array([mic(frame.positions[f] - frame.positions[c]) for f in oct_f[c]])
    seen = []
    for R in ops:
        W = np.round(V @ R.T, 2)
        key = sorted(map(tuple, W))
        if key not in seen:
            seen.append(key)
    return [np.array(k) for k in seen]


ori = {c: orientations(c) for c in centres}
print("central Al:", centres, "distinct octahedron orientations:", {int(c): len(v) for c, v in ori.items()}, flush=True)


def with_f(fr, choice):  # choice: dict centre -> orientation index (0 = explorer's)
    at = fr.copy()
    for c, k in choice.items():
        V = ori[c][k]
        cur = np.array([mic(at.positions[f] - at.positions[c]) for f in oct_f[c]])
        if k == 0:
            continue
        for f, v in zip(oct_f[c], V):
            at.positions[f] = at.positions[c] + v
    return at


def with_na(fr, empty):
    keep = [i for i in range(12) if i not in empty]
    return fr + Atoms(["Na"] * len(keep), positions=sites[keep], cell=cell, pbc=True)


c0, c1 = centres[0], centres[1]
n1 = len(ori[c1])
f_choices = {"f_explorer": {c0: 0, c1: 0}, "f_alt1": {c0: 0, c1: 1 % n1}, "f_alt2": {c0: 1 % len(ori[c0]), c1: 2 % n1}}
jobs = [(n, q, "f_explorer") for n, q in na_choices.items()] + [("na_explorer", na_choices["na_explorer"], f) for f in ("f_alt1", "f_alt2")]
if "--dry" in sys.argv:
    from ase.geometry import get_distances
    for nname, empty, fname in jobs:
        at = with_na(with_f(frame, f_choices[fname]), empty)
        d = get_distances(at.positions, cell=cell, pbc=True)[1]; np.fill_diagonal(d, 9)
        print(f"{nname}__{fname}: {at.get_chemical_formula()} empty {empty} min dist {d.min():.2f} A")
    sys.exit(0)
calc = make_calculator("mace-omat-d3")
res = {}
cfg_file = OUT / "configs.json"
if cfg_file.exists():
    res = json.loads(cfg_file.read_text())
for nname, empty, fname in jobs:
    name = f"{nname}__{fname}"
    if name in res:
        continue
    at = with_na(with_f(frame, f_choices[fname]), empty)
    e, at = relax_full(at, calc)
    write(OUT / f"{name}.cif", at)
    res[name] = {"empty_sites": list(map(int, empty)), "E_eV": float(e), "E_per_Na_eV": float(e) / 8,
                 "V_A3": float(at.get_volume()), "a_A": float(at.get_volume() ** (1 / 3))}
    cfg_file.write_text(json.dumps(res, indent=2))
    print(f"{name:30s} empty {empty}  E = {e:.4f} eV  V = {at.get_volume():.1f} A3", flush=True)
emin = min(v["E_eV"] for v in res.values())
best = min(res, key=lambda k: res[k]["E_eV"])
write(OUT / "best.cif", read(OUT / f"{best}.cif"))
print("relative energies (meV per Na): " + " ".join(f"{k}:{1000*(v['E_eV']-emin)/8:+.0f}" for k, v in sorted(res.items(), key=lambda kv: kv[1]['E_eV'])), flush=True)
print(f"best: {best}", flush=True)

# --- (theorist, 01:35) vacancy-hop NEB on the lowest arrangement BEFORE the MD. Pre-registered: barrier > 0.5 eV for both
# hops -> sheet closed without MD (a marker summary.json makes the queue skip the MD); <= 0.3 eV -> MD; in between -> MD.
neb_file = OUT / "neb.json"
if not neb_file.exists():
    from neb_na import relax_fixed_cell, neb_barrier
    B = read(OUT / "best.cif"); Bc = B.cell.array; Binv = np.linalg.inv(Bc)
    micB = lambda v: (lambda q: (q - np.round(q)) @ Bc)(v @ Binv)
    sitesB = (T.get_scaled_positions()[np.array(T.get_chemical_symbols()) == "Na"]) @ Bc      # sites in the relaxed cell
    bna = np.where(np.array(B.get_chemical_symbols()) == "Na")[0]
    occ = {int(np.argmin([np.linalg.norm(micB(sitesB[k] - B.positions[i])) for k in range(12)])): int(i) for i in bna}
    empty = [k for k in range(12) if k not in occ]
    hops = []
    for v in empty:                                      # one hop per vacancy, at most two vacancies
        nb = [(np.linalg.norm(micB(sitesB[k] - sitesB[v])), k) for k in occ]
        dmin, k = min(nb)
        hops.append((occ[k], v, k, float(dmin)))
        if len(hops) == 2:
            break
    out = {"hops": []}
    for i, v, k, dist in hops:
        init = B.copy(); init.calc = calc; relax_fixed_cell(init, calc)
        fin = init.copy(); fin.positions[i] = init.positions[i] + micB(sitesB[v] - init.positions[i])
        relax_fixed_cell(fin, calc)
        bar, dE, prof = neb_barrier(init, fin, calc, n_images=7)
        r = {"na": int(i), "from_site": int(k), "to_vacancy": int(v), "d_A": round(dist, 2), "barrier_eV": round(float(bar), 3),
             "dE_eV": round(float(dE), 3), "profile_eV": [round(float(x - prof[0]), 3) for x in prof]}
        out["hops"].append(r)
        print(f"NEB Na {i} site {k} -> vacancy {v} ({dist:.2f} A): barrier {bar:.3f} eV, dE {dE:.3f} eV", flush=True)
    neb_file.write_text(json.dumps(out, indent=2))
    if all(h["barrier_eV"] > 0.5 for h in out["hops"]):
        md = ROOT / "results" / "na4ca-best" / "mace-omat-d3"; md.mkdir(parents=True, exist_ok=True)
        (md / "summary.json").write_text(json.dumps({"skipped": "600", "reason": "both vacancy-hop NEB barriers > 0.5 eV "
                                                     "(pre-registered criterion)", "neb": out}, indent=2))
        print("both barriers > 0.5 eV -> MD skipped (pre-registered)", flush=True)
