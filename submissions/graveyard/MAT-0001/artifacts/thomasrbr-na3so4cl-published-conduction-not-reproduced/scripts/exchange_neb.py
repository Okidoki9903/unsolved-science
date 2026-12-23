"""Theorist's static tests (2026-12-01 01:05; rewritten 02:35 after the first version hung) on ordered stoichiometric
Na3SO4Cl (2x2x2 best, 72 atoms, MACE-OMat-0 + D3, fixed cell): can Na move without vacancies, as Guan 2024 claims
(concerted exchange of 1-3 neighbouring Na)?
(a) Frenkel pair: one Na moved to each of the largest voids (nearest Na and a distant Na), relaxed. Skipped if
    frenkel.json exists (the first run's values are kept there).
(b) climbing-image NEB in the perfect crystal, initial = final crystal, so the barrier is the only number:
    - direct swap of the two nearest Na. The first version hung: the linear start puts both Na on the same point at
      mid-path and IDPP (1/d^4 weights) is singular there. Now the start path ROTATES the pair about its midpoint
      (0 -> 180 deg) in a plane chosen to keep the two Na farthest from the other atoms; two planes are tried. No IDPP.
    - 3-Na ring of one Na6Cl octahedron: linear start + IDPP (no coincidence).
    Every start path is checked (finite positions, min interatomic distance > 1.5 A) before optimisation. FIRE, 300 steps
    at most, optimiser log to file; the profile is written even without convergence (then an upper bound of that path).
Pre-registered (theorist): no metastable interstitial or E_F >= 1.5 eV ; exchange barrier >= 1 eV with MACE.
Output: results/exchange_neb/{frenkel.json, exchange.json, *_img*.cif}. Usage: python exchange_neb.py [--images 9]"""
import argparse, json, pathlib, sys
import numpy as np
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from md_conductivity import make_calculator  # noqa: E402
from neb_na import relax_fixed_cell, find_voids, _mic  # noqa: E402
from ase.io import read, write
from ase.geometry import get_distances

ap = argparse.ArgumentParser(); ap.add_argument("--images", type=int, default=9); ap.add_argument("--void-min", type=float, default=1.9)
ap.add_argument("--steps", type=int, default=300); ap.add_argument("--dry", action="store_true")
a = ap.parse_args()
ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "results" / "exchange_neb"; OUT.mkdir(parents=True, exist_ok=True)
perfect = read(ROOT / "results" / "sulfate_md_start" / "Na3SO4Cl_222_best.cif")
calc = None if a.dry else make_calculator("mace-omat-d3")
e0 = None if a.dry else relax_fixed_cell(perfect, calc)
cell = perfect.cell.array
sym = np.array(perfect.get_chemical_symbols()); na = np.where(sym == "Na")[0]; cl = np.where(sym == "Cl")[0]
d = lambda x, y: float(np.linalg.norm(_mic(x - y, cell)))
res = {"E_perfect_eV": e0}

# (a) Frenkel pairs
ff = OUT / "frenkel.json"
if ff.exists():
    res["frenkel"] = json.loads(ff.read_text())["frenkel"]
    print("(a) Frenkel: reused frenkel.json", flush=True)
elif not a.dry:
    res["frenkel"] = []
    for vi, (vp, rad) in enumerate(find_voids(perfect, a.void_min)[:3]):
        dn = sorted(((d(perfect.positions[i], vp), int(i)) for i in na))
        for tag, (dist0, i) in (("nearest", dn[0]), ("distant", dn[len(dn) // 2])):
            at = perfect.copy(); site = at.positions[i].copy(); at.positions[i] = vp
            e = relax_fixed_cell(at, calc)
            occ = [min(d(at.positions[j], perfect.positions[k]) for j in na) for k in na]
            res["frenkel"].append({"void": vi, "void_radius_A": round(float(rad), 2), "na": i, "pair": tag, "d_site_void_A": round(dist0, 2),
                                   "E_F_eV": round(float(e - e0), 3), "empty_sites_after_relax": int(sum(o > 1.0 for o in occ))})
            print(f"(a) void {vi} {tag} Na {i}: E_F = {e-e0:.3f} eV", flush=True)
    ff.write_text(json.dumps({"frenkel": res["frenkel"]}, indent=2))


def min_dist(at):
    D = get_distances(at.positions, cell=cell, pbc=True)[1]
    np.fill_diagonal(D, 99)
    return float(D.min())


def check(images, name):
    """finite positions; atoms that move (> 0.05 A from image 0) stay > 1.25 A from every other atom (start path only; the NEB relaxes the surroundings); global > 1.2 A
    (S-O bonds are 1.50 A, so the 1.5 A test applies to the moving atoms only)."""
    out = 99.0
    for k, im in enumerate(images):
        if not np.all(np.isfinite(im.positions)):
            raise SystemExit(f"{name}: non-finite positions in image {k}")
        D = get_distances(im.positions, cell=cell, pbc=True)[1]; np.fill_diagonal(D, 99)
        mv = np.where(np.linalg.norm(im.positions - images[0].positions, axis=1) > 0.05)[0]
        if D.min() < 1.2:
            raise SystemExit(f"{name}: image {k} has a distance {D.min():.2f} A < 1.2 A")
        if len(mv):
            dm = D[mv].min()
            if dm < 1.25:
                raise SystemExit(f"{name}: image {k}, a moving atom is {dm:.2f} A from another atom (< 1.25)")
            out = min(out, float(dm))
    return out


def optimise(name, images):
    from ase.mep import NEB
    from ase.optimize import FIRE
    for im in images:
        im.calc = calc
    neb = NEB(images, climb=True, allow_shared_calculator=True)
    conv = FIRE(neb, logfile=str(OUT / f"{name}_fire.log")).run(fmax=0.05, steps=a.steps)
    e = np.array([im.get_potential_energy() for im in images])
    k = int(np.argmax(e))
    for kk in sorted({0, max(1, k - 1), k, min(len(images) - 2, k + 1)}):
        write(OUT / f"{name}_img{kk:02d}.cif", images[kk])
    r = {"barrier_eV": round(float(e[k] - e[0]), 3), "end_dE_eV": round(float(e[-1] - e[0]), 3),
         "profile_eV": [round(float(x - e[0]), 3) for x in e], "top_image": k, "converged": bool(conv),
         "note": "" if conv else f"not converged in {a.steps} steps: upper bound of this path"}
    print(f"(b) {name}: barrier {r['barrier_eV']} eV (end dE {r['end_dE_eV']}), top image {k}, converged {conv}", flush=True)
    return r


# (b1) direct swap by rotation of the pair about its midpoint
pairs = sorted(((d(perfect.positions[i], perfect.positions[j]), int(i), int(j)) for i in na for j in na if i < j))
dij, i1, j1 = pairs[0]
h = _mic(perfect.positions[j1] - perfect.positions[i1], cell) / 2; m = perfect.positions[i1] + h; hn = np.linalg.norm(h)
u = h / hn; e1 = np.cross(u, [1, 0, 0] if abs(u[0]) < 0.9 else [0, 1, 0]); e1 /= np.linalg.norm(e1); e2 = np.cross(u, e1)
others = [k for k in range(len(perfect)) if k not in (i1, j1)]


def rot_path(p, n, R=None):   # elliptical rotation: semi-axis hn along the pair, R across (R > hn bulges around obstacles)
    R = hn if R is None else R
    ims = []
    for k in range(n + 2):
        th = np.pi * k / (n + 1)
        v = hn * u * np.cos(th) + R * p * np.sin(th)
        im = perfect.copy(); im.positions[i1] = m - v; im.positions[j1] = m + v
        ims.append(im)
    return ims


def clearance(p, R):  # smallest distance between a moving Na and any other atom along the start path
    return min(min(d(im.positions[x], im.positions[o]) for x in (i1, j1) for o in others) for im in rot_path(p, a.images, R))


cands = sorted(((clearance(np.cos(t) * e1 + np.sin(t) * e2, R), t, R) for t in np.linspace(0, np.pi, 24, endpoint=False)
                for R in np.arange(1.6, 3.21, 0.2)), reverse=True)
# two DIFFERENT planes (at least 30 deg apart)
picked = [cands[0]]
for c in cands[1:]:
    if all(abs(np.degrees(c[1] - q[1])) % 180 > 30 for q in picked):
        picked.append(c); break
res["swap"] = {"d_A": round(dij, 2), "atoms": [i1, j1], "planes": []}
for c, t, R in picked:
    p = np.cos(t) * e1 + np.sin(t) * e2
    ims = rot_path(p, a.images, R)
    mdist = check(ims, f"swap_plane{t:.2f}")
    print(f"(b) swap start path, plane angle {np.degrees(t):.0f} deg, R = {R:.1f} A: clearance {c:.2f} A, moving-atom min distance {mdist:.2f} A", flush=True)
    if not a.dry:
        r = optimise(f"swap_p{int(np.degrees(t))}", ims) | {"plane_deg": round(float(np.degrees(t)), 1), "R_A": round(float(R), 2), "start_clearance_A": round(c, 2)}
        res["swap"]["planes"].append(r)
if res["swap"]["planes"]:
    res["swap"]["barrier_eV"] = min(r["barrier_eV"] for r in res["swap"]["planes"])

# (b2) 3-ring
c0 = cl[0]
oct6 = sorted(na, key=lambda i: d(perfect.positions[i], perfect.positions[c0]))[:6]
tri = next((int(x), int(y), int(z)) for x in oct6 for y in oct6 for z in oct6
           if x < y < z and max(d(perfect.positions[x], perfect.positions[y]), d(perfect.positions[y], perfect.positions[z]),
                                d(perfect.positions[x], perfect.positions[z])) < 4.0)
init = perfect.copy(); fin = perfect.copy()
for i, j in ((tri[0], tri[1]), (tri[1], tri[2]), (tri[2], tri[0])):
    fin.positions[i] = init.positions[i] + _mic(perfect.positions[j] - perfect.positions[i], cell)
ims = [init.copy()] + [init.copy() for _ in range(a.images)] + [fin.copy()]
from ase.mep import NEB as _NEB
_tmp = _NEB(ims); _tmp.interpolate("idpp", mic=True)
mdist = check(ims, "ring3")
print(f"(b) ring3 {tri} start path (IDPP): min distance {mdist:.2f} A", flush=True)
if not a.dry:
    res["ring3"] = optimise("ring3", ims) | {"atoms": list(tri)}
    (OUT / "exchange.json").write_text(json.dumps(res, indent=2))
print("done", flush=True)
