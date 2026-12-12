"""Vacancy MD analysis (Mg_Na + V_Na in Na3SO4Cl), theorist's pre-registered measures (2026-12-01 00:50):
1. number of vacancy hops in the run, number of distinct sites visited, fraction of back-and-forth hops (return to the
   site occupied just before);
2. vacancy-Mg distance vs time;
3. coupling: fraction of vacancy hops preceded (window [t-1 ps, t]) by a reorientation of one of the 4 sulfates nearest
   to the departure site or to the arrival site, vs the same fraction at random times (same sulfate sets). Reorientation
   in a window = some S-O direction (0.5-ps mean, same O atom) turns by > 60 deg between the window's start and end.
Sites = Na positions of the perfect cell (--sites). The vacant site at each frame = the site neither occupied by a Na
(1-ps running mean, within 1.2 A, else kept) nor by Mg.
Usage: python vacancy_md_analysis.py partial.npz start.cif --sites perfect.cif [--min-width 10] [--seed 0]"""
import argparse, pathlib, sys
import numpy as np
from ase.io import read
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from md_conductivity import supercell  # noqa: E402

ap = argparse.ArgumentParser()
ap.add_argument("npz"); ap.add_argument("cif"); ap.add_argument("--sites", required=True)
ap.add_argument("--min-width", type=float, default=10.0); ap.add_argument("--dt-ps", type=float, default=0.1)
ap.add_argument("--seed", type=int, default=0)
a = ap.parse_args()
p = np.load(a.npz); t = p["traj"].astype(float); sym = np.array(p["symbols"]); dt = a.dt_ps
cell = supercell(read(a.cif), a.min_width)[0].cell.array; inv = np.linalg.inv(cell)
ps_ = supercell(read(a.sites), a.min_width)[0]
sites = ps_.positions[np.array(ps_.get_chemical_symbols()) == "Na"]; Ns = len(sites)
nf = t.shape[0]


def mic(v):
    f = v @ inv
    f -= np.round(f)
    return f @ cell


def runmean(x, w):
    c = np.cumsum(np.concatenate([np.zeros((1,) + x.shape[1:]), x]), 0)
    return (c[w:] - c[:-w]) / w


w1 = int(round(1 / dt))
na = np.where(sym == "Na")[0]; mg = np.where(sym == "Mg")[0]
xm = runmean(t[:, na], w1); mgm = runmean(t[:, mg], w1)[:, 0]
nfm = xm.shape[0]
dist = lambda X, Y: np.linalg.norm(mic((X[:, None, :] - Y[None]).reshape(-1, 3)).reshape(len(X), len(Y), 3), axis=-1)
mg_site = int(dist(t[0, mg], sites)[0].argmin())
cur = dist(t[0, na], sites).argmin(1)
vac = np.empty(nfm, int); n_vac = np.empty(nfm, int)
for k in range(nfm):
    d = dist(xm[k], sites); near = d.argmin(1); ok = d[np.arange(len(na)), near] < 1.2
    cur = np.where(ok, near, cur)
    empty = sorted(set(range(Ns)) - set(cur.tolist()) - {mg_site})
    n_vac[k] = len(empty)
    vac[k] = empty[0] if len(empty) == 1 else (vac[k - 1] if k else (empty[0] if empty else -1))
print(f"{nf} frames = {nf*dt:.0f} ps ; {len(na)} Na, Mg on site {mg_site}, {Ns} sites ; frames with exactly one empty site: "
      f"{100*np.mean(n_vac == 1):.0f} %")
ch = np.where(np.diff(vac) != 0)[0] + 1
hops = [(int(k), int(vac[k - 1]), int(vac[k])) for k in ch]
visited = sorted(set(vac.tolist()))
back = sum(1 for i in range(1, len(hops)) if hops[i][2] == hops[i - 1][1])
print(f"[1] vacancy hops: {len(hops)} ; distinct sites visited: {len(visited)} {visited} ; back-and-forth: "
      f"{back}/{max(len(hops)-1, 0)}")
from ase.data import atomic_masses, atomic_numbers
an = np.isin(sym, ["Cl", "S", "O"]); m = np.array([atomic_masses[atomic_numbers[x]] for x in sym[an]])
com = (t[:, an] * m[None, :, None]).sum(1) / m.sum(); r = t[:, na] - com[:, None, :]
dR = r[-w1:].mean(0) - r[:w1].mean(0)
print(f"[1b] end-to-end (1-ps means, vs anion COM): tracer MSD {(dR**2).sum(-1).mean():.2f} A2 ; collective |sum dr|^2/N "
      f"{(dR.sum(0)**2).sum()/len(na):.2f} A2")
dvm = np.linalg.norm(mic(sites[vac] - mgm), axis=1)
step = int(round(5 / dt))
print("[2] vacancy-Mg distance (A) every 5 ps: " + " ".join(f"{k*dt:.0f}:{dvm[k]:.1f}" for k in range(0, nfm, step)))
# [3] coupling
S = np.where(sym == "S")[0]; O = np.where(sym == "O")[0]
pairs = []
for s in S:
    dd = np.linalg.norm(mic(t[0, O] - t[0, s]), axis=1)
    pairs += [(s, o) for o in O[np.argsort(dd)[:4]]]
P = np.array(pairs)
u = mic((t[:, P[:, 1]] - t[:, P[:, 0]]).reshape(-1, 3)).reshape(nf, len(P), 3)
wh = max(1, int(round(0.5 / dt)))
um = runmean(u, wh); um /= np.linalg.norm(um, axis=-1, keepdims=True)       # 0.5-ps means, index k ~ time (k+wh/2)*dt
near_s = lambda site: list(np.argsort(np.linalg.norm(mic(t[0, S] - sites[site]), axis=1))[:4])
lag = int(round(1 / dt))


def reoriented(k, sset):
    k0, k1 = k - lag, k
    if k0 < 0 or k1 >= um.shape[0]:
        return None
    c = np.einsum("ij,ij->i", um[k0], um[k1]).reshape(len(S), 4)
    return bool((c[sset] < 0.5).any())


ev = [reoriented(k, sorted(set(near_s(a0) + near_s(b0)))) for (k, a0, b0) in hops]
ev = [e for e in ev if e is not None]
rng = np.random.default_rng(a.seed); base = []
for (k, a0, b0) in hops:
    sset = sorted(set(near_s(a0) + near_s(b0)))
    for kr in rng.integers(lag, um.shape[0], 50):
        r = reoriented(int(kr), sset)
        if r is not None:
            base.append(r)
f_hop = np.mean(ev) if ev else float("nan"); f_rand = np.mean(base) if base else float("nan")
print(f"[3] hops preceded (<= 1 ps) by a neighbouring sulfate reorientation: {sum(ev)}/{len(ev)} = {f_hop:.2f} ; "
      f"random times, same sulfates: {f_rand:.2f} ; ratio = {f_hop/f_rand if f_rand else float('nan'):.2f}")
