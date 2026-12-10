"""Analysis of an MD checkpoint of a sulfate antiperovskite Na3SO4X against the pre-registered criteria (notes.md, 30/11):
A integrity (MSD Cl, S), B Na hops (site-to-site, on 1-ps running means), C SO4 reorientation C1/C2, D rotation-hop
coupling ratio R, F tracer vs collective diffusion (Haven ratio) and exchange fraction.
Usage: python sulfate_md_analysis.py partial.npz start.cif [--dt-ps 0.1] [--out results/.../analysis.json]"""
import argparse
import json
import numpy as np
from ase.io import read
from ase.data import atomic_masses, atomic_numbers

ap = argparse.ArgumentParser()
ap.add_argument("npz"); ap.add_argument("cif"); ap.add_argument("--dt-ps", type=float, default=0.1)
ap.add_argument("--hop", type=float, default=1.9); ap.add_argument("--out")
ap.add_argument("--min-width", type=float, default=10.0, help="same value as the MD run (rebuilds its supercell)")
ap.add_argument("--sites", help="CIF of the perfect cell whose Na positions define the sites (vacancy runs)")
a = ap.parse_args()
import sys, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from md_conductivity import supercell  # noqa: E402
p = np.load(a.npz); t = p["traj"]; sym = np.array(p["symbols"])
sc, reps = supercell(read(a.cif), a.min_width); cell = sc.cell.array
assert len(sc) == len(sym) and list(sc.get_chemical_symbols()) == list(sym), "MD cell mismatch: check --min-width"
print(f"MD cell = cif x {reps}")
inv = np.linalg.inv(cell); dt = a.dt_ps
nf = t.shape[0]; w = max(1, int(round(1 / dt))); out = {"frames": int(nf), "ps": nf * dt}
print(f"{nf} frames = {nf*dt:.0f} ps, {len(sym)} atoms")


def mic(v):
    f = v @ inv
    f -= np.round(f)
    return f @ cell


def runmean(x):  # x (nf, n, 3) -> (nf-w+1, n, 3)
    c = np.cumsum(np.concatenate([np.zeros((1,) + x.shape[1:]), x]), 0)
    return (c[w:] - c[:-w]) / w


# ---- A: per-species MSD and 1-ps-mean displacements
for el in [e for e in ("Na", "Cl", "F", "S", "O") if (sym == e).any()]:
    x = t[:, sym == el]
    d = np.linalg.norm(x - x[0], axis=-1)
    ds = np.linalg.norm(runmean(x) - runmean(x)[0], axis=-1)
    out[f"MSD_{el}"] = float(np.mean(d[-w:] ** 2))
    print(f"[A] {el:2s} n={x.shape[1]:3d}  MSD(last 1 ps)={out[f'MSD_{el}']:6.2f} A2  max raw {d.max():.2f} A  "
          f"max 1-ps-mean {ds.max():.2f} A  ions with 1-ps-mean > {a.hop} A: {int((ds.max(0) > a.hop).sum())}")

# ---- B: site-to-site Na hops. Sites = Na positions in frame 0 (stoichiometric: every site occupied).
na = np.where(sym == "Na")[0]; N = len(na)
if a.sites:
    ps = supercell(read(a.sites), a.min_width)[0]
    sites = ps.positions[np.array(ps.get_chemical_symbols()) == "Na"]
else:
    sites = t[0, na]
Ns = len(sites)
xm = runmean(t[:, na]); nfm = xm.shape[0]
assign = np.empty((nfm, N), int)
d0 = np.linalg.norm(mic((t[0, na][:, None, :] - sites[None]).reshape(-1, 3)).reshape(N, Ns, 3), axis=-1)
cur = d0.argmin(1)
print(f"[B] {N} Na on {Ns} sites; start: max distance to nearest site {d0.min(1).max():.2f} A")
for k in range(nfm):
    d = np.linalg.norm(mic((xm[k][:, None, :] - sites[None]).reshape(-1, 3)).reshape(N, Ns, 3), axis=-1)
    near = d.argmin(1); dn = d[np.arange(N), near]
    ok = dn < 1.2                               # inside a site basin; otherwise in transit -> keep previous site
    cur = np.where(ok, near, cur)
    assign[k] = cur
hops = []                                       # (ion, frame, from_site, to_site)
for i in range(N):
    ch = np.where(np.diff(assign[:, i]) != 0)[0]
    for k in ch:
        hops.append((i, k + 1, assign[k, i], assign[k + 1, i]))
disp = np.linalg.norm(xm[-1] - xm[0], axis=-1)
sq = (t[-1, na] - t[0, na]); sq = (sq ** 2).sum(1)
top2 = np.sort(sq)[-2:].sum() / sq.sum() if sq.sum() > 0 else float("nan")
out.update({"n_hops": len(hops), "ions_hopping": int(len({h[0] for h in hops})), "top2_MSD_share": float(top2)})
print(f"[B] Na site-to-site hops: {len(hops)} by {out['ions_hopping']} of {N} ions; top-2 ions carry {100*top2:.0f} % "
      f"of the final MSD; ions with net 1-ps-mean displacement > {a.hop} A: {int((disp > a.hop).sum())}")

# ---- F: exchanges and Haven ratio
win = int(round(2 / dt))
leave = {}                                      # site -> list of (frame, ion) departures
for (i, k, s0, s1) in hops:
    leave.setdefault(s0, []).append((k, i))
n_exch = n_swap = 0
for (i, k, s0, s1) in hops:
    ev = [(k2, j) for (k2, j) in leave.get(s1, []) if j != i and abs(k2 - k) <= win]
    if ev:
        n_exch += 1
        if any(any(h[0] == j and h[2] == s1 and h[3] == s0 and abs(h[1] - k) <= win for h in hops) for (_, j) in ev):
            n_swap += 1
out.update({"exchange_fraction": n_exch / len(hops) if hops else None, "direct_swaps": n_swap})
print(f"[F] hops arriving on a site vacated by another Na within 2 ps: {n_exch}/{len(hops)} ; direct A<->B swaps: {n_swap}")
an = np.isin(sym, ["Cl", "F", "S", "O"])
m = np.array([atomic_masses[atomic_numbers[s]] for s in sym[an]])
com = (t[:, an] * m[None, :, None]).sum(1) / m.sum()
r = t[:, na] - com[:, None, :]                   # Na relative to the anion centre of mass
dR = (r[-w:].mean(0) - r[:w].mean(0))                 # 1-ps means at both ends, Na relative to anion centre of mass
out["collective_end_A2"] = float((dR.sum(0) ** 2).sum() / N); out["tracer_end_A2"] = float((dR ** 2).sum(-1).mean())
print(f"[F] end-to-end (1-ps means): tracer MSD {out['tracer_end_A2']:.2f} A2 ; collective |sum dr|^2/N "
      f"{out['collective_end_A2']:.2f} A2")
lags = [int(round(L / dt)) for L in (5, 10, 20) if L / dt < nf / 2]
if len(hops) < 5:
    print(f"[F] only {len(hops)} Na hops: MSD/6t below is the vibrational plateau, NOT diffusion; D and H not reported")
    lags = []
for L in lags:
    dr = r[L:] - r[:-L]                          # (n_origins, N, 3)
    tr = (dr ** 2).sum(-1).mean(1)                # tracer MSD per origin
    co = (dr.sum(1) ** 2).sum(-1) / N             # collective |sum|^2 / N per origin
    nb = 4; bl = np.array_split(np.arange(len(dr)), nb)
    co_b = np.array([co[b].mean() for b in bl]); tr_b = np.array([tr[b].mean() for b in bl])
    Dt = tr.mean() / (6 * L * dt) * 1e-4; Ds = co.mean() / (6 * L * dt) * 1e-4      # A2/ps -> cm2/s
    eDs = co_b.std(ddof=1) / np.sqrt(nb) / (6 * L * dt) * 1e-4
    out[f"lag{L*dt:.0f}ps"] = {"D_tracer_cm2s": Dt, "D_sigma_cm2s": Ds, "D_sigma_err": eDs,
                               "Haven": Dt / Ds if Ds > 0 else None}
    print(f"[F] lag {L*dt:4.0f} ps: D_tracer = {Dt:.2e}  D_sigma = {Ds:.2e} +- {eDs:.2e} cm2/s  "
          f"H = {Dt/Ds if Ds > 0 else float('nan'):.2f}  (block-noisy; 'compatible with' only)")

# ---- C: SO4 reorientation
S = np.where(sym == "S")[0]; O = np.where(sym == "O")[0]
pairs = []
for s in S:
    v = mic(t[0, O] - t[0, s]); dd = np.linalg.norm(v, axis=1)
    pairs += [(s, o) for o in O[np.argsort(dd)[:4]]]
pairs = np.array(pairs)
u = mic((t[:, pairs[:, 1]] - t[:, pairs[:, 0]]).reshape(-1, 3)).reshape(nf, len(pairs), 3)
bl = np.linalg.norm(u, axis=-1); u /= bl[..., None]
print(f"[C] S-O bond length mean {bl.mean():.3f} A, max {bl.max():.3f} A (> 1.9 would mean bond breaking)")
c1 = {}
for L in [x for x in (1, 5, 10, 20, 50, 100, 200, 300, 400) if x < nf]:
    c = np.einsum("tij,tij->ti", u[:-L], u[L:])
    c1[L * dt] = float(c.mean())
    print(f"[C] lag {L*dt:5.1f} ps  C1 = {c.mean():+.3f}  C2 = {np.mean(1.5*c**2-0.5):+.3f}")
below = [L for L, v in c1.items() if v < 1 / np.e]
out["C1"] = c1; out["tau_1/e_ps"] = min(below) if below else None
print(f"[C] C1 falls below 1/e at lag {out['tau_1/e_ps']} ps" if below else "[C] C1 never below 1/e in this window")

# ---- D: rotation-hop coupling
um = runmean(u); um /= np.linalg.norm(um, axis=-1, keepdims=True)
nfu = um.shape[0]
centers = np.arange(win, nfu - win)
cosang = np.einsum("tij,tij->ti", um[centers - win], um[centers + win])     # (nc, 4*nS)
reor = (cosang < 0.5).reshape(len(centers), len(S), 4).any(-1)              # > 60 deg, per sulfate
base = reor.mean()
fr = []
for (i, k, s0, s1) in hops:
    if not (win <= k < nfu - win):
        continue
    ci = k - win
    near = [n for n, s in enumerate(S) if min(np.linalg.norm(mic(t[k, s] - sites[s0])), np.linalg.norm(mic(t[k, s] - sites[s1]))) < 4.5]
    if near:
        fr.append(reor[ci, near].mean())
R = (np.mean(fr) / base) if fr and base > 0 else None
out.update({"reor_base_prob": float(base), "coupling_R": R, "coupling_n_hops": len(fr)})
# ---- C': orientational order parameter, permutation-invariant: a sulfate keeps its starting orientation (to 30 deg) if each
# of its 4 starting S-O directions (1-ps mean) has a current S-O direction (1-ps mean) within 30 deg.
U = um.reshape(nfu, len(S), 4, 3)
cosm = np.einsum("sai,tsbi->tsab", U[0], U)            # (t, sulfate, start bond a, current bond b)
kept = (cosm.max(-1) > np.cos(np.radians(30))).all(-1)  # (t, sulfate)
frac = kept.mean(1)
out["kept_orientation_fraction"] = {f"{k*dt:.0f}ps": float(frac[k]) for k in range(0, nfu, max(1, int(round(5 / dt))))}
out["kept_orientation_final"] = float(frac[-1])
print("[C'] fraction of sulfates in their starting orientation (30 deg, 1-ps means): "
      + " ".join(f"{k}:{v:.2f}" for k, v in out["kept_orientation_fraction"].items()))
print(f"[D] baseline P(reorientation in 4 ps) = {base:.3f} ; hops used {len(fr)} ; R = {R}")
# ---- time series every 2 ps (theorist 23:52): kept-orientation fraction (per S-O vector and per sulfate, 30 deg, from
# 1-ps means), cumulative Na hops, MSD of Cl and Na 1-ps means
step = max(1, int(round(2 / dt)))
cl = np.where(sym == "Cl")[0]; xcl = runmean(t[:, cl])
vec_kept = (cosm.max(-1) > np.cos(np.radians(30)))      # (t, sulfate, start bond)
hop_frames = np.array(sorted(h[1] for h in hops)) if hops else np.array([])
ts = []
print("[TS] t(ps)  S-O vectors kept  sulfates kept  cum. Na hops  MSD Cl(1ps)  MSD Na(1ps)")
for k in range(0, nfm, step):
    row = (round((k + w / 2) * dt, 1), float(vec_kept[k].mean()), float(kept[k].mean()), int((hop_frames <= k).sum()),
           float(((xcl[k] - xcl[0]) ** 2).sum(-1).mean()), float(((xm[k] - xm[0]) ** 2).sum(-1).mean()))
    ts.append(row)
    print("[TS] %6.1f  %16.2f  %13.2f  %12d  %11.2f  %11.2f" % row)
out["timeseries"] = ts
if a.out:
    open(a.out, "w").write(json.dumps(out, indent=2, default=float))
