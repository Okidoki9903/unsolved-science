"""MD analysis of Na4Ca4Al7F33 (96-atom approximant, 8 Na on 12 equivalent sites), theorist's pre-registered measures:
completed site-to-site Na hops on the 12 sites (1-ps running means, within 1.2 A of a site, else kept), tracer and
collective displacement of Na relative to the framework centre of mass (Ca, Al, F), MSD of F, Ca, Al (1-ps means; alert
if F diffuses), rotation of the central AlF6 octahedra (C1 of their Al-F unit vectors), Al-F bond continuity.
Criteria: 0 completed hop -> sheet closed; >= 5 hops with the collective displacement following -> resolved conductor;
compatible with the target only if ~20 hops or more in 50 ps.
Usage: python na4ca_md_analysis.py partial_600.npz [--dt-ps 0.1]"""
import argparse, pathlib, sys
import numpy as np
from ase.io import read
from ase.data import atomic_masses, atomic_numbers
ROOT = pathlib.Path(__file__).resolve().parent.parent
ap = argparse.ArgumentParser(); ap.add_argument("npz"); ap.add_argument("--dt-ps", type=float, default=0.1); ap.add_argument("--cif", default=str(ROOT / "results" / "na4ca" / "best.cif"))
a = ap.parse_args()
p = np.load(a.npz); t = p["traj"].astype(float); sym = np.array(p["symbols"]); dt = a.dt_ps; nf = len(t)
B = read(a.cif); cell = B.cell.array; inv = np.linalg.inv(cell)
assert list(B.get_chemical_symbols()) == list(sym), "MD cell is not results/na4ca/best.cif"
T = read(ROOT / "explorateur" / "structures" / "cod" / "1000418_tous_sites.cif")
sites = T.get_scaled_positions()[np.array(T.get_chemical_symbols()) == "Na"] @ cell


def mic(v):
    f = v @ inv; f -= np.round(f); return f @ cell


w = int(round(1 / dt))
c = np.cumsum(np.concatenate([np.zeros((1,) + t.shape[1:]), t]), 0); xm = (c[w:] - c[:-w]) / w; nfm = len(xm)
na = np.where(sym == "Na")[0]
dist = lambda X: np.linalg.norm(mic((X[:, None, :] - sites[None]).reshape(-1, 3)).reshape(len(X), len(sites), 3), axis=-1)
cur = dist(t[0, na]).argmin(1); assign = np.empty((nfm, len(na)), int)
for k in range(nfm):
    d = dist(xm[k, na]); near = d.argmin(1); ok = d[np.arange(len(na)), near] < 1.2
    cur = np.where(ok, near, cur); assign[k] = cur
hops = [(i, int(k + 1), int(assign[k, i]), int(assign[k + 1, i])) for i in range(len(na)) for k in np.where(np.diff(assign[:, i]) != 0)[0]]
back = sum(1 for i in range(len(na)) for j in range(1, len([h for h in hops if h[0] == i]))
           if [h for h in hops if h[0] == i][j][3] == [h for h in hops if h[0] == i][j - 1][2])
print(f"{nf} frames = {nf*dt:.0f} ps ; {len(na)} Na on {len(sites)} sites")
print(f"completed Na hops: {len(hops)} by {len({h[0] for h in hops})} ions ; immediate returns: {back} ; "
      f"distinct sites ever occupied: {len(set(assign.ravel().tolist()))}")
fw = np.isin(sym, ["Ca", "Al", "F"]); m = np.array([atomic_masses[atomic_numbers[x]] for x in sym[fw]])
com = (t[:, fw] * m[None, :, None]).sum(1) / m.sum(); r = t[:, na] - com[:, None, :]
dR = r[-w:].mean(0) - r[:w].mean(0)
print(f"end-to-end (1-ps means, vs framework COM): tracer MSD {(dR**2).sum(-1).mean():.2f} A2 ; collective |sum dr|^2/N "
      f"{(dR.sum(0)**2).sum()/len(na):.2f} A2")
for el in ("F", "Ca", "Al"):
    x = xm[:, sym == el]; d = np.linalg.norm(x - x[0], axis=-1)
    print(f"{el:2s}: MSD of 1-ps means at end {np.mean(d[-1]**2):.2f} A2, max {d.max():.2f} A, atoms > 1.5 A: {int((d.max(0) > 1.5).sum())}")
al = np.where(sym == "Al")[0]; F = np.where(sym == "F")[0]
pairs = [(i, f) for i in al for f in F[np.argsort(np.linalg.norm(mic(t[0, F] - t[0, i]), axis=1))[:6]]]
P = np.array(pairs)
v = mic((t[:, P[:, 1]] - t[:, P[:, 0]]).reshape(-1, 3)).reshape(nf, len(P), 3); L = np.linalg.norm(v, axis=-1)
print(f"Al-F bonds: mean {L.mean():.3f} A, per-slice means " + " ".join(f"{L[k:k+100].mean():.3f}" for k in range(0, nf, 100))
      + f", max {L.max():.2f} A")
cen = [i for i in al if np.allclose((B.get_scaled_positions()[i] + 1e-6) % 0.5, 0, atol=2e-2)]
u = v / L[..., None]; sel = np.isin(P[:, 0], cen)
c1 = (u[:, sel] * u[0, sel]).sum(-1).mean(1)
print("central AlF6 C1(t) vs t=0 every 5 ps: " + " ".join(f"{k*dt:.0f}:{c1[k]:+.2f}" for k in range(0, nf, 50)))
print(f"criterion: {'0 hop -> sheet closed' if not hops else ('>= 5 hops: check collective' if len(hops) >= 5 else '1-4 hops: inconclusive')}")
