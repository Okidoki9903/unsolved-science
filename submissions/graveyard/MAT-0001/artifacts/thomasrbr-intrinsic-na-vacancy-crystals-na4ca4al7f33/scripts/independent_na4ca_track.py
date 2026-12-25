"""Na site occupancy in a Na4Ca4Al7F33 MD checkpoint (read-only, CPU, light).

The 12 Na sites are the 12d positions of Im-3m, (1/4,0,1/2) and equivalents. Per 1-ps block each Na is assigned to its
nearest site; a completed hop = an ion whose assigned site changes and stays changed for at least 2 consecutive blocks.
Also: tracer and collective Na displacement (relative to the Ca+Al centre of mass), MSD of F, Ca, Al on 1-ps means,
and an Al-F rigid-bond control across resumes.
Usage: python na4ca_track.py <checkpoint.npz> <relaxed.cif> [frames_per_ps]
"""
import re, sys
import numpy as np

path, cif = sys.argv[1], sys.argv[2]
fps = int(sys.argv[3]) if len(sys.argv) > 3 else 10
t = open(cif, encoding="utf-8").read()
L = np.array([float(re.search(r"_cell_length_%s\s+(\S+)" % x, t).group(1)) for x in "abc"])   # angles 90 +- 0.4 deg
base = [(.25, 0, .5), (.75, 0, .5), (.5, .25, 0), (.5, .75, 0), (0, .5, .25), (0, .5, .75)]
frac = np.array(base + [tuple((np.array(b) + .5) % 1) for b in base])
sites = frac * L
d = np.load(path, allow_pickle=True)
X = d["traj"].astype(float); sym = np.array([str(s) for s in d["symbols"]])
idx = {e: np.where(sym == e)[0] for e in ("Na", "Ca", "Al", "F")}
mic = lambda v: v - L * np.round(v / L)
nb = len(X) // fps
B = X[:nb * fps].reshape(nb, fps, *X.shape[1:]).mean(1)
print(f"{len(X)} images = {len(X)/fps:.1f} ps ; " + ", ".join(f"{len(v)} {k}" for k, v in idx.items()))
# origin check: distance of each initial Na to its nearest ideal site
d0 = np.linalg.norm(mic(X[0, idx["Na"]][:, None, :] - sites[None, :, :]), axis=2)
print("Na de depart : distance au site ideal le plus proche (A) :", np.round(d0.min(1), 2).tolist())
# Al-F rigid-bond control
bl = []
for a in idx["Al"]:
    dv = X[0, idx["F"]] - X[0, a]; dm = mic(dv); r = np.linalg.norm(dm, axis=1)
    for i in np.argsort(r)[:6]:
        bl.append(np.linalg.norm(X[:, idx["F"][i]] - (dv[i] - dm[i]) - X[:, a], axis=1))
bl = np.array(bl)
for a, b in [(0, len(X) // 2), (len(X) // 2, len(X))]:
    m = bl[:, a:b].mean(1); print(f"controle Al-F, images {a}-{b} : moyenne par liaison {m.min():.3f}-{m.max():.3f} A")
# occupancy
occ = np.zeros((nb, len(idx["Na"])), int)
for k in range(nb):
    dv = B[k, idx["Na"]][:, None, :] - sites[None, :, :]; dv -= L * np.round(dv / L)
    occ[k] = np.linalg.norm(dv, axis=2).argmin(1)
hops = []
for j in range(occ.shape[1]):
    cur = occ[0, j]
    for k in range(1, nb - 1):
        if occ[k, j] != cur and occ[k + 1, j] == occ[k, j]:
            hops.append((k, j, int(cur), int(occ[k, j]))); cur = occ[k, j]
print(f"sauts aboutis (site change et tenu >= 2 ps) : {len(hops)}", hops[:30])
flick = int((occ[1:] != occ[:-1]).sum())
print(f"changements bruts de site le plus proche (ions x blocs) : {flick}")
empt = [sorted(set(range(12)) - set(occ[k].tolist())) for k in (0, nb // 2, nb - 1)]
print("sites vides au debut / milieu / fin :", empt)
com = B[:, np.concatenate([idx["Ca"], idx["Al"]])].mean(1)
dNa = B[:, idx["Na"]] - B[0, idx["Na"]] - (com - com[0])[:, None, :]
tr = (dNa ** 2).sum(2).mean(1); co = (dNa.sum(1) ** 2).sum(1) / len(idx["Na"])
st = max(1, nb // 6)
print("par tranche :  traceur Na", np.round([tr[k:k + st].mean() for k in range(0, nb, st)], 2).tolist(),
      " collectif", np.round([co[k:k + st].mean() for k in range(0, nb, st)], 2).tolist())
print("deplacement max par Na (A) :", np.round(np.linalg.norm(dNa, axis=2).max(0), 2).tolist())
for e in ("F", "Ca", "Al"):
    m = ((B[:, idx[e]] - B[0, idx[e]]) ** 2).sum(2).mean(1); mx = np.linalg.norm(B[:, idx[e]] - B[0, idx[e]], axis=2).max()
    print(f"{e}: MSD des moyennes 1 ps, fin {m[-st:].mean():.2f} A2 ; deplacement max d'un atome {mx:.2f} A")
if "epot" in d.files:
    e = d["epot"] / len(sym) * 1000; n = len(e) // 5
    print("Epot meV/atome relative au debut, par cinquieme :", np.round([e[k * n:(k + 1) * n].mean() - e[:fps].mean() for k in range(5)], 1).tolist())
