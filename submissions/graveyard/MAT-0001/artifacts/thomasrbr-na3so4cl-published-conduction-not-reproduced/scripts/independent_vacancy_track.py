"""Track a Na vacancy in a Na3SO4Cl MD checkpoint (read-only, CPU, light).

Sites = the 24 Na positions of the perfect cell. Per 1-ps block: every cation (Na, Mg) is assigned to its nearest site;
the vacancy is the empty site (only when exactly one site is empty, otherwise the previous position is kept).
Outputs: vacancy hops, distinct sites visited, back-and-forth fraction, distance to Mg, and the coupling of hops with
reorientations of the sulfates next to the departure/arrival site (ratio to the same statistic at random blocks/sites).
Usage: python vacancy_track.py <checkpoint.npz> <perfect_sites.cif> [frames_per_ps]
"""
import sys
import numpy as np


def read_cif(path):
    cell, rows, inloop = {}, [], False
    for line in open(path, encoding="utf-8"):
        t = line.split()
        if not t:
            continue
        if t[0].startswith("_cell_length_"):
            cell[t[0][-1]] = float(t[1])
        if t[0] == "_atom_site_occupancy":
            inloop = True
            continue
        if inloop and len(t) >= 7 and not t[0].startswith("_"):
            rows.append((t[0], [float(x) for x in t[3:6]]))
    L = np.array([cell["a"], cell["b"], cell["c"]])
    return L, [r[0] for r in rows], np.array([r[1] for r in rows]) * L   # orthogonal approximation (angles 90 +- 0.1 deg)


path, cif = sys.argv[1], sys.argv[2]
fps = int(sys.argv[3]) if len(sys.argv) > 3 else 10
L, psym, ppos = read_cif(cif)
sites = ppos[[i for i, s in enumerate(psym) if s == "Na"]]
d = np.load(path, allow_pickle=True)
X = d["traj"].astype(float)
sym = np.array([str(s) for s in d["symbols"]])
cat = np.where((sym == "Na") | (sym == "Mg"))[0]
mg = np.where(sym == "Mg")[0]
S = np.where(sym == "S")[0]
O = np.where(sym == "O")[0]
mic = lambda v: v - L * np.round(v / L)
nb = len(X) // fps
B = X[:nb * fps].reshape(nb, fps, *X.shape[1:]).mean(1)
print(f"{len(X)} images = {len(X) / fps:.1f} ps ; {len(cat)} cations pour {len(sites)} sites")

# rigid-bond control
bl = []
bond = []
for s in S:
    dv = X[0, O] - X[0, s]; dm = mic(dv); r = np.linalg.norm(dm, axis=1); idx = np.argsort(r)[:4]
    bond.append([(O[i], dv[i] - dm[i]) for i in idx])
    for i in idx:
        bl.append(np.linalg.norm(X[:, O[i]] - (dv[i] - dm[i]) - X[:, s], axis=1).mean())
print(f"controle S-O moyenne par liaison : {min(bl):.3f}-{max(bl):.3f} A")

# vacancy position per block
vac = np.full(nb, -1)
amb = 0
for t in range(nb):
    dv = B[t, cat][:, None, :] - sites[None, :, :]
    dv -= L * np.round(dv / L)
    near = np.linalg.norm(dv, axis=2).argmin(1)
    empty = sorted(set(range(len(sites))) - set(near.tolist()))
    if len(empty) == 1:
        vac[t] = empty[0]
    else:
        amb += 1
        vac[t] = vac[t - 1] if t else -1
if vac[0] < 0:
    vac[0] = vac[vac >= 0][0]
print(f"blocs ambigus (0 ou >1 site vide) : {amb} sur {nb}")
hops = [(t, int(vac[t - 1]), int(vac[t])) for t in range(1, nb) if vac[t] != vac[t - 1]]
lens = [float(np.linalg.norm(mic(sites[b] - sites[a]))) for _, a, b in hops]
back = sum(1 for k in range(1, len(hops)) if hops[k][2] == hops[k - 1][1])
print(f"sauts de la lacune : {len(hops)} ; sites distincts visites : {len(set(vac.tolist()))} ; retours immediats : {back}")
if hops:
    print("longueurs des sauts (A) :", np.round(lens, 2).tolist())
    print("instants (ps) et sites :", [(t, a, b) for t, a, b in hops][:40])
if len(mg):
    mgs = np.linalg.norm(mic(sites - B[0, mg[0]]), axis=1).argmin()
    dmg = np.linalg.norm(mic(sites[vac] - sites[mgs]), axis=1)
    print("distance lacune-Mg (A), par tranche de 5 ps :", np.round([dmg[k:k + 5].mean() for k in range(0, nb, 5)], 1).tolist())
net = float(np.linalg.norm(mic(sites[vac[-1]] - sites[vac[0]])))
print(f"deplacement net de la lacune (image minimale) : {net:.2f} A")

# sulfate reorientation events between consecutive blocks (permutation-invariant tetrahedron overlap)
def units(P):
    U = np.zeros((len(S), 4, 3))
    for a, s in enumerate(S):
        for m, (o, off) in enumerate(bond[a]):
            v = P[o] - off - P[s]; U[a, m] = v / np.linalg.norm(v)
    return U
q = lambda A, C: 27.0 / 96.0 * np.sum((A @ C.T) ** 3)
Ub = [units(X[t * fps + fps // 2]) for t in range(nb)]
ev = np.zeros((nb, len(S)), bool)
for t in range(1, nb):
    for a in range(len(S)):
        ev[t, a] = q(Ub[t][a], Ub[t - 1][a]) < 0.5
print(f"reorientations de sulfates (recouvrement < 0,5 entre blocs voisins) : {int(ev.sum())} en {nb} ps pour {len(S)} sulfates")
nbS = [np.where(np.linalg.norm(mic(X[0, S] - sites[j]), axis=1) < 4.3)[0] for j in range(len(sites))]
def hit(t, j):
    a, b = max(1, t - 1), min(nb, t + 2)
    return bool(ev[a:b][:, nbS[j]].any())
if hops:
    fh = np.mean([hit(t, a) or hit(t, b) for t, a, b in hops])
    fr = np.mean([hit(t, j) for t in range(1, nb) for j in range(len(sites))])
    fr2 = 1 - (1 - fr) ** 2
    print(f"sauts accompagnes (+-1 ps) d'une reorientation voisine : {fh:.2f} ; au hasard (deux sites) : {fr2:.2f} ; rapport {fh / max(fr2, 1e-9):.1f}")
