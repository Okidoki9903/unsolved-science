"""Instantaneous orientational order of the sulfates in a Na3SO4Cl MD checkpoint (read-only, CPU, light).

Question: when the overlap with the INITIAL orientations decays, is the crystal orientationally disordered,
or did it switch to a symmetry-equivalent ordered variant?
Permutation-invariant overlap of two tetrahedra with unit bond vectors u_m, v_n:
    q = (27/96) * sum_{m,n} (u_m . v_n)^3      (+1 identical, -1 inverted, 0 on average for random pairs)
Outputs per time block: q_self (vs frame 0), q between sulfate pairs sorted by shell (NN, face diagonal, body diagonal),
and q_well = best overlap with any cubic-symmetry image of the orientations present at t=0.
Usage: python sulfate_order.py <checkpoint.npz> <a> <b> <c> [frames_per_ps]
"""
import itertools, sys
import numpy as np

path = sys.argv[1]; cell = np.array([float(x) for x in sys.argv[2:5]]); fps = int(sys.argv[5]) if len(sys.argv) > 5 else 10
d = np.load(path, allow_pickle=True); X = d["traj"].astype(float); sym = np.array([str(s) for s in d["symbols"]])
S = np.where(sym == "S")[0]; O = np.where(sym == "O")[0]; Na = np.where(sym == "Na")[0]; Cl = np.where(sym == "Cl")[0]
mic = lambda v: v - cell * np.round(v / cell)
# bonded oxygens and their fixed lattice offsets from frame 0
bond = []
for s in S:
    dv = X[0, O] - X[0, s]; dm = mic(dv); r = np.linalg.norm(dm, axis=1); idx = np.argsort(r)[:4]
    assert r[idx].max() < 1.8, r[idx]
    bond.append([(O[i], dv[i] - dm[i]) for i in idx])
def units(f):
    U = np.zeros((len(S), 4, 3))
    for a, s in enumerate(S):
        for m, (o, off) in enumerate(bond[a]):
            v = X[f, o] - off - X[f, s]; U[a, m] = v / np.linalg.norm(v)
    return U
def q(U, V):  # U,V: (4,3)
    return 27.0 / 96.0 * np.sum((U @ V.T) ** 3)
# 48 cubic point operations
ops = []
for perm in itertools.permutations(range(3)):
    for sg in itertools.product([1, -1], repeat=3):
        M = np.zeros((3, 3))
        for i, p in enumerate(perm): M[i, p] = sg[i]
        ops.append(M)
U0 = units(0)
refs = [U0[a] @ M.T for a in range(len(S)) for M in ops]
# pair shells from S-S distances at t=0
pairs = [(a, b) for a in range(len(S)) for b in range(a + 1, len(S))]
dist = {p: np.linalg.norm(mic(X[0, S[p[1]]] - X[0, S[p[0]]])) for p in pairs}
shell = {p: (0 if dist[p] < 6.2 else 1 if dist[p] < 8.0 else 2) for p in pairs}
print("pairs per shell:", [sum(1 for p in pairs if shell[p] == k) for k in range(3)])
print("t=0 q by shell:", [np.round(sorted(q(U0[a], U0[b]) for (a, b) in pairs if shell[(a, b)] == k), 2).tolist() for k in range(3)])
nfr = len(X); print("frames", nfr, "=", nfr / fps, "ps")
print(" t_ps  q_self  n(q_self>0.7)  q_well  n(q_well>0.7)   qNN_mean qNN_std   qFD_mean qFD_std   qBD_mean | rmsNa maxNa  msdCl")
step = 2 * fps
for f0 in range(0, nfr, step):
    fr = range(f0, min(f0 + step, nfr), 2)
    qs, qw, qsh = [], [], {0: [], 1: [], 2: []}
    for f in fr:
        U = units(f)
        qs.append([q(U[a], U0[a]) for a in range(len(S))])
        qw.append([max(q(U[a], R) for R in refs) for a in range(len(S))])
        for p in pairs: qsh[shell[p]].append(q(U[p[0]], U[p[1]]))
    qs = np.array(qs); qw = np.array(qw)
    blk = X[f0:f0 + step].mean(axis=0); ref = X[:fps].mean(axis=0)
    dNa = np.linalg.norm(blk[Na] - ref[Na], axis=1); mCl = np.mean(np.sum((blk[Cl] - ref[Cl]) ** 2, axis=1))
    print(f"{(f0 + step / 2) / fps:5.0f}  {qs.mean():6.2f}  {np.mean(qs.mean(0) > 0.7) * len(S):5.1f}        {qw.mean():6.2f}  {np.mean(qw > 0.7) * len(S):5.1f}        "
          f"{np.mean(qsh[0]):7.2f} {np.std(qsh[0]):6.2f}   {np.mean(qsh[1]):7.2f} {np.std(qsh[1]):6.2f}   {np.mean(qsh[2]):7.2f} | "
          f"{np.sqrt(np.mean(dNa ** 2)):5.2f} {dNa.max():5.2f} {mCl:5.2f}")
