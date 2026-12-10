"""Resume sanity check (theorist 2026-12-01): mean and spread of a rigid bond (e.g. S-O, Al-O, Zr-F) in each time slice of
an MD checkpoint. A jump after a resume = corrupted unwrapped trajectory. Bonds are identified on frame 0 (minimum image).
Usage: python bond_continuity.py partial.npz start.cif A B [--cut 1.8] [--min-width 10] [--slice-ps 4]"""
import argparse, pathlib, sys
import numpy as np
from ase.io import read
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from md_conductivity import supercell  # noqa: E402
ap = argparse.ArgumentParser(); ap.add_argument("npz"); ap.add_argument("cif"); ap.add_argument("A"); ap.add_argument("B")
ap.add_argument("--cut", type=float, default=1.8); ap.add_argument("--min-width", type=float, default=10.0)
ap.add_argument("--slice-ps", type=float, default=4.0); ap.add_argument("--dt-ps", type=float, default=0.1)
a = ap.parse_args()
p = np.load(a.npz); t = p["traj"].astype(float); sym = np.array(p["symbols"])
cell = supercell(read(a.cif), a.min_width)[0].cell.array; inv = np.linalg.inv(cell)
def mic(v):
    f = v @ inv; f -= np.round(f); return f @ cell
iA, iB = np.where(sym == a.A)[0], np.where(sym == a.B)[0]
pairs = [(i, j) for i in iA for j in iB if np.linalg.norm(mic(t[0, j] - t[0, i])) < a.cut]
P = np.array(pairs)
d = t[:, P[:, 1]] - t[:, P[:, 0]]                                  # UNWRAPPED difference
d0 = d[0]; shift = d0 - mic(d0)                                     # whole-lattice offset fixed at frame 0
L = np.linalg.norm(d - shift[None], axis=-1)                        # must stay a bond length if unwrapping is continuous
n = int(round(a.slice_ps / a.dt_ps))
print(f"{len(P)} {a.A}-{a.B} bonds, {t.shape[0]} frames")
for k in range(0, t.shape[0], n):
    blk = L[k:k + n]
    print(f"{k*a.dt_ps:6.1f}-{min(k+n, t.shape[0])*a.dt_ps:6.1f} ps  mean {blk.mean():.3f}  per-bond-mean spread {blk.mean(0).std():.3f}  min {blk.min():.2f}  max {blk.max():.2f}")
