"""DFT (Quantum ESPRESSO in WSL, SSSP 1.3 PBE efficiency) single points on structures or MD snapshots, and an
MLIP-vs-DFT parity check (energies and forces). This is how the machine-learned potential is validated on each
new chemistry before its conductivity is trusted.

Usage:
  python dft_qe.py scf structure.cif --label X                       # one PBE single point
  python dft_qe.py parity results/<label>/<model>/glass.cif --traj results/<label>/<model>/quench.traj \
         --frames 6 --model mace-omat-d3 --label parity-X            # DFT vs MLIP on frames of a trajectory
Notes: PBE (no D3) in QE; the MLIP is compared WITHOUT its D3 term (model name without -d3), since D3 is an
add-on that QE does not include here. Gamma-point only for cells > 150 atoms, else a 2x2x2 grid.
"""
from __future__ import annotations

import argparse
import json
import pathlib
import subprocess
import sys

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
ROOT = pathlib.Path(__file__).resolve().parent.parent
RUNS = ROOT / "dft_runs"
SSSP_DIR = "/home/USER/dft/sssp"
NP = int(__import__("os").environ.get("QE_NP", "4"))  # QE MPI ranks (memory ~ ranks)


def win_to_wsl(p: pathlib.Path) -> str:
    s = str(p.resolve()).replace("\\", "/")
    return "/mnt/" + s[0].lower() + s[2:]


def sssp_table() -> dict:
    out = subprocess.run(["wsl.exe", "-e", "cat", f"{SSSP_DIR}/SSSP_1.3.0_PBE_efficiency.json"],
                         capture_output=True, text=True, check=True).stdout
    return json.loads(out)


def run_scf(atoms, label: str, tag: str, sssp: dict, kpts=None, d3: bool = False) -> dict:
    from ase.io import read, write
    d = RUNS / label
    d.mkdir(parents=True, exist_ok=True)
    els = sorted(set(atoms.get_chemical_symbols()))
    ecut = max(sssp[e]["cutoff_wfc"] for e in els)
    ecutrho = max(sssp[e]["cutoff_rho"] for e in els)
    gamma = kpts == "gamma"           # Gamma-only (real wavefunctions): ~4x less memory for the 72-atom cell
    if gamma:
        kpts = None
    elif kpts is None:
        # k-point density: n_i = ceil(15 A / L_i) (>= 15 A real-space extent along every axis); Gamma for > 150 atoms
        kpts = (1, 1, 1) if len(atoms) > 150 else tuple(int(np.ceil(15.0 / L)) for L in atoms.cell.lengths())
    inp = d / f"{tag}.in"
    write(inp, atoms, format="espresso-in", pseudopotentials={e: sssp[e]["filename"] for e in els},
          input_data={"control": {"calculation": "scf", "pseudo_dir": SSSP_DIR, "outdir": f"/tmp/qe_{label}_{tag}",
                                  "tprnfor": True, "tstress": True, "disk_io": "none"},
                      "system": {"ecutwfc": ecut, "ecutrho": ecutrho, "occupations": "smearing",
                                 "smearing": "gaussian", "degauss": 0.005,
                                 **({"vdw_corr": "dft-d3", "dftd3_version": 4} if d3 else {})},
                      "electrons": {"conv_thr": 1e-7 * len(atoms), "mixing_beta": 0.4, "diago_david_ndim": 2}},
          kpts=kpts)
    out = d / f"{tag}.out"
    # QE called directly from its conda env (micromamba's state file was emptied by the 21:23 crash and
    # `micromamba run` now fails on an empty JSON; the binaries themselves are intact)
    cmd = (f"export PATH=$HOME/opt/mamba/envs/qe/bin:$PATH; cd {win_to_wsl(d)}; "
           f"mpirun --allow-run-as-root -np {NP} pw.x -nk 1 -in {tag}.in > {tag}.out 2>&1")
    if out.exists() and "JOB DONE" in out.read_text(errors="ignore"):
        print(f"  reuse finished QE run {out.name}", flush=True)   # resume after an interruption
    else:
        subprocess.run(["wsl.exe", "-e", "bash", "-lc", cmd], check=False)
    res = read(out, format="espresso-out")
    return {"E": float(res.get_potential_energy()), "F": res.get_forces().tolist(), "natoms": len(atoms),
            "ecutwfc": ecut, "kpts": "gamma" if gamma else list(kpts)}


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["scf", "parity"])
    ap.add_argument("structure")
    ap.add_argument("--label", required=True)
    ap.add_argument("--traj", default="")
    ap.add_argument("--frames", type=int, default=6)
    ap.add_argument("--model", default="mace-omat")
    a = ap.parse_args()
    from ase.io import read
    sssp = sssp_table()
    if a.mode == "scf":
        r = run_scf(read(a.structure), a.label, "scf", sssp)
        print(json.dumps({k: v for k, v in r.items() if k != "F"}, indent=2))
        return
    from md_conductivity import make_calculator
    frames = read(a.traj, index=":") if a.traj else [read(a.structure)]
    pick = np.linspace(0, len(frames) - 1, min(a.frames, len(frames))).astype(int)
    calc = make_calculator(a.model.removesuffix("-d3"))
    rows = []
    for n, i in enumerate(pick):
        at = frames[i].copy()
        dft = run_scf(at, a.label, f"f{n:02d}", sssp)
        at.calc = calc
        e_ml, f_ml = float(at.get_potential_energy()), at.get_forces()
        rows.append({"frame": int(i), "E_dft": dft["E"], "E_ml": e_ml, "F_dft": dft["F"], "F_ml": f_ml.tolist()})
        print(f"frame {i}: E_dft={dft['E']:.3f} E_ml={e_ml:.3f} eV", flush=True)
    natoms = len(frames[0])
    e_d = np.array([r["E_dft"] for r in rows]) / natoms
    e_m = np.array([r["E_ml"] for r in rows]) / natoms
    de = (e_m - e_m.mean()) - (e_d - e_d.mean())          # relative energies (absolute offsets differ by design)
    f_d = np.concatenate([np.array(r["F_dft"]) for r in rows])
    f_m = np.concatenate([np.array(r["F_ml"]) for r in rows])
    summ = {"label": a.label, "model": a.model.removesuffix("-d3"), "frames": len(rows), "natoms": natoms,
            "rel_energy_MAE_meV_atom": float(1000 * np.abs(de).mean()),
            "force_MAE_eV_A": float(np.abs(f_m - f_d).mean()),
            "force_RMSE_eV_A": float(np.sqrt(((f_m - f_d) ** 2).mean())),
            "force_R2": float(1 - ((f_m - f_d) ** 2).sum() / ((f_d - f_d.mean()) ** 2).sum()),
            "force_scale_slope": float((f_m * f_d).sum() / (f_d * f_d).sum())}
    (RUNS / a.label / "parity.json").write_text(json.dumps({"summary": summ, "rows": rows}))
    print(json.dumps(summ, indent=2))


if __name__ == "__main__":
    main()
