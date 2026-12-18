"""Na+ ionic conductivity from machine-learned-potential molecular dynamics.

Pipeline for one structure:
  1. supercell with every lattice width >= --min-width (A);
  2. relax positions + cell (FIRE + FrechetCellFilter);
  3. for each temperature: NVT Langevin MD, equilibration then production, unwrapped Na positions saved;
  4. tracer diffusion D from the MSD slope (fit window excludes the ballistic start and the noisy tail),
     uncertainty from block averaging;
  5. Nernst-Einstein sigma = n q^2 D / (kB T) (Haven ratio taken as 1: stated, not hidden);
  6. Arrhenius fit of log(sigma*T) vs 1/T, extrapolated to 298.15 K, with a bootstrap error bar.

Usage:
  python md_conductivity.py structure.cif --model orb --temps 500 600 700 800 --ps 200 --label Na3PS4-cubic
Writes results/<label>/<model>/summary.json (+ per-temperature msd_<T>.npz).
"""
from __future__ import annotations

import argparse
import json
import math
import pathlib
import time

import numpy as np

KB_EV = 8.617333262e-5          # eV/K
Q = 1.602176634e-19             # C
KB_SI = 1.380649e-23            # J/K
ROOT = pathlib.Path(__file__).resolve().parent.parent


# ----------------------------------------------------------------------------- calculators
def make_calculator(model: str, device: str = "cuda"):
    # Several MD jobs share 8 physical cores with QE: without a cap, every PyTorch process spawns 16 threads and they
    # thrash (CPU at 100 %, GPU idle at ~60 %). MD_THREADS (default 3) caps intra-op threads per process.
    import os
    import torch
    torch.set_num_threads(int(os.environ.get("MD_THREADS", "3")))
    if model.startswith("orb"):
        # orb = MPtrj+Alexandria training (MP-compatible energies, used for hulls); orb-omat = OMat24 training
        from orb_models.forcefield import pretrained
        from orb_models.forcefield.inference.calculator import ORBCalculator
        loader = pretrained.orb_v3_conservative_inf_omat if model == "orb-omat" else pretrained.orb_v3_conservative_inf_mpa
        orbff, adapter = loader(device=device, precision="float32-high", compile=False)
        return ORBCalculator(orbff, adapter, device=device)
    if model.startswith("mace"):
        # "-d3" adds Grimme D3(BJ) dispersion (torch-dftd). Needed for halides built from molecular-like anion units:
        # without it MLIPs underestimate the NaTaCl6 density by ~11 % (2.88-2.92 vs 3.23 g/cm3 PBE); with it
        # MACE-OMat gives 3.247 and MACE-MPA 3.32 (tested 2026-11-30).
        from mace.calculators import mace_mp
        base = model.removesuffix("-d3")
        name = {"mace": "medium-mpa-0", "mace-omat": "medium-omat-0"}.get(base, base.split(":", 1)[-1])
        return mace_mp(model=name, device=device, default_dtype="float32", dispersion=model.endswith("-d3"))
    raise ValueError(f"unknown model {model}")


# ----------------------------------------------------------------------------- structure prep
def load_atoms(path: str):
    from ase.io import read
    p = pathlib.Path(path)
    if p.suffix == ".json":
        from pymatgen.core import Structure
        from pymatgen.io.ase import AseAtomsAdaptor
        return AseAtomsAdaptor.get_atoms(Structure.from_dict(json.loads(p.read_text())))
    return read(path)


def supercell(atoms, min_width: float):
    cell = atoms.cell
    vol = abs(np.linalg.det(cell))
    widths = [vol / np.linalg.norm(np.cross(cell[(i + 1) % 3], cell[(i + 2) % 3])) for i in range(3)]
    reps = [max(1, math.ceil(min_width / w)) for w in widths]
    return atoms.repeat(reps), reps


def relax(atoms, fmax: float = 0.02, steps: int = 500):
    from ase.filters import FrechetCellFilter
    from ase.optimize import FIRE
    opt = FIRE(FrechetCellFilter(atoms), logfile=None)
    opt.run(fmax=fmax, steps=steps)
    return atoms


# ----------------------------------------------------------------------------- MD + analysis
def run_md(atoms, temp: float, ps_equil: float, ps_prod: float, dt_fs: float, every: int, seed: int,
           ckpt_path=None, ckpt_ps: float = 10.0, label: str = "", resume=None):
    from ase import units
    from ase.md.langevin import Langevin
    from ase.md.velocitydistribution import MaxwellBoltzmannDistribution, Stationary

    rng = np.random.default_rng(seed)
    frames0, temps0, epot0 = [], [], []
    if resume is not None:
        # restart from a checkpoint (all atoms, unwrapped): continue the same unwrapped trajectory from its last frame,
        # with fresh Maxwell-Boltzmann velocities and a 1 ps re-thermalisation. A crash then costs <= 10 ps, not a palier.
        rd = np.load(resume)
        frames0 = list(rd["traj"].astype(np.float32))
        temps0 = list(rd["temps"])
        epot0 = list(rd["epot"]) if "epot" in rd.files else [float("nan")] * len(temps0)   # older checkpoints: no epot
        atoms.positions = frames0[-1].astype(np.float64)
        atoms.wrap()
        ps_equil = 1.0
        ps_prod = max(0.0, ps_prod - len(frames0) * every * dt_fs / 1000)
        print(f"  [{label}] T={temp:.0f}K RESUMED from {resume}: {len(frames0)} frames already done, "
              f"{ps_prod:.0f} ps left", flush=True)
    MaxwellBoltzmannDistribution(atoms, temperature_K=temp, rng=rng)
    Stationary(atoms)
    dyn = Langevin(atoms, dt_fs * units.fs, temperature_K=temp, friction=0.01 / units.fs, rng=rng)
    n_eq = int(ps_equil * 1000 / dt_fs)
    n_prod = int(ps_prod * 1000 / dt_fs)
    t_eq = time.time()
    # Unwrapped tracking starts BEFORE the (re-)equilibration and follows it in chunks: fixes the resume bug found by the
    # theorist on 2026-12-01 00:05 (prev was taken after dyn.run(n_eq) while unwrapped restarted from frames0[-1], so every
    # atom's 1-ps re-thermalisation displacement was dropped and each resume added a spurious offset).
    cell = atoms.cell.array.copy()
    prev = atoms.get_scaled_positions()
    unwrapped = (frames0[-1].astype(np.float64).copy() if frames0 else atoms.get_positions().copy())

    def _track():
        nonlocal prev, unwrapped
        cur = atoms.get_scaled_positions()
        dfrac = cur - prev
        dfrac -= np.round(dfrac)          # minimum-image step (frames are close in time)
        unwrapped += dfrac @ cell
        prev = cur

    for _ in range(n_eq // every):
        dyn.run(every)
        _track()
    if n_eq % every:
        dyn.run(n_eq % every)
        _track()
    print(f"  [{label}] T={temp:.0f}K equilibrated: {len(atoms)} atoms, {ps_equil:.0f} ps in "
          f"{(time.time() - t_eq) / 60:.1f} min ({ps_equil / 1000 / max(time.time() - t_eq, 1e-9) * 86400:.2f} ns/day)", flush=True)
    # track ALL atoms (unwrapped): Na for conductivity, framework cations to detect melting / framework diffusion
    frames, temps, epot = list(frames0), list(temps0), list(epot0)   # epot: potential energy per frame (eV, whole cell)
    t0 = time.time()
    for _ in range(n_prod // every):
        dyn.run(every)
        _track()
        frames.append(unwrapped.astype(np.float32).copy())
        temps.append(atoms.get_temperature())
        epot.append(float(atoms.get_potential_energy()))
        # checkpoint: after the 16:42 crash (memory-corruption BSOD) a run must never lose more than ~10 ps
        n_ck = max(1, int(ckpt_ps * 1000 / dt_fs / every))
        if ckpt_path is not None and len(frames) % n_ck == 0:
            arr = np.array(frames)
            na = np.array([q == "Na" for q in atoms.get_chemical_symbols()])
            msd_na = float(((arr[-1, na] - arr[0, na]) ** 2).sum(-1).mean())
            fw = [q not in ("Na", "O", "F", "Cl", "Br", "I", "S", "Se", "N", "H") for q in atoms.get_chemical_symbols()]
            msd_fw = float(((arr[-1, fw] - arr[0, fw]) ** 2).sum(-1).mean()) if any(fw) else 0.0
            np.savez_compressed(ckpt_path, traj=arr, temps=np.array(temps), epot=np.array(epot), symbols=np.array(atoms.get_chemical_symbols()))
            print(f"  [{label}] T={temp:.0f}K t={len(frames) * every * dt_fs / 1000:.0f} ps  MSD(Na, start->now)="
                  f"{msd_na:.2f} A2  MSD(framework cations)={msd_fw:.2f} A2", flush=True)
    speed = n_prod * dt_fs / 1000 / max(time.time() - t0, 1e-9) * 86400 / 1000  # ns/day
    return np.array(frames), np.array(temps), speed


def framework_check(all_traj: np.ndarray, symbols: list[str]) -> dict:
    """Mean squared displacement (start -> end, averaged over the last 10 % of frames) of every element.
    A framework cation (anything but Na, O, halogens, H) moving > 2 A^2 means the cell melted or the framework
    itself diffuses: the temperature point must then be discarded for a crystal claim."""
    sym = np.array(symbols)
    tail = max(1, len(all_traj) // 10)
    disp2 = ((all_traj[-tail:] - all_traj[0]) ** 2).sum(-1).mean(0)  # per atom
    out = {el: float(disp2[sym == el].mean()) for el in sorted(set(symbols))}
    cations = [el for el in out if el not in ("Na", "O", "F", "Cl", "Br", "I", "S", "Se", "N", "H")]
    worst = max((out[el] for el in cations), default=0.0)
    return {"msd_end_by_element_A2": out, "framework_cation_msd_A2": worst, "melted_or_framework_mobile": worst > 2.0}


def msd_curve(traj: np.ndarray, max_lag_frac: float = 0.5):
    n = len(traj)
    lags = np.arange(1, int(n * max_lag_frac))
    msd = np.array([np.mean(np.sum((traj[l:] - traj[:-l]) ** 2, axis=-1)) for l in lags])
    return lags, msd


def diffusion(traj: np.ndarray, dt_frame_ps: float, n_blocks: int = 4):
    """D in cm^2/s from the MSD slope between 10% and 50% of the trajectory, error from block averaging."""
    def slope(t):
        lags, msd = msd_curve(t)
        lo = max(1, int(0.2 * len(lags)))
        x = lags[lo:] * dt_frame_ps
        k = np.polyfit(x, msd[lo:], 1)[0]           # A^2 / ps
        return k / 6.0 * 1e-4                       # A^2/ps -> cm^2/s : 1e-16 cm^2 / 1e-12 s
    d_all = slope(traj)
    blocks = np.array_split(traj, n_blocks)
    d_blocks = np.array([slope(b) for b in blocks if len(b) > 20])
    err = d_blocks.std(ddof=1) / math.sqrt(len(d_blocks)) if len(d_blocks) > 1 else float("nan")
    return d_all, err, d_blocks


def nernst_einstein(d_cm2_s: float, n_na: int, volume_a3: float, temp: float) -> float:
    """sigma in mS/cm."""
    n = n_na / (volume_a3 * 1e-24)                 # ions per cm^3
    sigma = n * Q ** 2 * d_cm2_s / (KB_SI * temp)  # S/cm
    return sigma * 1e3


def arrhenius(temps, sigmas, sig_errs, t_target=298.15, n_boot=2000, seed=0):
    temps, sigmas = np.asarray(temps, float), np.asarray(sigmas, float)
    ok = sigmas > 0
    temps, sigmas, sig_errs = temps[ok], sigmas[ok], np.asarray(sig_errs, float)[ok]
    if len(temps) < 2:
        return None
    x, y = 1.0 / temps, np.log(sigmas * temps)
    k, b = np.polyfit(x, y, 1)
    ea = -k * KB_EV
    s_target = math.exp(k / t_target + b) / t_target
    rng = np.random.default_rng(seed)
    boots = []
    rel = np.where(np.isfinite(sig_errs) & (sig_errs > 0), sig_errs / sigmas, 0.3)
    for _ in range(n_boot):
        ys = y + rng.normal(0, rel)
        kk, bb = np.polyfit(x, ys, 1)
        boots.append(math.exp(kk / t_target + bb) / t_target)
    lo, hi = np.percentile(boots, [16, 84])
    return {"Ea_eV": ea, "sigma_target_mS_cm": s_target, "sigma_target_1sd": [lo, hi], "t_target_K": t_target}


# ----------------------------------------------------------------------------- driver
def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("structure")
    ap.add_argument("--label", required=True)
    ap.add_argument("--model", default="orb")
    ap.add_argument("--temps", type=float, nargs="+", default=[500, 600, 700, 800])
    ap.add_argument("--ps", type=float, default=100, help="production length per temperature (ps)")
    ap.add_argument("--equil", type=float, default=10)
    ap.add_argument("--dt", type=float, default=2.0)
    ap.add_argument("--every", type=int, default=50, help="save Na positions every N steps")
    ap.add_argument("--min-width", type=float, default=12.0)
    ap.add_argument("--no-relax", action="store_true")
    ap.add_argument("--seed", type=int, default=42)
    ap.add_argument("--ckpt-ps", type=float, default=10.0, help="checkpoint interval during production (ps)")
    ap.add_argument("--resume", default="", help="partial_<T>.npz checkpoint to continue the FIRST temperature from")
    a = ap.parse_args()

    out = ROOT / "results" / a.label / a.model.replace(":", "_")
    out.mkdir(parents=True, exist_ok=True)
    calc = make_calculator(a.model)
    base = load_atoms(a.structure)
    atoms, reps = supercell(base, a.min_width)
    atoms.calc = calc
    if not a.no_relax:
        relax(atoms)
    relaxed = atoms.copy()
    vol = atoms.get_volume()
    n_na = sum(s == "Na" for s in atoms.get_chemical_symbols())
    summary = {"label": a.label, "model": a.model, "structure": str(a.structure), "supercell": reps,
               "natoms": len(atoms), "n_na": n_na, "volume_A3": vol, "dt_fs": a.dt, "ps_prod": a.ps,
               "ps_equil": a.equil, "seed": a.seed, "haven_ratio_assumed": 1.0, "temperatures": {}}
    dt_frame_ps = a.dt * a.every / 1000
    for t in a.temps:
        at = relaxed.copy()
        at.calc = calc
        res_f = None
        if a.resume and t == a.temps[0]:
            res_f = a.resume
        all_traj, tlog, speed = run_md(at, t, a.equil, a.ps, a.dt, a.every, a.seed + int(t),
                                       ckpt_path=out / f"partial_{int(t)}.npz", ckpt_ps=a.ckpt_ps,
                                       label=a.label, resume=res_f)
        syms = at.get_chemical_symbols()
        na_mask = np.array([q == "Na" for q in syms])
        traj = all_traj[:, na_mask].astype(np.float64)
        fw = framework_check(all_traj, syms)
        # Na MSD per Cartesian axis at the end of the run (anisotropy, 1D channels)
        tail = max(1, len(traj) // 10)
        axis_msd = (((traj[-tail:] - traj[0]) ** 2).mean(axis=(0, 1))).tolist()
        np.savez_compressed(out / f"msd_{int(t)}.npz", traj=traj.astype(np.float32), temps=tlog)
        d, derr, _ = diffusion(traj, dt_frame_ps)
        _, msd = msd_curve(traj)
        msd_end = float(msd[-1])
        # Resolved only if the mean displacement over the window exceeds ~one Na-Na hop (>= 5 A^2) and the
        # slope is >= 2 block standard errors. Otherwise report an upper bound instead of a noisy number.
        resolved = bool(d > 0 and msd_end >= 5.0 and (not np.isfinite(derr) or d >= 2 * derr))
        if not resolved:
            d_upper = max(d, 0) + 2 * (derr if np.isfinite(derr) else abs(d))
            d_upper = max(d_upper, msd_end / (6 * len(traj) * 0.5 * dt_frame_ps) * 1e-4)
        s = nernst_einstein(d, n_na, vol, t)
        serr = s * derr / d if d > 0 else float("nan")
        rec = {"D_cm2_s": d, "D_err": derr, "sigma_mS_cm": s, "sigma_err": serr, "msd_end_A2": msd_end,
               "resolved": resolved, "T_mean": float(tlog.mean()), "ns_per_day": speed,
               "Na_msd_xyz_A2": axis_msd, **fw}
        if fw["melted_or_framework_mobile"]:
            rec["resolved"] = resolved = False   # never use a molten / framework-diffusing point for a crystal claim
        if not resolved:
            rec["sigma_upper_mS_cm"] = nernst_einstein(d_upper, n_na, vol, t)
        summary["temperatures"][str(int(t))] = rec
        tag = "" if resolved else f"  UNRESOLVED (sigma < {rec.get('sigma_upper_mS_cm', float('nan')):.3g} mS/cm)"
        tag += (f"  FRAMEWORK MOBILE/MELTED (cation MSD {fw['framework_cation_msd_A2']:.1f} A2)"
                if fw["melted_or_framework_mobile"] else f"  framework ok ({fw['framework_cation_msd_A2']:.2f} A2)")
        tag += "  Na xyz MSD " + "/".join(f"{v:.1f}" for v in axis_msd)
        print(f"[{a.label}|{a.model}] T={t:.0f}K <T>={tlog.mean():.0f} D={d:.3e}±{derr:.1e} cm2/s "
              f"sigma={s:.3g} mS/cm msd_end={msd_end:.1f}A2 ({speed:.2f} ns/day){tag}", flush=True)
        (out / "summary.json").write_text(json.dumps(summary, indent=2))
    good = {k: v for k, v in summary["temperatures"].items() if v["resolved"]}
    summary["arrhenius"] = arrhenius([float(k) for k in good], [v["sigma_mS_cm"] for v in good.values()],
                                     [v["sigma_err"] for v in good.values()])
    summary["arrhenius_n_points"] = len(good)
    (out / "summary.json").write_text(json.dumps(summary, indent=2))
    print(json.dumps(summary["arrhenius"], indent=2))


if __name__ == "__main__":
    main()
