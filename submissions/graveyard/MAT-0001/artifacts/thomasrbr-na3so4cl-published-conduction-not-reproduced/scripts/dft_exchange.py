"""(c) DFT checks (PBE-D3(BJ), Gamma point, SSSP 1.3 efficiency, as in dft_reaction.py) of the MACE-OMat-0 + D3 results of
exchange_neb.py, in two independent parts:
  --frenkel : the distant Frenkel pair vs the relaxed perfect crystal (geometries from frenkel_cif.py, run first in its
              own process so MACE's memory is released before QE). E_F(MACE) = 1.556 eV (frenkel.json).
  --path    : the lowest MACE exchange path: initial state, highest image and its two neighbours (MACE geometries;
              single points along the MACE path, not a DFT NEB).
Pre-registered (theorist): DFT within +-0.2 eV of MACE for the path; Frenkel 1.5 +- 0.3 eV -> both routes closed by
DFT, < 0.5 eV -> our potential is at fault. Output: results/exchange_neb/dft_check.json (merged).
Usage: QE_NP=2 python dft_exchange.py --frenkel | --path"""
import json, pathlib, re, subprocess, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from dft_qe import run_scf, sssp_table  # noqa: E402
from ase.io import read
ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "results" / "exchange_neb"
out_f = OUT / "dft_check.json"
res = json.loads(out_f.read_text()) if out_f.exists() else {}
sssp = None

if "--frenkel" in sys.argv and "frenkel_distant" not in res:
    if not (OUT / "frenkel_distant.cif").exists():
        subprocess.run([sys.executable, "-u", "-X", "utf8", "-W", "ignore", str(pathlib.Path(__file__).with_name("frenkel_cif.py"))], check=True)
    sssp = sssp_table()
    rp = run_scf(read(OUT / "perfect_relaxed.cif"), "exch-frenkel", "perfect_pbed3", sssp, kpts="gamma", d3=True)
    rf = run_scf(read(OUT / "frenkel_distant.cif"), "exch-frenkel", "frenkel_pbed3", sssp, kpts="gamma", d3=True)
    fr = json.loads((OUT / "frenkel.json").read_text())["frenkel"]
    res["frenkel_distant"] = {"E_F_DFT_eV": round(rf["E"] - rp["E"], 3),
                              "E_F_MACE_eV": next(x["E_F_eV"] for x in fr if x["pair"] == "distant"),
                              "E_perfect_DFT_eV": rp["E"]}
    print(f"Frenkel distant: E_F DFT (PBE-D3) = {res['frenkel_distant']['E_F_DFT_eV']} eV ; MACE = {res['frenkel_distant']['E_F_MACE_eV']} eV", flush=True)
    out_f.write_text(json.dumps(res, indent=2))

if "--path" in sys.argv and "path" not in res:
    ex = json.loads((OUT / "exchange.json").read_text())
    cand = {"ring3": ex["ring3"]}
    for r in ex["swap"]["planes"]:
        cand[f"swap_p{int(round(r['plane_deg']))}"] = r
    name = min(cand, key=lambda n: cand[n]["barrier_eV"])
    imgs = sorted(OUT.glob(f"{name}_img*.cif"), key=lambda p: int(re.search(r"img(\d+)", p.stem).group(1)))
    sssp = sssp or sssp_table()
    pr = {"path": name, "mace_barrier_eV": cand[name]["barrier_eV"], "mace_converged": cand[name]["converged"], "images": {}}
    for f in imgs:
        k = int(re.search(r"img(\d+)", f.stem).group(1))
        r = run_scf(read(f), f"exch-{name}", f"img{k:02d}_pbed3", sssp, kpts="gamma", d3=True)
        pr["images"][k] = {"E_DFT_eV": r["E"], "E_MACE_rel_eV": cand[name]["profile_eV"][k]}
        print(f"img {k}: E_DFT = {r['E']:.4f} eV ; MACE rel = {cand[name]['profile_eV'][k]}", flush=True)
    e0 = pr["images"][0]["E_DFT_eV"]
    for v in pr["images"].values():
        v["E_DFT_rel_eV"] = round(v["E_DFT_eV"] - e0, 3)
    pr["dft_max_rel_eV"] = max(v["E_DFT_rel_eV"] for v in pr["images"].values())
    res["path"] = pr
    print(f"{name}: MACE barrier {pr['mace_barrier_eV']} eV ; DFT (PBE-D3) max along MACE path {pr['dft_max_rel_eV']} eV", flush=True)
    out_f.write_text(json.dumps(res, indent=2))
