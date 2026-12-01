"""Carriers vs mobility in ordered Na3SO4Cl (theorist's test, 2026-12-01 00:20), MACE-OMat-0 + D3, fixed cell (2x2x2 best).
(a) Mg2+ on one Na site + one Na vacancy (Na22Mg(SO4)8Cl8, 71 atoms): relaxed energy of the vacancy on every other Na
    site, vs distance to Mg (trap depth = E(farthest/most remote set) - E(lowest)).
(b) climbing-image NEB of a vacancy hop between two neighbouring Na sites (<= 4.2 A) as far as possible from Mg.
(c) Schottky pair (one Na + one Cl removed, nearest and farthest pair): E_S = E(def) + E(NaCl, bulk/f.u.) - E(perfect).
Writes results/mg_vacancy/{landscape.json, Na3SO4Cl_MgNa_Vfar.cif, Na3SO4Cl_MgNa_Vnear.cif, Na3SO4Cl_perfect_sites.cif}.
Pre-registered (theorist): barrier <= 0.2 eV and trap <= 0.3 eV -> doping worth studying; barrier >= 0.4 eV -> family closed.
Usage: python mg_vacancy.py [--skip-landscape]"""
import json, pathlib, sys
import numpy as np
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from md_conductivity import make_calculator  # noqa: E402
from neb_na import relax_fixed_cell, neb_barrier, _mic  # noqa: E402
from ase.io import read, write

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "results" / "mg_vacancy"; OUT.mkdir(parents=True, exist_ok=True)
perfect = read(ROOT / "results" / "sulfate_md_start" / "Na3SO4Cl_222_best.cif")
write(OUT / "Na3SO4Cl_perfect_sites.cif", perfect)
cell = perfect.cell.array
calc = make_calculator("mace-omat-d3")
res = {}

p0 = perfect.copy(); e_perf = relax_fixed_cell(p0, calc); res["E_perfect_eV"] = float(e_perf)
print(f"perfect: E = {e_perf:.4f} eV", flush=True)

sym = np.array(perfect.get_chemical_symbols())
na = np.where(sym == "Na")[0]
i_mg = int(na[0])
base = perfect.copy(); s2 = list(sym); s2[i_mg] = "Mg"; base.set_chemical_symbols(s2)
dist = lambda i, j: float(np.linalg.norm(_mic(perfect.positions[i] - perfect.positions[j], cell)))

# (a) landscape
land = []
for j in na[1:]:
    at = base.copy(); del at[[int(j)]]
    e = relax_fixed_cell(at, calc)
    land.append({"site": int(j), "d_Mg_A": round(dist(j, i_mg), 2), "E_eV": float(e), "atoms": at})
    print(f"  V_Na at site {j}: d(Mg)={dist(j, i_mg):.2f} A  E={e:.4f} eV", flush=True)
emin = min(x["E_eV"] for x in land)
dmax = max(x["d_Mg_A"] for x in land)
far = [x for x in land if x["d_Mg_A"] >= dmax - 0.5]
trap = float(np.mean([x["E_eV"] for x in far]) - emin)
low = min(land, key=lambda x: x["E_eV"]); hi_far = min(far, key=lambda x: x["E_eV"])
res["landscape"] = sorted(({k: v for k, v in x.items() if k != "atoms"} | {"E_rel_eV": round(x["E_eV"] - emin, 3)} for x in land),
                          key=lambda r: r["d_Mg_A"])
res["trap_depth_eV"] = round(trap, 3)
res["lowest_site"] = {"site": low["site"], "d_Mg_A": low["d_Mg_A"]}
print(f"(a) lowest vacancy site d(Mg)={low['d_Mg_A']} A ; mean of farthest sites (d >= {dmax-0.5:.1f} A) is "
      f"{trap:.3f} eV higher -> trap depth", flush=True)
write(OUT / "Na3SO4Cl_MgNa_Vnear.cif", low["atoms"]); write(OUT / "Na3SO4Cl_MgNa_Vfar.cif", hi_far["atoms"])

# (b) NEB between two neighbouring sites far from Mg
pairs = [(a, b) for a in land for b in land if a["site"] < b["site"] and dist(a["site"], b["site"]) <= 4.2]
A, B = max(pairs, key=lambda p: min(p[0]["d_Mg_A"], p[1]["d_Mg_A"]))
init = base.copy(); del init[[A["site"]]]                          # vacancy at A; the Na of B is present
idxB = B["site"] - (1 if B["site"] > A["site"] else 0)
final = init.copy(); final.positions[idxB] = perfect.positions[A["site"]]   # that Na moves to A -> vacancy at B
relax_fixed_cell(init, calc); relax_fixed_cell(final, calc)
bar, dE, prof = neb_barrier(init, final, calc, n_images=7)
res["neb"] = {"sites": [A["site"], B["site"]], "d_hop_A": round(dist(A["site"], B["site"]), 2),
              "d_Mg_A": [A["d_Mg_A"], B["d_Mg_A"]], "barrier_eV": round(float(bar), 3), "dE_eV": round(float(dE), 3),
              "profile_eV": [round(float(x - prof[0]), 3) for x in prof]}
print(f"(b) NEB vacancy hop {A['site']}->{B['site']} ({dist(A['site'], B['site']):.2f} A, d(Mg) {A['d_Mg_A']}/{B['d_Mg_A']}): "
      f"barrier {bar:.3f} eV, dE {dE:.3f} eV", flush=True)

# (c) Schottky pair, nearest and farthest Na-Cl
E = json.loads((ROOT / "results" / "sulfate_reaction.json").read_text())["mace-omat-d3"]["energies"]
e_nacl = E["NaCl"]["E_fu"]
cl = np.where(sym == "Cl")[0]
dd = [(dist(i, c), int(i), int(c)) for i in na for c in cl]
res["schottky"] = {}
for tag, (d, i, c) in (("nearest", min(dd)), ("farthest", max(dd))):
    at = perfect.copy(); del at[sorted([i, c], reverse=True)]
    e = relax_fixed_cell(at, calc)
    es = e + e_nacl - e_perf
    res["schottky"][tag] = {"d_NaCl_A": round(d, 2), "E_S_eV": round(float(es), 3)}
    print(f"(c) Schottky {tag} (d={d:.2f} A): E_S = {es:.3f} eV", flush=True)

(OUT / "landscape.json").write_text(json.dumps(res, indent=2))
print("done", flush=True)
