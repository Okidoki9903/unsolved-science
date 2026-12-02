"""Theorist's lever test for Na4Ca4Al7F33 (2026-12-01 03:00): does opening the bottleneck lower the vacancy-hop barrier?
1. Dilation: best configuration, cell scaled by +2 % and +4 % in lattice parameter, positions relaxed at fixed cell, the
   same two hops as neb.json (Na -> neighbouring vacancy), climbing-image NEB, 7 images.
2. Sr analogue: Ca -> Sr in the best configuration (Na8Sr8Al14F66), full relaxation, same two NEB. Writes sr_best.cif for
   the hull (hull.py against the Na-Sr-Al-F phases of MP, run separately by the queue).
Pre-registered: Sr analogue <= 0.25 eV on both hops AND <= 35 meV/atom from the hull -> main candidate; barrier lowered by
< 0.05 eV for +4 % -> no lever, family capped near 1e-5 - 1e-4 S/cm. Prognosis: -0.04..-0.08 eV at +2 %, -0.08..-0.15 at
+4 % ; Sr 0.24-0.32 eV.
Output: results/na4ca/{lever.json, sr_best.cif}. Usage: python na4ca_dilate_sr.py"""
import json, pathlib, sys
import numpy as np
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from md_conductivity import make_calculator  # noqa: E402
from sulfate_reaction import relax_full  # noqa: E402
from neb_na import relax_fixed_cell, neb_barrier  # noqa: E402
from ase.io import read, write
ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "results" / "na4ca"
T = read(ROOT / "explorateur" / "structures" / "cod" / "1000418_tous_sites.cif")
site_frac = T.get_scaled_positions()[np.array(T.get_chemical_symbols()) == "Na"]
hops = json.loads((OUT / "neb.json").read_text())["hops"]
calc = make_calculator("mace-omat-d3")
lf = OUT / "lever.json"
res = json.loads(lf.read_text()) if lf.exists() else {}


def two_nebs(base, tag):
    c = base.cell.array; inv = np.linalg.inv(c)
    mic = lambda v: (lambda q: (q - np.round(q)) @ c)(v @ inv)
    sites = site_frac @ c
    out = []
    for h in hops:
        init = base.copy(); relax_fixed_cell(init, calc)
        fin = init.copy(); i = h["na"]
        fin.positions[i] = init.positions[i] + mic(sites[h["to_vacancy"]] - init.positions[i])
        relax_fixed_cell(fin, calc)
        bar, dE, prof = neb_barrier(init, fin, calc, n_images=7)
        out.append({"na": i, "to_vacancy": h["to_vacancy"], "barrier_eV": round(float(bar), 3), "dE_eV": round(float(dE), 3),
                    "profile_eV": [round(float(x - prof[0]), 3) for x in prof]})
        print(f"{tag}: Na {i} -> vacancy {h['to_vacancy']}: barrier {bar:.3f} eV (dE {dE:.3f})", flush=True)
    return out


best = read(OUT / "best.cif")
for s in (1.02, 1.04):
    key = f"dilate_{s:.2f}"
    if key in res:
        continue
    at = best.copy(); at.set_cell(best.cell.array * s, scale_atoms=True)
    res[key] = {"scale": s, "hops": two_nebs(at, key)}
    lf.write_text(json.dumps(res, indent=2))
if "Sr" not in res:
    sr = best.copy(); sr.set_chemical_symbols(["Sr" if x == "Ca" else x for x in sr.get_chemical_symbols()])
    e, sr = relax_full(sr, calc)
    write(OUT / "sr_best.cif", sr)
    res["Sr"] = {"E_eV": float(e), "V_A3": float(sr.get_volume()), "a_A": float(sr.get_volume() ** (1 / 3)),
                 "V_Ca_A3": float(best.get_volume()), "hops": two_nebs(sr, "Sr")}
    lf.write_text(json.dumps(res, indent=2))
ref = {h["to_vacancy"]: h["barrier_eV"] for h in hops}
for k, v in res.items():
    print(k, " ".join(f"vac {h['to_vacancy']}: {h['barrier_eV']} ({h['barrier_eV']-ref[h['to_vacancy']]:+.3f})" for h in v["hops"]), flush=True)
