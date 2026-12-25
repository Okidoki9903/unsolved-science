"""Theorist's octahedral-site lever test (2026-12-01 03:40) for Na4Ca4Al7F33: Al -> Fe (Na8Ca8Fe14F66, calibration only:
Fe3+ is reduced near 3.3 V, a cathode) and Al -> Cr (Na8Ca8Cr14F66), in the best configuration, full relaxation, the same
two vacancy-hop NEB as neb.json. Reports the mean lattice parameter vs the Al compound and the barriers.
Reserve: MACE-OMat-0 has no explicit spin; Fe3+ and Cr3+ are high-spin and the potential only reproduces whatever spin
state dominated its training data, so bond lengths may be off.
Pre-registered: dilation >= 2 % AND both barriers <= 0.30 eV for at least one -> octahedral lever is real (partial
substitutions + Cr hull next); dilation < 1 % or barriers up -> family closed at 1e-6 - 1e-5 S/cm. Prognosis: Fe +2..+3.5 %,
Cr +1.5..+3 %, barriers -0.05..-0.15 eV, criterion met 35 %.
Output: results/na4ca/lever.json (keys Al->Fe, Al->Cr), octa_Fe.cif, octa_Cr.cif. Usage: python na4ca_octa.py"""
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
lf = OUT / "lever.json"; res = json.loads(lf.read_text())
best = read(OUT / "best.cif"); a0 = best.get_volume() ** (1 / 3)
for M in ("Fe", "Cr"):
    key = f"Al->{M}"
    if key in res:
        continue
    at = best.copy(); at.set_chemical_symbols([M if x == "Al" else x for x in at.get_chemical_symbols()])
    e, at = relax_full(at, calc); write(OUT / f"octa_{M}.cif", at)
    c = at.cell.array; inv = np.linalg.inv(c); mic = lambda v: (lambda q: (q - np.round(q)) @ c)(v @ inv)
    sites = site_frac @ c; out = []
    for h in hops:
        init = at.copy(); relax_fixed_cell(init, calc)
        fin = init.copy(); i = h["na"]; fin.positions[i] = init.positions[i] + mic(sites[h["to_vacancy"]] - init.positions[i])
        relax_fixed_cell(fin, calc)
        bar, dE, prof = neb_barrier(init, fin, calc, n_images=7)
        out.append({"na": i, "to_vacancy": h["to_vacancy"], "barrier_eV": round(float(bar), 3), "dE_eV": round(float(dE), 3),
                    "profile_eV": [round(float(x - prof[0]), 3) for x in prof]})
        print(f"{key}: Na {i} -> vacancy {h['to_vacancy']}: barrier {bar:.3f} eV (dE {dE:.3f})", flush=True)
    sym = np.array(at.get_chemical_symbols()); mi = np.where(sym == M)[0]; F = np.where(sym == "F")[0]
    mf = float(np.mean([np.sort(np.linalg.norm([mic(at.positions[f] - at.positions[i]) for f in F], axis=1))[:6].mean() for i in mi]))
    a = at.get_volume() ** (1 / 3)
    res[key] = {"E_eV": float(e), "a_A": a, "dilation_pct": 100 * (a / a0 - 1), "mean_M_F_A": mf, "hops": out}
    lf.write_text(json.dumps(res, indent=2))
    print(f"{key}: a = {a:.3f} A ({100*(a/a0-1):+.2f} % vs Al compound), mean {M}-F {mf:.3f} A ; barriers "
          + ", ".join(str(h["barrier_eV"]) for h in out), flush=True)
