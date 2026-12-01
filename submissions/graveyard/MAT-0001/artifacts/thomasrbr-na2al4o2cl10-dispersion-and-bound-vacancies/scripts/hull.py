"""Energy above the convex hull of candidate structures, with every competing phase recomputed by the SAME MLIP.

Competing phases come from Materials Project (data/mp/<sorted-elements>.json from mp_optimade.py, downloaded on
demand). Each reference structure is relaxed once per model and cached in data/hull_cache/<model>.json, keyed by
MP id. Extra hand-built reference phases (e.g. Na2MoS4 or NaBH4 polymorphs missing from MP) can be given with --ref.

Usage:
  python hull.py candidates/*.cif --model orb [--ref structures/extra_refs/*.cif] [--max-ref-atoms 80]
Prints one line per candidate and writes results/hull_<model>.json (merged with previous runs).
"""
from __future__ import annotations

import argparse
import json
import pathlib
import subprocess
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from md_conductivity import make_calculator, relax  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parent.parent
MP = ROOT / "data" / "mp"
CACHE = ROOT / "data" / "hull_cache"


def mp_phases(elements: list[str]) -> list[dict]:
    key = "-".join(sorted(elements))
    f = MP / f"{key}.json"
    if not f.exists():
        subprocess.run([sys.executable, str(ROOT / "src" / "mp_optimade.py"), key], check=True)
    return json.loads(f.read_text(encoding="utf-8"))


def na_window(pd, comp):
    """Thermodynamic Na-stability window [V_red, V_ox] (V vs Na/Na+) of composition `comp` (Richards et al. 2016):
    the range of Na chemical potential over which the material, or its equilibrium decomposition products,
    neither takes up nor releases Na. V = -(mu_Na - mu_Na(metal)). Returns None if Na is not in comp."""
    from pymatgen.core import Element
    na = Element("Na")
    if na not in comp.elements:
        return None
    mu0 = pd.el_refs[na].energy_per_atom          # Na metal, same MLIP
    prof = pd.get_element_profile(na, comp)       # ordered from Na-rich (high mu) to Na-poor (low mu)
    # each item: chempot = mu at which the phase field changes; 'evolution' = Na exchanged below that mu
    for i, item in enumerate(prof):
        if abs(item["evolution"]) < 1e-6:
            mu_hi = prof[i]["chempot"]
            mu_lo = prof[i + 1]["chempot"] if i + 1 < len(prof) else None
            v_red = -(mu_hi - mu0)
            v_ox = -(mu_lo - mu0) if mu_lo is not None else float("inf")
            return [round(max(v_red, 0.0), 3), round(v_ox, 3)]
    return None


# hypothetical / artefact MP entries never allowed as competing phases (high-pressure polychlorides, hypothetical
# FeCl4 and Al11O18), flagged by the theory session on 2026-11-30
EXCLUDE_IDS = {"mp-1189265", "mp-1080771", "mp-1225059", "mp-21848"}  # mp-21848: F2 cell collapses under MACE-OMat+D3 (-440 eV/atom)
EXCLUDE_FORMULAS = {"Al11O18"}

NOMINAL_OX = {"Li": 1, "Na": 1, "K": 1, "Ag": 1, "Mg": 2, "Ca": 2, "Zn": 2, "Al": 3, "Si": 4, "Ti": 4, "Zr": 4, "Sn": 4,
              "Nb": 5, "Ta": 5, "P": 5, "Mo": 6, "W": 6, "O": -2, "S": -2, "Se": -2, "F": -1, "Cl": -1, "Br": -1, "I": -1,
              "N": -3}

U_MP = {"Co": 3.32, "Cr": 3.7, "Fe": 5.3, "Mn": 3.9, "Mo": 4.38, "Ni": 6.2, "V": 3.25, "W": 6.2}


def mp2020_entry(structure, energy, name, candidate=False):
    """Apply Materials Project 2020 energy corrections (anion corrections for O, Cl, F, S, N, H...; GGA/GGA+U mixing
    for Co, Cr, Fe, Mn, Mo, Ni, V, W in oxides/fluorides). The MPA/OMat-trained MLIPs reproduce RAW DFT energies,
    so without this the Cl2/O2 evolution potentials are wrong: NaCl oxidises at 3.63 V raw vs 4.26 V (Delta H)."""
    from pymatgen.entries.compatibility import MaterialsProject2020Compatibility
    from pymatgen.entries.computed_entries import ComputedStructureEntry
    els = {e.symbol for e in structure.composition.elements}
    plus_u = bool(els & {"O", "F"}) and bool(els & set(U_MP))
    params = {"run_type": "GGA+U" if plus_u else "GGA",
              "hubbards": {el: U_MP[el] for el in els & set(U_MP)} if plus_u else {}}
    if not candidate and (name in EXCLUDE_IDS or structure.composition.reduced_formula in EXCLUDE_FORMULAS):
        return None
    try:
        guesses = ([{}] if (candidate or len(els) == 1)
                   else structure.composition.oxi_state_guesses(max_sites=-50))
    except ValueError:      # formula too long for pymatgen's guesser (e.g. hypothetical Al38O21): treat as unassignable
        guesses = []
    if len(els) > 1 and guesses and any(guesses[0].get(h, 0) > 0 for h in ("Cl", "Br", "I")):
        # halogen in a POSITIVE oxidation state (ClO2, Cl2O7, NaClO3, NaClO4...): MP overstabilises these by ~2 eV
        # per formula (NaClO4: -6.05 eV in MP vs -3.97 eV measured), which opens fake oxidation paths for oxychlorides
        return None
    if len(els) > 1 and not guesses:
        # polyhalides (NaCl3, NaCl7), subhalides (Na2Cl)...: no chemically sensible oxidation states. MP2020 over-
        # corrects them (NaCl3/NaCl7 land on the hull and fake a 3.77 V NaCl oxidation limit), so they are skipped.
        return None
    ent = ComputedStructureEntry(structure, energy, parameters=params, entry_id=name)
    if candidate:
        # pymatgen's oxidation-state guess fails for long 5-element formulas (e.g. Na12Al32O12F4Cl80); MP2020 then
        # corrects ONLY the most electronegative anion and silently drops the 80 Cl corrections (+350 meV/atom
        # artefact seen on 2026-11-30). Give nominal states explicitly when the formula is neutral with them.
        try:
            g = structure.composition.oxi_state_guesses(max_sites=-20)
        except ValueError:
            g = []
        if not g:
            nominal = {el: NOMINAL_OX[el] for el in els if el in NOMINAL_OX}
            if len(nominal) == len(els) and abs(sum(nominal[e] * structure.composition[e] for e in els)) < 1e-6:
                ent.data["oxidation_states"] = nominal
    import warnings
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        return MaterialsProject2020Compatibility(check_potcar=False).process_entry(ent)


def relaxed_energy(atoms, calc, steps=300):
    atoms = atoms.copy()
    atoms.calc = calc
    relax(atoms, fmax=0.03, steps=steps)
    return atoms.get_potential_energy(), atoms


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("candidates", nargs="+")
    ap.add_argument("--model", default="orb")
    ap.add_argument("--ref", nargs="*", default=[])
    ap.add_argument("--raw", dest="mp2020", action="store_false", help="disable MP2020 corrections")
    ap.add_argument("--max-ref-atoms", type=int, default=80,
                    help="skip MP reference cells larger than this unless they are on the MP hull")
    a = ap.parse_args()

    from ase.io import read
    from pymatgen.analysis.phase_diagram import PDEntry, PhaseDiagram
    from pymatgen.core import Composition, Structure
    from pymatgen.io.ase import AseAtomsAdaptor

    calc = make_calculator(a.model)
    CACHE.mkdir(parents=True, exist_ok=True)
    cfile = CACHE / f"{a.model}.json"
    cache = json.loads(cfile.read_text()) if cfile.exists() else {}

    def ref_entries(elements: list[str]) -> list:
        entries = []
        for d in mp_phases(elements):
            st = Structure.from_dict(d["structure"])
            on_hull = (d.get("e_hull_gga") or 1.0) < 0.05
            if len(st) > a.max_ref_atoms and not on_hull:
                continue
            if d["id"] not in cache:
                e, _ = relaxed_energy(AseAtomsAdaptor.get_atoms(st), calc)
                cache[d["id"]] = {"formula": st.composition.formula, "E": e}
                cfile.write_text(json.dumps(cache))
            c = cache[d["id"]]
            ent = (mp2020_entry(st, c["E"], d["id"]) if a.mp2020 else
                   PDEntry(Composition(c["formula"]), c["E"], name=d["id"]))
            if ent is not None:
                entries.append(ent)
        return entries

    extra = []
    for r in a.ref:
        key = f"ref:{pathlib.Path(r).name}"
        if key not in cache:
            e, at = relaxed_energy(read(r), calc)
            cache[key] = {"formula": at.get_chemical_formula(mode="metal"), "E": e}
            cfile.write_text(json.dumps(cache))
        st_r = AseAtomsAdaptor.get_structure(read(r))
        extra.append(mp2020_entry(st_r, cache[key]["E"], key) if a.mp2020 else
                     PDEntry(Composition(cache[key]["formula"]), cache[key]["E"], name=key))

    out = ROOT / "results" / f"hull_{a.model}{'' if a.mp2020 else '_raw'}.json"
    results = json.loads(out.read_text()) if out.exists() else {}
    for cpath in a.candidates:
        at = read(cpath)
        els = sorted(set(at.get_chemical_symbols()))
        e, rat = relaxed_energy(at, calc, steps=500)
        comp = Composition(rat.get_chemical_formula(mode="metal"))
        refs = ref_entries(els) + [x for x in extra if set(x.composition.elements) <= set(comp.elements)]
        cand = (mp2020_entry(AseAtomsAdaptor.get_structure(rat), e, pathlib.Path(cpath).stem, candidate=True) if a.mp2020
                else PDEntry(comp, e, name=pathlib.Path(cpath).stem))
        pd = PhaseDiagram(refs + [cand])
        ehull = pd.get_e_above_hull(cand, allow_negative=True)
        decomp = pd.get_decomposition(comp) if ehull > 0 else {}
        pd0 = PhaseDiagram(refs)
        e_vs_refs = pd0.get_e_above_hull(cand, allow_negative=True)
        win = na_window(pd, comp)
        if ehull > 0:
            # intrinsic window of the (metastable) phase: place it marginally on the hull, as in Richards 2016
            shifted = PDEntry(comp, cand.energy - (ehull + 1e-4) * comp.num_atoms, name="shifted")
            win = na_window(PhaseDiagram(refs + [shifted]), comp)
        results[pathlib.Path(cpath).stem] = {
            "formula": comp.reduced_formula, "natoms": len(rat), "E_eV": e,
            "e_above_hull_meV_atom": 1000 * ehull, "e_vs_known_hull_meV_atom": 1000 * e_vs_refs,
            "decomposes_to": {str(getattr(k, "entry_id", None) or k.name): round(v, 4) for k, v in decomp.items()},
            "model": a.model, "mp2020_corrected": a.mp2020,
            "window_V_vs_Na": win}
        rat.write(ROOT / "results" / f"relaxed_{pathlib.Path(cpath).stem}_{a.model}.cif")
        wtxt = f"window {win[0]:.2f}-{win[1]:.2f} V" if win else "window n/a"
        print(f"{pathlib.Path(cpath).stem:45s} {comp.reduced_formula:18s} "
              f"E_hull={1000 * ehull:7.1f}  vs_known={1000 * e_vs_refs:7.1f} meV/atom  {wtxt}  "
              f"-> {', '.join(f'{k.composition.reduced_formula}' for k in decomp) or 'on hull'}", flush=True)
        out.write_text(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
