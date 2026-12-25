"""Download every Materials Project structure of a chemical system via the public OPTIMADE API (no key).

Usage:
    python mp_optimade.py Na-P-S            # all phases whose elements are a subset of {Na, P, S}
    python mp_optimade.py Na-P-S --exact    # only phases containing exactly Na, P and S

Writes data/mp/<system>.json: a list of {id, formula, structure (pymatgen dict), e_hull_gga, e_hull_r2scan,
e_form_gga, e_form_r2scan}. Subsystems (Na, P, S, Na-P, Na-S, P-S) are included without --exact, so the file
is a complete set of competing phases for a convex hull.
"""
from __future__ import annotations

import argparse
import itertools
import json
import pathlib
import time
import urllib.parse
import urllib.request

BASE = "https://optimade.materialsproject.org/v1/structures"
FIELDS = ("chemical_formula_reduced,lattice_vectors,cartesian_site_positions,species_at_sites,"
          "_mp_stability,nsites")
OUT = pathlib.Path(__file__).resolve().parent.parent / "data" / "mp"


def _get(url: str, tries: int = 5) -> dict:
    for i in range(tries):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "optimade-client"})
            with urllib.request.urlopen(req, timeout=120) as r:
                return json.load(r)
        except Exception as exc:  # network hiccups: back off and retry
            if i == tries - 1:
                raise
            time.sleep(2 ** i)
            print(f"  retry {i + 1}: {exc}")
    raise RuntimeError("unreachable")


def fetch_exact(elements: list[str]) -> list[dict]:
    quoted = ",".join(f'"{e}"' for e in elements)
    flt = f"elements HAS ALL {quoted} AND nelements={len(elements)}"
    url = f"{BASE}?filter={urllib.parse.quote(flt)}&response_fields={FIELDS}&page_limit=100"
    out: list[dict] = []
    while url:
        doc = _get(url)
        out.extend(doc["data"])
        url = (doc.get("links") or {}).get("next")
        if isinstance(url, dict):
            url = url.get("href")
    return out


def to_record(entry: dict) -> dict:
    from pymatgen.core import Lattice, Structure

    a = entry["attributes"]
    st = Structure(Lattice(a["lattice_vectors"]), a["species_at_sites"], a["cartesian_site_positions"],
                   coords_are_cartesian=True)
    stab = a.get("_mp_stability") or {}
    g, r = stab.get("gga_gga+u") or {}, stab.get("r2scan") or {}
    return {"id": entry["id"], "formula": a["chemical_formula_reduced"], "structure": st.as_dict(),
            "e_hull_gga": g.get("energy_above_hull"), "e_form_gga": g.get("formation_energy_per_atom"),
            "e_hull_r2scan": r.get("energy_above_hull"), "e_form_r2scan": r.get("formation_energy_per_atom")}


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("system", help="e.g. Na-P-S")
    ap.add_argument("--exact", action="store_true")
    a = ap.parse_args()
    els = sorted(a.system.split("-"))
    subsets = [els] if a.exact else [list(c) for n in range(1, len(els) + 1) for c in itertools.combinations(els, n)]
    recs: list[dict] = []
    for sub in subsets:
        got = fetch_exact(sub)
        print(f"{'-'.join(sub)}: {len(got)} entries")
        recs.extend(to_record(e) for e in got)
    OUT.mkdir(parents=True, exist_ok=True)
    path = OUT / f"{'-'.join(els)}{'_exact' if a.exact else ''}.json"
    path.write_text(json.dumps(recs), encoding="utf-8")
    print(f"wrote {path} ({len(recs)} structures)")


if __name__ == "__main__":
    main()
