"""Structures EXPÉRIMENTALES de COD contenant Na et un anion compatible 4 V (Cl, F ou S), limitées aux éléments T2 :
lesquelles ont un site de Na partiellement occupé ou mixte ?

Pourquoi : GNoME, Alexandria et MP ne contiennent que des structures ordonnées. Un site de Na partiellement occupé (porteurs
présents dans la structure réelle) n'y apparaît jamais ; COD le donne dans le champ OPTIMADE `species` (concentration < 1,
ou plusieurs symboles sur un site). COD ne sait pas filtrer sur `structure_features` (erreur 501) : tri côté client. Pages de 10 : c est le maximum du serveur (403 au-delà).

Usage : python cod_na_desordre.py [--max-pages N]
Écrit data/cod_na_T2_anions.json (toutes les entrées retenues, réduites) et data/cod_na_partiel.json (Na partiel ou mixte).
Seul le filtre chimique part dans l'URL.
"""
from __future__ import annotations

import argparse
import json
import pathlib
import sys
import time
import urllib.parse

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from optimade_query import PROVIDERS, get  # noqa: E402

T2 = {"Na", "K", "Mg", "Ca", "Al", "Si", "P", "S", "Se", "O", "N", "Cl", "Br", "I", "H", "C", "F", "Fe", "Mo", "Zn", "Ti", "Zr", "Sn"}
DATA = pathlib.Path(__file__).resolve().parent.parent / "data"
FIELDS = "chemical_formula_reduced,elements,nelements,nsites,species,species_at_sites,_cod_sg,_cod_title,_cod_year,_cod_journal,_cod_doi"


def na_sites(attrs: dict) -> dict:
    """Résumé des sites portant Na : nombre de sites, occupation de Na minimale, sites mixtes, somme des occupations."""
    species = {s["name"]: s for s in attrs.get("species") or []}
    at = attrs.get("species_at_sites") or []
    n_sites = 0
    occ_sum = 0.0
    occ_min = 1.0
    mixed = set()
    for name in at:
        s = species.get(name)
        if not s or "Na" not in s.get("chemical_symbols", []):
            continue
        syms = s["chemical_symbols"]
        conc = s.get("concentration") or [1.0] * len(syms)
        c_na = sum(c for sym, c in zip(syms, conc) if sym == "Na")
        n_sites += 1
        occ_sum += c_na
        occ_min = min(occ_min, c_na)
        others = [sym for sym in syms if sym not in ("Na", "vacancy", "X")]
        if others:
            mixed.update(others)
    return {"n_sites_Na": n_sites, "occ_Na_somme": round(occ_sum, 3), "occ_Na_min": round(occ_min, 3), "mixte_avec": sorted(mixed)}


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-pages", type=int, default=200)
    a = ap.parse_args()
    flt = 'elements HAS "Na" AND elements HAS ANY "Cl","F","S" AND NOT elements HAS "C" AND nelements<=6'
    url = f"{PROVIDERS['cod']}?filter={urllib.parse.quote(flt)}&page_limit=10&response_fields={FIELDS}"
    kept, partial, total, pages = [], [], 0, 0
    while url and pages < a.max_pages:
        doc = get(url, tries=3, timeout=120)
        if pages == 0:
            print("entrées annoncées :", doc.get("meta", {}).get("data_returned"), flush=True)
        for e in doc.get("data") or []:
            total += 1
            at = e.get("attributes") or {}
            els = set(at.get("elements") or [])
            if not els <= T2:
                continue
            info = na_sites(at)
            rec = {"id": e.get("id"), "formule": at.get("chemical_formula_reduced"), "elements": sorted(els), "nsites": at.get("nsites"),
                   "sg": at.get("_cod_sg"), "titre": at.get("_cod_title"), "annee": at.get("_cod_year"), "revue": at.get("_cod_journal"),
                   "doi": at.get("_cod_doi"), **info}
            kept.append(rec)
            if info["n_sites_Na"] and (info["occ_Na_min"] < 0.999 or info["mixte_avec"]):
                partial.append(rec)
        nxt = (doc.get("links") or {}).get("next")
        url = nxt.get("href") if isinstance(nxt, dict) else nxt
        pages += 1
        time.sleep(0.5)
        if pages % 5 == 0:
            print(f"  page {pages} : {total} lues, {len(kept)} en T2, {len(partial)} à Na partiel ou mixte", flush=True)
    DATA.mkdir(exist_ok=True)
    (DATA / "cod_na_T2_anions.json").write_text(json.dumps(kept, ensure_ascii=False, indent=0), encoding="utf-8")
    (DATA / "cod_na_partiel.json").write_text(json.dumps(partial, ensure_ascii=False, indent=1), encoding="utf-8")
    print(f"fin : {pages} pages, {total} lues, {len(kept)} en T2, {len(partial)} à Na partiel ou mixte ; reste à lire : {bool(url)}")


if __name__ == "__main__":
    main()
