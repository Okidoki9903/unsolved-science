"""Seconde passe sur data/cod_na_partiel.json : vraie lacune de Na, ou simple substitution / position dédoublée ?

COD représente un site mixte (Na, K) comme deux « sites » au même endroit, chacun d'occupation < 1, et laisse la formule vide
pour les structures désordonnées. On récupère donc positions et occupations, puis :
  - composition = somme des occupations par élément (formule recalculée) ;
  - on regroupe les sites portant Na à moins de 1,2 Å les uns des autres (positions dédoublées), images périodiques comprises,
    et on y ajoute les autres cations au même endroit (< 0,3 Å) ;
  - un groupe est « lacunaire » si son occupation totale (Na + autres) est < 0,95.
Sortie : data/cod_na_detail.json. Classes limitées par défaut aux halogénures et sulfates (les seules compatibles 4 V).
Usage : python cod_detail.py [--toutes | --oxydes | --ion K | --entree fichier.json --sortie fichier.json]
"""
from __future__ import annotations

import collections
import os
import itertools
import json
import pathlib
import sys
import time
import urllib.parse

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from optimade_query import PROVIDERS, get  # noqa: E402

DATA = pathlib.Path(__file__).resolve().parent.parent / "data"
FIELDS = "species,species_at_sites,cartesian_site_positions,lattice_vectors,chemical_formula_descriptive,_cod_sg,_cod_title,_cod_year,_cod_doi"


def classe(els: set) -> str:
    if "H" in els:
        return "hydrate/H"
    if not els & {"O", "S", "Se", "N", "P"}:
        return "halogénure"
    if {"S", "O"} <= els and not els & {"Si", "P", "Al"}:
        return "sulfate"
    if "O" not in els:
        return "sulfure/séléniure/nitrure"
    return "oxyde autre"


def analyse(at: dict, ion: str = "Na") -> dict:
    species = {s["name"]: s for s in at["species"]}
    pos = np.array(at["cartesian_site_positions"], dtype=float)
    lat = np.array(at["lattice_vectors"], dtype=float)
    comp = collections.Counter()
    occ_na, occ_autres = [], []
    for name in at["species_at_sites"]:
        s = species[name]
        conc = s.get("concentration") or [1.0] * len(s["chemical_symbols"])
        d = collections.Counter()
        for sym, c in zip(s["chemical_symbols"], conc):
            if sym not in ("vacancy", "X"):
                comp[sym] += c
                d[sym] += c
        occ_na.append(d.get(ion, 0.0))
        occ_autres.append(sum(v for k, v in d.items() if k != ion))
    occ_na, occ_autres = np.array(occ_na), np.array(occ_autres)
    idx_na = np.where(occ_na > 0)[0]
    shifts = np.array(list(itertools.product((-1, 0, 1), repeat=3))) @ lat

    def dmin(i: int, j: int) -> float:
        return float(np.min(np.linalg.norm(pos[i] - pos[j] + shifts, axis=1)))

    # regroupement des sites de Na proches (positions dédoublées)
    parent = {i: i for i in idx_na}

    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for a, b in itertools.combinations(idx_na, 2):
        if dmin(a, b) < 1.2:
            parent[find(a)] = find(b)
    groupes = collections.defaultdict(list)
    for i in idx_na:
        groupes[find(i)].append(i)
    cations_autres = [j for j in range(len(pos)) if occ_na[j] == 0 and occ_autres[j] > 0 and occ_autres[j] < 0.999]
    occs = []
    for g in groupes.values():
        tot = float(sum(occ_na[i] + occ_autres[i] for i in g))
        for j in cations_autres:  # autre espèce partielle posée au même endroit (site mixte écrit en deux sites)
            if any(dmin(i, j) < 0.3 for i in g):
                tot += float(occ_autres[j])
        occs.append(tot)
    occs = np.array(occs)
    n_na = float(occ_na.sum())
    lac = occs < 0.95
    g = np.gcd.reduce(np.round(np.array(list(comp.values())) * 1000).astype(int)) / 1000 if comp else 1
    formule = " ".join(f"{k}{round(v / max(comp.get(ion, 1), 1e-9) * 1, 3):g}" for k, v in sorted(comp.items()))
    return {"formule_par_Na": formule, "n_Na": round(n_na, 2), "n_groupes_Na": len(occs), "groupes_lacunaires": int(lac.sum()),
            "sites_vides_equiv": round(float((1 - occs[lac]).sum()), 2), "occ_groupe_min": round(float(occs.min()), 2) if len(occs) else None,
            "occ_groupe_max": round(float(occs.max()), 2) if len(occs) else None,
            "rapport_sites_sur_Na": round(len(occs) / n_na, 2) if n_na else None}


def main() -> None:
    toutes = "--toutes" in sys.argv
    ion = sys.argv[sys.argv.index("--ion") + 1] if "--ion" in sys.argv else "Na"  # autre cation monovalent : fichiers cod_<ion>_partiel.json
    entree = sys.argv[sys.argv.index("--entree") + 1] if "--entree" in sys.argv else ("cod_na_partiel.json" if ion == "Na" else f"cod_{ion}_partiel.json")
    recs = json.loads((DATA / entree).read_text(encoding="utf-8"))
    if "--entree" in sys.argv:
        toutes = True
    if ion != "Na":
        toutes = True
    oxydes = "--oxydes" in sys.argv  # seulement la classe « oxyde autre » (oxyhalogénures, fluorophosphates, silicates chlorés…)
    cible = [r for r in recs if toutes or classe(set(r["elements"])) in (("oxyde autre",) if oxydes else ("halogénure", "sulfate"))]
    print(len(cible), "entrées à détailler", flush=True)
    out = []
    for k in range(0, len(cible), 10):
        lot = cible[k:k + 10]
        flt = " OR ".join(f'id="{r["id"]}"' for r in lot)
        url = f"{os.environ.get('COD_BASE', PROVIDERS['cod'])}?filter={urllib.parse.quote(flt)}&page_limit=10&response_fields={FIELDS}"
        for essai in range(5):  # le serveur coupe parfois la connexion : attendre et reprendre
            try:
                doc = get(url, tries=3, timeout=120)
                break
            except RuntimeError as exc:
                print(f"  coupure ({exc}), nouvel essai dans 20 s", flush=True)
                time.sleep(20)
        else:
            raise SystemExit("serveur injoignable")
        par_id = {e["id"]: e["attributes"] for e in doc.get("data") or []}
        for r in lot:
            at = par_id.get(r["id"])
            if not at:
                out.append({**r, "erreur": "absent de la réponse"})
                continue
            try:
                out.append({**r, "classe": classe(set(r["elements"])), "descriptive": at.get("chemical_formula_descriptive"), **analyse(at, ion)})
            except Exception as exc:  # noqa: BLE001
                out.append({**r, "erreur": f"{type(exc).__name__}: {exc}"})
        time.sleep(0.5)
        print(f"  {min(k + 10, len(cible))} / {len(cible)}", flush=True)
    nom = sys.argv[sys.argv.index("--sortie") + 1] if "--sortie" in sys.argv else f"cod_{ion}_detail.json" if ion != "Na" else "cod_na_detail_oxydes.json" if oxydes else ("cod_na_detail_toutes.json" if toutes else "cod_na_detail.json")
    (DATA / nom).write_text(json.dumps(out, ensure_ascii=False, indent=1), encoding="utf-8")
    print("écrit", DATA / nom)


if __name__ == "__main__":
    main()
