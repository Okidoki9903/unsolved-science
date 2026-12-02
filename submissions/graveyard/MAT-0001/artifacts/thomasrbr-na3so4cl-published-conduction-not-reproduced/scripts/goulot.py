"""Goulot géométrique des sauts de Na : le contrôle à faire AVANT la BVSE (leçon de la fiche 003).

Pour chaque structure, Na retiré :
  - rayon libre en tout point = min sur les anions de (distance − rayon de l'anion) ; les points à moins de 2,4 Å d'un cation de charpente sont interdits ;
  - pour chaque paire de sites de Na distants de 1 à 6 Å : goulot = plus grand rayon libre r tel que les deux sites soient reliés par une région de rayon libre ≥ r
    (meilleur chemin, courbe comprise ; grille périodique, pas ≈ 0,15 Å, niveaux de 0,02 Å) ;
  - par site : meilleur saut et deuxième meilleur saut (il faut deux sorties pour percoler).
Sortie : rayon libre médian sur les sites, médianes du meilleur et du deuxième meilleur goulot, et la distance Na–anion correspondante (goulot + rayon de l'anion majoritaire).
Rayons de Shannon (coordinence 6) [de mémoire, valeurs usuelles] : F 1,33 ; O 1,40 ; Cl 1,81 ; Br 1,96 ; I 2,20 ; S²⁻ 1,84 ; Se²⁻ 1,98. Na⁺ : 1,02.
S et Se ne sont comptés comme anions que si la structure ne contient pas d'oxygène (sinon ce sont des cations de polyanion).
Usage : python goulot.py <cif> [<cif> ...] [--json sortie.json]
CPU léger (numpy, scipy, pymatgen) ; aucune énergie.
"""
from __future__ import annotations

import json
import pathlib
import sys
import warnings

import numpy as np
from scipy import ndimage
from scipy.spatial import cKDTree

warnings.filterwarnings("ignore")
from pymatgen.core import Structure  # noqa: E402

R_AN = {"F": 1.33, "O": 1.40, "Cl": 1.81, "Br": 1.96, "I": 2.20, "S": 1.84, "Se": 1.98, "N": 1.46}
R_CAT_EXCL = 2.4
PAS = 0.15


def label_periodic(mask: np.ndarray, st) -> np.ndarray:
    lab, n = ndimage.label(mask, structure=st)
    parent = np.arange(n + 1)

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for ax in range(3):
        f0 = np.take(lab, 0, axis=ax).ravel()
        f1 = np.take(lab, -1, axis=ax).ravel()
        ok = (f0 > 0) & (f1 > 0)
        for u, v in set(zip(f0[ok], f1[ok])):
            ru, rv = find(u), find(v)
            if ru != rv:
                parent[ru] = rv
    roots = np.array([find(i) for i in range(n + 1)])
    return roots[lab]


def analyse(path: str) -> dict:
    return analyse_structure(Structure.from_file(path), pathlib.Path(path).name)


def analyse_structure(st: Structure, nom: str) -> dict:
    st = st.copy()
    st.remove_oxidation_states()
    rep = [max(1, int(np.ceil(8.0 / x))) for x in st.lattice.abc]
    st.make_supercell(rep)
    syms = [s.specie.symbol for s in st]
    has_o = "O" in syms
    anions = [i for i, s in enumerate(syms) if s in ("F", "O", "Cl", "Br", "I", "N") or (s in ("S", "Se") and not has_o)]
    na = [i for i, s in enumerate(syms) if s == "Na"]
    cations = [i for i, s in enumerate(syms) if s != "Na" and i not in set(anions)]
    lat = st.lattice
    n = [max(8, int(round(x / PAS))) for x in lat.abc]
    fx = np.stack(np.meshgrid(*[np.arange(k) / k for k in n], indexing="ij"), axis=-1).reshape(-1, 3)
    cart = fx @ lat.matrix
    shifts = np.array([[i, j, k] for i in (-1, 0, 1) for j in (-1, 0, 1) for k in (-1, 0, 1)]) @ lat.matrix

    def images(idx):
        c = st.cart_coords[idx]
        return (c[None, :, :] + shifts[:, None, :]).reshape(-1, 3)

    libre = np.full(len(cart), np.inf)
    for sym in sorted({syms[i] for i in anions}):
        idx = [i for i in anions if syms[i] == sym]
        d, _ = cKDTree(images(idx)).query(cart)
        libre = np.minimum(libre, d - R_AN[sym])
    if cations:
        dc, _ = cKDTree(images(cations)).query(cart)
        libre[dc < R_CAT_EXCL] = -9.0
    grid = libre.reshape(n)
    gi = [tuple(int(round(f * k)) % k for f, k in zip(st[i].frac_coords % 1.0, n)) for i in na]
    r_site = np.array([grid[g] for g in gi])
    # paires de sites voisins
    dm = st.distance_matrix[np.ix_(na, na)]
    pairs = [(a, b) for a in range(len(na)) for b in range(a + 1, len(na)) if 1.0 < dm[a, b] <= 6.0]
    col = {p: None for p in pairs}
    stt = ndimage.generate_binary_structure(3, 1)
    top = float(np.floor(r_site.max() / 0.02) * 0.02)
    for r in np.arange(top, -0.4, -0.02):
        reste = [p for p in pairs if col[p] is None]
        if not reste:
            break
        lab = label_periodic(grid >= r, stt)
        for a, b in reste:
            la, lb = lab[gi[a]], lab[gi[b]]
            if la and la == lb:
                col[(a, b)] = float(r)
    par_site = [[] for _ in na]
    for (a, b), r in col.items():
        if r is not None:
            par_site[a].append(r)
            par_site[b].append(r)
    best = [max(v) if v else np.nan for v in par_site]
    second = [sorted(v)[-2] if len(v) > 1 else np.nan for v in par_site]
    maj = max({syms[i] for i in anions}, key=lambda s: sum(1 for i in anions if syms[i] == s))
    return {"fichier": nom, "formule": st.composition.reduced_formula, "anion": maj, "n_Na": len(na), "n_paires": len(pairs),
            "rayon_libre_site_median": round(float(np.median(r_site)), 2),
            "goulot_meilleur_median": round(float(np.nanmedian(best)), 2), "goulot_deuxieme_median": round(float(np.nanmedian(second)), 2),
            "goulot_max": round(float(np.nanmax(best)), 2),
            "d_Na_anion_au_col_meilleur": round(float(np.nanmedian(best)) + R_AN[maj], 2),
            "d_Na_anion_au_col_deuxieme": round(float(np.nanmedian(second)) + R_AN[maj], 2)}


def main() -> None:
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    out = []
    jpath = sys.argv[sys.argv.index("--json") + 1] if "--json" in sys.argv else None
    if jpath in args:
        args.remove(jpath)
    for p in args:
        try:
            r = analyse(p)
        except Exception as exc:  # noqa: BLE001
            r = {"fichier": pathlib.Path(p).name, "erreur": f"{type(exc).__name__}: {exc}"}
        out.append(r)
        if "erreur" in r:
            print(f"{r['fichier']:46s} ERREUR {r['erreur']}", flush=True)
        else:
            print(f"{r['fichier'][:46]:46s} {r['formule'][:16]:16s} {r['anion']:2s} Na {r['n_Na']:3d} | site {r['rayon_libre_site_median']:5.2f} | goulot meilleur {r['goulot_meilleur_median']:5.2f} "
                  f"(Na–{r['anion']} {r['d_Na_anion_au_col_meilleur']:.2f} Å) | deuxième {r['goulot_deuxieme_median']:5.2f} (Na–{r['anion']} {r['d_Na_anion_au_col_deuxieme']:.2f} Å)", flush=True)
    if jpath:
        pathlib.Path(jpath).write_text(json.dumps(out, ensure_ascii=False, indent=1), encoding="utf-8")


if __name__ == "__main__":
    main()
