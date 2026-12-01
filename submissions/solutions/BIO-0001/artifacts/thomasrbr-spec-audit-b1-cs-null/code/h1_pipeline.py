"""Pipeline H1 / H2 (hypotheses.md). Exécution sous WSL (.venv-wsl).

Sous-commandes :
  disorder   metapredict sur les séquences PeptoneDB-CS (séquence seule)          -> data/sets/metapredict.json
  cohort     cohortes (a) H1 et (b) variante B1, clusters, DEV/CONFIRM            -> data/sets/split.json
  score      grandeurs, contrôles et verdict sur une partie (DEV ou CONFIRM)      -> results/cycle1/<part>/
  freeze     gèle code + paramètres DEV (hashes)                                   -> results/cycle1/FREEZE

Conventions (identiques à PeptoneBench, commit 4395d3c4) :
  label = entryID_stID_assemID_entityID ; CS expérimentaux = boucle Atom_chem_shift filtrée sur
  (Entity_assembly_ID, Entity_ID, Assigned_chem_shift_list_ID) ; numérotation 1-based commune
  (Seq_ID BMRB = resSeq des prédictions = position POTENCI) ; contrôle Comp_ID / séquence.
Les CSV `PeptoneDB-CS-expt` contiennent tous les conformères (le filtre de physicalité de PeptoneBench
est appliqué au moment du benchmark par poids NaN, run_benchmark.py) : « sans filtre » conforme à H1.

Écarts appliqués : É5 (2 résidus à chaque extrémité), É6 (interprétations de code, voir hypotheses.md).
Corrections de la revue de code du sceptique : A1-A5, F1-F7 (reports/fable-sceptique/revue_code_avant_DEV.md).
"""
import argparse
import csv
import datetime
import hashlib
import json
import math
import random
import sys
from collections import defaultdict
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
SETS = ROOT / "data" / "sets"
PDB_CS = ROOT / "data" / "peptonedb" / "PeptoneDB-CS"
PRED = ROOT / "data" / "predictions" / "Predictions" / "PeptoneDB-CS-expt"
OUT = ROOT / "results" / "cycle1"
POTENCI_DIR = ROOT / "third_party" / "POTENCI"
POTENCI_TRAIN = ROOT / "data" / "blacklist" / "potenci_training_bmrb.txt"
GENERATORS = ["bioemu", "peptron", "idp-o", "esmflow", "alphafold", "boltz2", "esmfold",
              "boltz1x", "idpfold", "idpgan", "idpsam", "peptron-base"]
PRIMARY = "bioemu"
PREDICTORS = {"UCB": "UCBshift", "SPARTA": "Sparta+"}
EXCL_AA = set("GCH")
THREE = {"ALA": "A", "ARG": "R", "ASN": "N", "ASP": "D", "CYS": "C", "GLN": "Q", "GLU": "E", "GLY": "G",
         "HIS": "H", "ILE": "I", "LEU": "L", "LYS": "K", "MET": "M", "PHE": "F", "PRO": "P", "SER": "S",
         "THR": "T", "TRP": "W", "TYR": "Y", "VAL": "V"}
N_BOOT = 10000
SEED = 20261201


# ---------------------------------------------------------------- utilitaires
def sha256_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def load_cs_table():
    rows = list(csv.DictReader(open(PDB_CS / "PeptoneDB-CS.csv", encoding="utf-8")))
    return {r["label"]: r for r in rows}


def fisher(r):
    r = max(min(r, 0.999999), -0.999999)
    return 0.5 * math.log((1 + r) / (1 - r))


def inv_fisher(z):
    return math.tanh(z)


def finite_pair(x, y):
    x, y = np.asarray(x, float), np.asarray(y, float)
    m = np.isfinite(x) & np.isfinite(y)
    return x[m], y[m]


def pearson(x, y):
    x, y = finite_pair(x, y)
    if len(x) < 3 or x.std() == 0 or y.std() == 0:
        return None
    return float(np.corrcoef(x, y)[0, 1])


def boot_idx(n, seed):
    return np.random.default_rng(seed).integers(0, n, size=(N_BOOT, n))


# ---------------------------------------------------------------- 1. désordre
def cmd_disorder(args):
    import metapredict as meta
    tab = load_cs_table()
    res = {"metapredict_version": getattr(meta, "__version__", "?"), "network": args.network, "scores": {}}
    for lab, r in tab.items():
        seq = r["sequence"].strip().upper()
        sc = [float(x) for x in meta.predict_disorder(seq, version=args.network)]
        res["scores"][lab] = {"mean": float(np.mean(sc)), "frac_ge_0.5": float(np.mean(np.array(sc) >= 0.5))}
    (SETS / "metapredict.json").write_text(json.dumps(res, indent=1))
    print(len(res["scores"]), "séquences ; réseau", args.network, "; version", res["metapredict_version"])


# ---------------------------------------------------------------- 2. cohortes et partage
def cmd_cohort(args):
    if (OUT / "DEV" / "summary.json").exists():
        sys.exit("REFUS : DEV a déjà été lu ; split.json ne doit plus être régénéré.")
    neg = json.loads((ROOT / "results" / "sim" / "negative_control.json").read_text())["meta"]
    if neg.get("verdict") != "OK":
        sys.exit(f"REFUS : témoin négatif du regroupement non OK ({neg.get('verdict')}).")
    tab = load_cs_table()
    mp = json.loads((SETS / "metapredict.json").read_text())["scores"]
    clus = json.loads((ROOT / "results" / "sim" / "clusters.json").read_text())["clusters"]
    comp_of = {m: sorted(c)[0] for c in clus for m in c}
    bl_comps = {comp_of[m] for m in comp_of if m.startswith(("CALVADOS3|", "INTEG|"))}
    entries, counts = [], defaultdict(int)
    for lab, r in tab.items():
        L = int(r["length"])
        try:
            pH = float(r["pH"])
        except ValueError:
            pH = float("nan")
        base_ok = (20 <= L <= 380) and (4 <= pH <= 9)
        in_a = base_ok and mp[lab]["mean"] >= 0.5
        in_b = base_ok and L >= 30 and mp[lab]["frac_ge_0.5"] >= 0.70
        counts["total"] += 1
        counts["base (20-380, pH 4-9)"] += base_ok
        counts["cohorte a (H1)"] += in_a
        counts["cohorte b (variante B1)"] += in_b
        if not (in_a or in_b):
            continue
        cid = comp_of["PDBCS|" + lab]
        entries.append({"label": lab, "cluster": cid, "in_a": in_a, "in_b": in_b,
                        "blacklist_cluster": cid in bl_comps})
    part = {c: ("CONFIRM" if int(hashlib.sha256(c.encode()).hexdigest(), 16) % 2 else "DEV")
            for c in sorted({x["cluster"] for x in entries})}
    for x in entries:
        x["part"] = part[x["cluster"]]
    a = [x for x in entries if x["in_a"]]
    confirm = sorted(x["label"] for x in entries if x["part"] == "CONFIRM")
    summary = {"counts": dict(counts),
               "a_clusters_DEV": len({x["cluster"] for x in a if x["part"] == "DEV"}),
               "a_clusters_CONFIRM": len({x["cluster"] for x in a if x["part"] == "CONFIRM"}),
               "a_n_DEV": sum(x["part"] == "DEV" for x in a), "a_n_CONFIRM": sum(x["part"] == "CONFIRM" for x in a),
               "b_n_DEV": sum(x["in_b"] and x["part"] == "DEV" for x in entries),
               "b_n_CONFIRM": sum(x["in_b"] and x["part"] == "CONFIRM" for x in entries),
               "sha256_confirm_labels": hashlib.sha256("\n".join(confirm).encode()).hexdigest(),
               "sha256_clusters_json": sha256_file(ROOT / "results" / "sim" / "clusters.json")}
    summary["stop_rule_lt40_confirm_clusters"] = summary["a_clusters_CONFIRM"] < 40
    (SETS / "split.json").write_text(json.dumps({"summary": summary, "entries": entries}, indent=1))
    print(json.dumps(summary, indent=1))


# ---------------------------------------------------------------- 3. lecture des données
def read_exp_cs(label):
    import pynmrstar
    entry_id, st, assem, ent = label.split("_")
    e = pynmrstar.Entry.from_file(str(PDB_CS / "bmrb-data" / f"bmr{entry_id}_3.str"))
    cs, comp = {}, {}
    for loop in e.get_loops_by_category("Atom_chem_shift"):
        for a, en, lst, cmp, seq, atom, val in loop.get_tag(
                ["Entity_assembly_ID", "Entity_ID", "Assigned_chem_shift_list_ID", "Comp_ID", "Seq_ID", "Atom_ID", "Val"]):
            if a == assem and en == ent and lst == st:
                try:
                    v, i = float(val), int(seq)
                except ValueError:
                    continue
                if v > 0 and atom in ("CA", "CB", "C"):
                    cs[(i, atom)] = v
                    comp[i] = cmp
    return cs, comp


_potenci = None


def potenci(seq, T, pH, I):
    global _potenci
    if _potenci is None:
        # Le script officiel appelle main() sans garde __main__ en dernière ligne : on charge le source
        # sans cet appel (code identique par ailleurs) et on exécute dans un module dédié.
        import types
        src = (POTENCI_DIR / "potenci.py3").read_text(encoding="utf-8")
        lines = src.rstrip().splitlines()
        assert lines[-1].strip() == "main()", "fin de potenci.py3 inattendue"
        mod = types.ModuleType("potenci_official")
        mod.__file__ = str(POTENCI_DIR / "potenci.py3")
        exec(compile("\n".join(lines[:-1]) + "\n", mod.__file__, "exec"), mod.__dict__)
        # Cache pKa du script officiel non porté en Python 3 (open(False) lit stdin ; string.atoi absent) :
        # on le neutralise, les pKa sont donc toujours recalculés depuis la séquence (calcul inchangé).
        mod.read_csv_pkaoutput = lambda *a, **k: None
        mod.write_csv_pkaoutput = lambda *a, **k: None
        _potenci = mod
    d = _potenci.getpredshifts(seq, T, pH, I, pkacsvfile=None)
    return {(k[0], kk): vv for k, v in d.items() for kk, vv in v.items()}


def read_gen(gen, predictor, label):
    p = PRED / gen / f"{PREDICTORS[predictor]}-{label}.csv"
    if not p.exists():
        return None
    import pandas as pd
    return pd.read_csv(p, index_col=[0, 1])  # lignes (resSeq, name), colonnes = conformères


def gen_values(df, idx, atom):
    """Tableau (n_res, n_conf) ; NaN pour un résidu absent du CSV."""
    rows = []
    for i in idx:
        try:
            rows.append(df.loc[(i, atom)].to_numpy(dtype=float))
        except KeyError:
            rows.append(None)
    n = max((len(r) for r in rows if r is not None), default=0)
    return np.array([r if r is not None else np.full(n, np.nan) for r in rows]) if n else None


# ---------------------------------------------------------------- 4. grandeurs par protéine
def per_residue(label, row, gens, preds):
    seq = row["sequence"].strip().upper()
    L = len(seq)
    T, pH, I = float(row["temperature"]), float(row["pH"]), float(row["ionic_strength(M)"])
    exp, comp = read_exp_cs(label)
    rc = potenci(seq, T, pH, I)
    rc_std = potenci(seq, 298.0, 7.0, 0.1)
    n_comp_mismatch = 0
    res = []          # résidus de H1
    nuc = {"CA": [], "CB": []}  # résidus de H2, par noyau (A3)
    for i in range(3, L - 1):  # É5 : exclut 2 résidus à chaque extrémité (positions 1, 2, L-1, L)
        aa = seq[i - 1]
        if i in comp and THREE.get(comp[i]) != aa:
            n_comp_mismatch += 1
            continue
        for at in ("CA", "CB"):
            if (i, at) in exp and (i, at) in rc and abs(exp[(i, at)] - rc[(i, at)]) <= 8:
                nuc[at].append((i, exp[(i, at)] - rc[(i, at)]))
        if aa in EXCL_AA or (i < L and seq[i] == "P"):
            continue
        if (i, "CA") not in exp or (i, "CB") not in exp or (i, "CA") not in rc or (i, "CB") not in rc:
            continue
        d_exp = (exp[(i, "CA")] - exp[(i, "CB")]) - (rc[(i, "CA")] - rc[(i, "CB")])
        if abs(d_exp) > 8:
            continue
        res.append({"i": i, "aa": aa, "prev": seq[i - 2], "next": seq[i] if i < L else "-",
                    "d_exp": d_exp,
                    "d_exp_std": (exp[(i, "CA")] - exp[(i, "CB")]) - (rc_std[(i, "CA")] - rc_std[(i, "CB")]),
                    "ca_exp_sec": exp[(i, "CA")] - rc[(i, "CA")],
                    "c_sec": (exp[(i, "C")] - rc[(i, "C")]) if (i, "C") in exp and (i, "C") in rc else None})
    out = {"label": label, "L": L, "residues": res, "nuc": nuc, "gen": {}, "n_comp_mismatch": n_comp_mismatch,
           "T": T, "I": I, "missing_gen_residues": {}}
    idx = [r["i"] for r in res]
    for g in gens:
        for p in preds:
            df = read_gen(g, p, label)
            if df is None:
                continue
            ca, cb = gen_values(df, idx, "CA"), gen_values(df, idx, "CB")
            if ca is None or cb is None:
                continue
            diff = ca - cb
            out["missing_gen_residues"][f"{g}|{p}"] = int(np.isnan(diff).all(axis=1).sum())
            entry = {"diff_mean": np.nanmean(diff, axis=1), "diff_conf": diff,
                     "ca_mean": np.nanmean(ca, axis=1)}
            for at in ("CA", "CB"):
                ii = [i for i, _ in nuc[at]]
                v = gen_values(df, ii, at)
                entry[f"sec_{at}"] = (np.nanmean(v, axis=1) - np.array([rc[(i, at)] for i in ii])) if v is not None and len(ii) else np.array([])
            out["gen"][(g, p)] = entry
    return out


# ---------------------------------------------------------------- 5. statistiques
def cluster_mean_rho(per_prot, clusters, seed=SEED):
    byc = defaultdict(list)
    for lab, r in per_prot.items():
        if r is not None and np.isfinite(r):
            byc[clusters[lab]].append(fisher(r))
    if not byc:
        return None
    keys = sorted(byc)
    zc = np.array([np.mean(byc[k]) for k in keys])
    boots = zc[boot_idx(len(zc), seed)].mean(axis=1)
    return {"rho": inv_fisher(float(zc.mean())),
            "ci95": [inv_fisher(float(np.percentile(boots, 2.5))), inv_fisher(float(np.percentile(boots, 97.5)))],
            "p_one_sided_le0": float(np.mean(boots <= 0)),
            "n_clusters": int(len(zc)), "sd_z_cluster": float(zc.std(ddof=1)) if len(zc) > 1 else None,
            "_z_by_cluster": dict(zip(keys, zc.tolist()))}


def paired_rho_diff(a, b, seed=SEED):
    """Différence de rho (échelle de Fisher) appariée par cluster entre deux résultats cluster_mean_rho."""
    if not a or not b:
        return None
    ks = sorted(set(a["_z_by_cluster"]) & set(b["_z_by_cluster"]))
    d = np.array([a["_z_by_cluster"][k] - b["_z_by_cluster"][k] for k in ks])
    bo = d[boot_idx(len(d), seed)].mean(axis=1)
    za = np.mean([a["_z_by_cluster"][k] for k in ks]); zb = np.mean([b["_z_by_cluster"][k] for k in ks])
    return {"rho_a_minus_rho_b": inv_fisher(za) - inv_fisher(zb), "z_diff": float(d.mean()),
            "ci95_z": [float(np.percentile(bo, 2.5)), float(np.percentile(bo, 97.5))], "n_clusters": len(ks)}


def boot_rate(flags_by_cluster, seed=SEED):
    keys = sorted(flags_by_cluster)
    v = np.array([np.mean(flags_by_cluster[k]) for k in keys])
    b = v[boot_idx(len(v), seed)].mean(axis=1)
    return {"rate": float(v.mean()), "ci95": [float(np.percentile(b, 2.5)), float(np.percentile(b, 97.5))],
            "n_clusters": int(len(v))}


def strip(d):
    if isinstance(d, dict):
        return {k: strip(v) for k, v in d.items() if not str(k).startswith("_")}
    return d


def holm(pvals):
    items = sorted(pvals.items(), key=lambda kv: kv[1])
    m, out, running = len(items), {}, 0.0
    for k, (name, p) in enumerate(items):
        running = max(running, min(1.0, (m - k) * p))
        out[name] = {"p": p, "p_holm": running}
    return out


# ---------------------------------------------------------------- 6. gel
FROZEN_FILES = ["code/h1_pipeline.py", "code/simsearch.py", "third_party/POTENCI/potenci.py3",
                "requirements-wsl.lock", "data/sets/split.json", "data/sets/metapredict.json",
                "results/sim/clusters.json", "results/cycle1/DEV/restype_reference.json",
                "results/cycle1/DEV/c4_coefficients.json", "results/cycle1/DEV/shrink.json"]


def cmd_freeze(args):
    dev = json.loads((OUT / "DEV" / "summary.json").read_text())
    fz = {"date": datetime.datetime.now().isoformat(timespec="seconds"),
          "all_generators": dev["all_generators"],
          "hashes": {f: sha256_file(ROOT / f) for f in FROZEN_FILES}}
    if POTENCI_TRAIN.exists():
        fz["hashes"][str(POTENCI_TRAIN.relative_to(ROOT))] = sha256_file(POTENCI_TRAIN)
    (OUT / "FREEZE").write_text(json.dumps(fz, indent=1))
    print(json.dumps(fz, indent=1))


def check_freeze():
    freeze = OUT / "FREEZE"
    if not freeze.exists():
        sys.exit("REFUS : CONFIRM verrouillé (results/cycle1/FREEZE absent).")
    fz = json.loads(freeze.read_text())
    for f, h in fz["hashes"].items():
        if sha256_file(ROOT / f) != h:
            sys.exit(f"REFUS : {f} a changé depuis le gel.")
    if (OUT / "CONFIRM" / "summary.json").exists():
        sys.exit("REFUS : CONFIRM a déjà été lu (summary.json présent).")
    return fz


# ---------------------------------------------------------------- 7. score
def cmd_score(args):
    part = args.part
    all_gens = args.all_generators
    rehearsal = args.rehearsal  # branche CONFIRM exécutée sur DEV avec paramètres gelés, sans réécriture
    if rehearsal and part != "DEV":
        sys.exit("--rehearsal ne s'utilise qu'avec --part DEV")
    if rehearsal:
        all_gens = json.loads((OUT / "FREEZE").read_text())["all_generators"] if (OUT / "FREEZE").exists() else all_gens
    if part == "CONFIRM":
        fz = check_freeze()
        all_gens = fz["all_generators"]
        OUT.mkdir(parents=True, exist_ok=True)
        with open(OUT / "CONFIRM_ATTEMPTS.log", "a") as f:  # F3 : trace avant toute lecture de CS
            f.write(f"{datetime.datetime.now().isoformat(timespec='seconds')} code={sha256_file(Path(__file__))}\n")
    tab = load_cs_table()
    split = json.loads((SETS / "split.json").read_text())
    entries = [x for x in split["entries"] if x["part"] == part]
    gens = GENERATORS if all_gens else [PRIMARY]
    data = {}
    for k, x in enumerate(entries):
        data[x["label"]] = per_residue(x["label"], tab[x["label"]], gens, list(PREDICTORS))
        if (k + 1) % 25 == 0:
            print(f"{k + 1}/{len(entries)}", flush=True)
    meta = {x["label"]: dict(x) for x in entries}
    # F1 : drapeau « entraînement POTENCI » calculé ici (liste table S1, Nielsen & Mulder 2018), couvert par FREEZE
    potenci_train = set(POTENCI_TRAIN.read_text().split()) if POTENCI_TRAIN.exists() else None
    for l in meta:
        meta[l]["potenci_training"] = (l.split("_")[0] in potenci_train) if potenci_train is not None else None
    A = sorted(l for l in data if meta[l]["in_a"] and len(data[l]["residues"]) >= 20)  # cohorte de H1
    clusters = {l: meta[l]["cluster"] for l in data}
    write_params = (part == "DEV" and not rehearsal)
    outdir = OUT / ("DEV_rehearsal" if rehearsal else part)
    outdir.mkdir(parents=True, exist_ok=True)
    rng_c1, rng_c2 = random.Random(SEED + 1), random.Random(SEED + 2)

    # --- référence interne par type de résidu (DEV, gelée)
    ref_path = OUT / "DEV" / "restype_reference.json"
    if write_params:
        ref = {}
        for g in gens:
            for p in PREDICTORS:
                acc, acc_ca = defaultdict(list), defaultdict(list)
                for l in A:
                    G = data[l]["gen"].get((g, p))
                    if G is None:
                        continue
                    for r, v, w in zip(data[l]["residues"], G["diff_mean"], G["ca_mean"]):
                        if np.isfinite(v):
                            acc[r["aa"]].append(float(v))
                        if np.isfinite(w):
                            acc_ca[r["aa"]].append(float(w))
                ref[f"{g}|{p}"] = {aa: float(np.mean(v)) for aa, v in acc.items()}
                ref[f"{g}|{p}|CA"] = {aa: float(np.mean(v)) for aa, v in acc_ca.items()}
        ref_path.write_text(json.dumps(ref, indent=1))
    ref = json.loads(ref_path.read_text())
    n_excl_restype = defaultdict(set)

    def d_mod(l, g, p, conf=None):
        G = data[l]["gen"].get((g, p))
        if G is None:
            return None
        rr = ref.get(f"{g}|{p}", {})
        base = G["diff_mean"] if conf is None else G["diff_conf"][:, conf]
        out = []
        for r, v in zip(data[l]["residues"], base):
            if r["aa"] not in rr:  # F7 : type absent de DEV -> résidu exclu (NaN), compté
                n_excl_restype[f"{g}|{p}"].add((l, r["i"]))
                out.append(np.nan)
            else:
                out.append(v - rr[r["aa"]])
        return np.array(out, float)

    def dexp(l, key="d_exp"):
        return np.array([r[key] if r[key] is not None else np.nan for r in data[l]["residues"]], float)

    result = {"part": part, "all_generators": all_gens, "n_proteins_A": len(A),
              "n_clusters_A": len({clusters[l] for l in A}),
              "n_comp_mismatch_total": int(sum(data[l]["n_comp_mismatch"] for l in data))}

    # --- critère principal et variantes
    for g in gens:
        for p in PREDICTORS:
            rho = {l: pearson(dexp(l), d_mod(l, g, p)) for l in A if d_mod(l, g, p) is not None}
            result[f"rho|{g}|{p}"] = cluster_mean_rho(rho, clusters)
            result[f"n_missing_residues|{g}|{p}"] = int(sum(data[l]["missing_gen_residues"].get(f"{g}|{p}", 0) for l in A))
            result[f"n_proteins_without_file|{g}|{p}"] = int(sum((g, p) not in data[l]["gen"] for l in A))

    # --- C4 : contexte de séquence (DEV, gelé)
    c4_path = OUT / "DEV" / "c4_coefficients.json"
    aas = sorted("ACDEFGHIKLMNPQRSTVWY") + ["-"]

    def design(l):
        X = []
        for r in data[l]["residues"]:
            row = np.zeros(3 * len(aas))
            row[aas.index(r["aa"])] = 1
            row[len(aas) + aas.index(r["prev"] if r["prev"] in aas else "-")] = 1
            row[2 * len(aas) + aas.index(r["next"] if r["next"] in aas else "-")] = 1
            X.append(row)
        return np.array(X)

    def fit(ls, ys):
        X = np.vstack([design(l) for l in ls]); y = np.concatenate(ys)
        m = np.isfinite(y)
        return np.linalg.lstsq(X[m], y[m], rcond=None)[0].tolist()

    if write_params:
        coefs = {"exp": fit(A, [dexp(l) for l in A]), "c_sec": fit(A, [dexp(l, "c_sec") for l in A])}
        for g in gens:
            for p in PREDICTORS:
                ls = [l for l in A if d_mod(l, g, p) is not None]
                if ls:
                    coefs[f"{g}|{p}"] = fit(ls, [d_mod(l, g, p) for l in ls])
        c4_path.write_text(json.dumps(coefs))
    coefs = json.loads(c4_path.read_text())

    def resid(l, y, key):
        return y - design(l) @ np.array(coefs[key])

    for g in gens:
        for p in PREDICTORS:
            if f"{g}|{p}" not in coefs:
                continue
            rho = {l: pearson(resid(l, dexp(l), "exp"), resid(l, d_mod(l, g, p), f"{g}|{p}"))
                   for l in A if d_mod(l, g, p) is not None}
            result[f"rho_ctx|{g}|{p}"] = cluster_mean_rho(rho, clusters)

    # --- C1 : décalage circulaire, 20 décalages régulièrement espacés entre 10 et n-10 (É6-1)
    for p in PREDICTORS:
        rho_s = {}
        for l in A:
            dm, de = d_mod(l, PRIMARY, p), dexp(l)
            n = len(de)
            if dm is None or n < 20:
                continue
            ks = sorted(set(np.linspace(10, n - 10, 20).round().astype(int).tolist()))
            vals = [pearson(de, np.roll(dm, k)) for k in ks]
            vals = [v for v in vals if v is not None]
            rho_s[l] = float(np.tanh(np.mean([fisher(v) for v in vals]))) if vals else None
        result[f"C1_rho_shifted|{PRIMARY}|{p}"] = cluster_mean_rho(rho_s, clusters)
        result[f"C1_rho_minus_shifted|{PRIMARY}|{p}"] = paired_rho_diff(result.get(f"rho|{PRIMARY}|{p}"),
                                                                       result[f"C1_rho_shifted|{PRIMARY}|{p}"])
        # É9 : statistique T = fraction des protéines où r0 dépasse les 20 corrélations décalées (mêmes décalages)
        tflags, sums = defaultdict(list), []
        for l in A:
            dm, de = d_mod(l, PRIMARY, p), dexp(l)
            if dm is None:
                continue
            de2, dm2 = finite_pair(de, dm)
            n = len(de2)
            if n < 20:
                continue
            r0 = pearson(de2, dm2)
            ks = sorted(set(np.linspace(10, n - 10, 20).round().astype(int).tolist()))
            rs = [pearson(de2, np.roll(dm2, k)) for k in ks]
            if r0 is None or any(v is None for v in rs):
                continue
            tflags[clusters[l]].append(float(all(r0 > v for v in rs)))
            allr = [pearson(de2, np.roll(dm2, k)) for k in range(n)]
            if all(v is not None for v in allr):
                sums.append(abs(sum(allr)))
        result[f"C1_T_E9|{PRIMARY}|{p}"] = boot_rate(tflags, SEED + 6) if tflags else None
        result[f"C1_identity_max_abs_sum_all_shifts|{PRIMARY}|{p}"] = max(sums) if sums else None

    # --- C2 : conformère unique vs ensemble (skill brut face au nul d = 0) + descriptif rho
    def sse_sst(de, dm, c=1.0):
        de, dm = finite_pair(de, dm)
        return float(np.sum((de - c * dm) ** 2)), float(np.sum(de ** 2)), len(de)

    def skill(de, dm, c=1.0):
        sse, sst, n = sse_sst(de, dm, c)
        return 1 - sse / sst if sst > 0 and n >= 3 else None

    for p in PREDICTORS:
        diffs, drho = defaultdict(list), defaultdict(list)
        for l in A:
            G = data[l]["gen"].get((PRIMARY, p))
            if G is None:
                continue
            k = rng_c2.randrange(G["diff_conf"].shape[1])
            s_ens, s_one = skill(dexp(l), d_mod(l, PRIMARY, p)), skill(dexp(l), d_mod(l, PRIMARY, p, conf=k))
            if s_ens is not None and s_one is not None:
                diffs[clusters[l]].append(s_ens - s_one)
            r_ens, r_one = pearson(dexp(l), d_mod(l, PRIMARY, p)), pearson(dexp(l), d_mod(l, PRIMARY, p, conf=k))
            if r_ens is not None and r_one is not None:
                drho[clusters[l]].append(r_ens - r_one)
        # C2 en rapport des sommes par cluster (É6-6) : skill(ensemble) - skill(conformère unique)
        k2 = random.Random(SEED + 2)
        acc = defaultdict(lambda: [0.0, 0.0, 0.0])  # sse_ens, sse_one, sst
        for l in A:
            G = data[l]["gen"].get((PRIMARY, p))
            if G is None:
                continue
            k = k2.randrange(G["diff_conf"].shape[1])
            se, st, _ = sse_sst(dexp(l), d_mod(l, PRIMARY, p))
            so, _, _ = sse_sst(dexp(l), d_mod(l, PRIMARY, p, conf=k))
            a = acc[clusters[l]]; a[0] += se; a[1] += so; a[2] += st
        ks = sorted(acc)
        M = np.array([acc[k] for k in ks])
        bi = boot_idx(len(ks), SEED + 7)
        val = (M[:, 1].sum() - M[:, 0].sum()) / M[:, 2].sum()
        bv = (M[bi, 1].sum(axis=1) - M[bi, 0].sum(axis=1)) / M[bi, 2].sum(axis=1)
        result[f"C2_skill_ens_minus_single_ratio_of_sums|{PRIMARY}|{p}"] = {
            "value": float(val), "ci95": [float(np.percentile(bv, 2.5)), float(np.percentile(bv, 97.5))]}
        for name, dd in (("C2_skill_ens_minus_single", diffs), ("C2_rho_ens_minus_single", drho)):
            ks = sorted(dd)
            v = np.array([np.mean(dd[k]) for k in ks])
            b = v[boot_idx(len(v), SEED + 3)].mean(axis=1)
            result[f"{name}|{PRIMARY}|{p}"] = {"mean": float(v.mean()),
                                               "ci95": [float(np.percentile(b, 2.5)), float(np.percentile(b, 97.5))]}

    # --- C3 : partenaire de longueur la plus proche hors du cluster (A2, É6-2)
    for p in PREDICTORS:
        rho_p = {}
        for l in A:
            cands = [o for o in A if clusters[o] != clusters[l] and d_mod(o, PRIMARY, p) is not None]
            if not cands:
                continue
            o = min(cands, key=lambda o: (abs(len(data[o]["residues"]) - len(data[l]["residues"])), o))
            dm, de = d_mod(o, PRIMARY, p), dexp(l)
            n = min(len(de), len(dm))
            rho_p[l] = pearson(de[:n], dm[:n])
        result[f"C3_rho_permuted|{PRIMARY}|{p}"] = cluster_mean_rho(rho_p, clusters)

    # --- strate hors recouvrement POTENCI (F1) et strate liste noire (D6)
    for flag in ("potenci_training", "blacklist_cluster"):
        if any(meta[l][flag] is None for l in A):
            result[f"rho_without_{flag}|{PRIMARY}|UCB"] = "NON EVALUABLE (liste absente)"
            continue
        ls = [l for l in A if not meta[l][flag]]
        rho = {l: pearson(dexp(l), d_mod(l, PRIMARY, "UCB")) for l in ls if d_mod(l, PRIMARY, "UCB") is not None}
        result[f"rho_without_{flag}|{PRIMARY}|UCB"] = cluster_mean_rho(rho, clusters)
        result[f"n_with_{flag}"] = int(sum(bool(meta[l][flag]) for l in A))

    # --- secondaires : skill brut et rétréci, rapport des sommes par cluster (É6-6), variance d'échantillonnage soustraite (F5)
    shrink_path = OUT / "DEV" / "shrink.json"
    sh = json.loads(shrink_path.read_text()) if shrink_path.exists() else {}
    pvals = {}
    for g in gens:
        for p in PREDICTORS:
            ls = [l for l in A if d_mod(l, g, p) is not None]
            if not ls:
                continue
            if write_params:
                num = den = 0.0
                for l in ls:
                    de, dm = finite_pair(dexp(l), d_mod(l, g, p))
                    num += float(np.dot(de, dm)); den += float(np.dot(dm, dm))
                sh[f"{g}|{p}"] = num / den if den > 0 else 0.0
            c = sh.get(f"{g}|{p}")
            if c is None:
                continue
            per_c = defaultdict(lambda: [0.0, 0.0, 0.0, 0])  # sse_raw, sse_shrunk_corr, sst, n_prot
            ratios = []
            for l in ls:
                de, dm = dexp(l), d_mod(l, g, p)
                G = data[l]["gen"][(g, p)]
                nconf = G["diff_conf"].shape[1]
                # structure unique (AlphaFold2, ESMFold : 1 conformère) -> pas de variance d'échantillonnage
                var_mean = float(np.nanmean(np.nanvar(G["diff_conf"], axis=1, ddof=1) / nconf)) if nconf >= 2 else 0.0
                s_raw, sst, n = sse_sst(de, dm)
                s_sh, _, _ = sse_sst(de, dm, c)
                s_sh = max(s_sh - n * c ** 2 * var_mean, 0.0)
                acc = per_c[clusters[l]]
                acc[0] += s_raw; acc[1] += s_sh; acc[2] += sst; acc[3] += 1
                if sst > 0:
                    ratios.append(1 - s_sh / sst)
            ks = sorted(per_c)
            M = np.array([[per_c[k][0] / per_c[k][3], per_c[k][1] / per_c[k][3], per_c[k][2] / per_c[k][3]] for k in ks])
            bi = boot_idx(len(ks), SEED + 4)
            sk_raw = 1 - M[:, 0].sum() / M[:, 2].sum()
            sk_sh = 1 - M[:, 1].sum() / M[:, 2].sum()
            b_sh = 1 - M[bi, 1].sum(axis=1) / M[bi, 2].sum(axis=1)
            b_raw = 1 - M[bi, 0].sum(axis=1) / M[bi, 2].sum(axis=1)
            result[f"skill_raw|{g}|{p}"] = float(sk_raw)
            result[f"skill_raw_ci95|{g}|{p}"] = [float(np.percentile(b_raw, 2.5)), float(np.percentile(b_raw, 97.5))]
            if p == "UCB":  # critère secondaire 4 : « skill brut négatif pour tous » (p = P(skill >= 0))
                pvals[f"S4_skill_raw_negative_{g}"] = float(np.mean(b_raw >= 0))
            result[f"skill_shrunk|{g}|{p}"] = {"c": c, "skill": float(sk_sh),
                                               "ci95": [float(np.percentile(b_sh, 2.5)), float(np.percentile(b_sh, 97.5))],
                                               "mean_of_ratios_descriptive": float(np.mean(ratios)) if ratios else None}
            if g == PRIMARY and p == "UCB":
                pvals["S1_skill_shrunk_ge_0.02"] = float(np.mean(b_sh < 0.02))
    if write_params:
        shrink_path.write_text(json.dumps(sh, indent=1))

    # --- secondaire 2 : rho des autres générateurs (UCB) ; secondaire 3 : rho sur Cα seul
    for g in gens:
        if g != PRIMARY and result.get(f"rho|{g}|UCB"):
            pvals[f"S2_rho_{g}_gt0"] = result[f"rho|{g}|UCB"]["p_one_sided_le0"]
    rho_ca = {}
    for l in A:
        G = data[l]["gen"].get((PRIMARY, "UCB"))
        if G is None:
            continue
        rr = ref.get(f"{PRIMARY}|UCB|CA", {})
        # Cα seul : même construction que d_mod (référence interne par type de résidu, estimée sur DEV)
        ca_mod = np.array([v - rr[r["aa"]] if r["aa"] in rr else np.nan
                           for r, v in zip(data[l]["residues"], G["ca_mean"])], float)
        rho_ca[l] = pearson(dexp(l, "ca_exp_sec"), ca_mod)
    result[f"S3_rho_CA_only|{PRIMARY}|UCB"] = cluster_mean_rho(rho_ca, clusters)
    if result[f"S3_rho_CA_only|{PRIMARY}|UCB"]:
        pvals["S3_rho_CA_only_gt0"] = result[f"S3_rho_CA_only|{PRIMARY}|UCB"]["p_one_sided_le0"]
    result["secondary_holm"] = holm(pvals)
    s4 = {g: result.get(f"skill_raw_ci95|{g}|UCB") for g in gens}
    result["S4_all_raw_skills_negative"] = all(v is not None and v[1] < 0 for v in s4.values())
    result["S4_generators_with_raw_skill_ci_above_0"] = [g for g, v in s4.items() if v is not None and v[0] > 0]

    # --- analyse secondaire pré-enregistrée « G mesuré > 0,7 » (H1) et attrition
    hiG = [l for l in A if float(tab[l]["mean_gscore"]) > 0.7]
    rho = {l: pearson(dexp(l), d_mod(l, PRIMARY, "UCB")) for l in hiG if d_mod(l, PRIMARY, "UCB") is not None}
    result[f"rho_measuredG_gt_0.7|{PRIMARY}|UCB"] = cluster_mean_rho(rho, clusters)
    part_a = [x for x in entries if x["in_a"]]
    result["attrition"] = {
        "a_entries_in_part": len(part_a), "a_clusters_in_part": len({x["cluster"] for x in part_a}),
        "a_entries_ge20_scored_residues": len(A), "a_clusters_ge20": len({clusters[l] for l in A}),
        "a_entries_lt20_scored_residues": len(part_a) - len(A),
        f"a_clusters_with_{PRIMARY}_UCB": len({clusters[l] for l in A if (PRIMARY, "UCB") in data[l]["gen"]})}

    # --- D6 : strate par année de sortie BMRB (descriptif)
    rel = json.loads((ROOT / "data" / "meta" / "bmrb_release_dates.json").read_text())
    def year(l):
        v = rel.get(l.split("_")[0]); v = v[0] if isinstance(v, list) and v else v
        return int(str(v)[:4]) if v else None
    for lo, hi in ((0, 2010), (2011, 2017), (2018, 9999)):
        ls = [l for l in A if year(l) is not None and lo <= year(l) <= hi]
        rho = {l: pearson(dexp(l), d_mod(l, PRIMARY, "UCB")) for l in ls if d_mod(l, PRIMARY, "UCB") is not None}
        result[f"D6_year_{lo}-{hi}|{PRIMARY}|UCB"] = cluster_mean_rho(rho, clusters) if rho else None

    # --- D1 : erreur du nul vs G mesuré (descriptif)
    xs, ys = [], []
    for l in A:
        de = dexp(l)
        xs.append(float(tab[l]["mean_gscore"])); ys.append(float(np.sqrt(np.nanmean(de ** 2))))
    result["D1_corr_nullRMS_vs_measured_G"] = pearson(xs, ys)

    # --- D2 : corr(d_exp, C′ secondaire mesuré), brute (porte la clause, É6-4) et après retrait du contexte
    rho_raw, rho_ctx = {}, {}
    for l in A:
        c = dexp(l, "c_sec")
        rho_raw[l] = pearson(dexp(l), c)
        rho_ctx[l] = pearson(resid(l, dexp(l), "exp"), resid(l, c, "c_sec"))
    result["D2_raw"] = cluster_mean_rho(rho_raw, clusters)
    result["D2_ctx_removed"] = cluster_mean_rho(rho_ctx, clusters)

    # --- D5 : nul aux conditions standard, second passage si |Δρ| > 0,03
    rho = {l: pearson(dexp(l, "d_exp_std"), d_mod(l, PRIMARY, "UCB")) for l in A if d_mod(l, PRIMARY, "UCB") is not None}
    result[f"D5_rho_std_conditions|{PRIMARY}|UCB"] = cluster_mean_rho(rho, clusters)
    base = result.get(f"rho|{PRIMARY}|UCB")
    if base and result[f"D5_rho_std_conditions|{PRIMARY}|UCB"] and abs(result[f"D5_rho_std_conditions|{PRIMARY}|UCB"]["rho"] - base["rho"]) > 0.03:
        ls = [l for l in A if not (data[l]["T"] == 273.0 or data[l]["I"] == 0.0)]
        rho = {l: pearson(dexp(l), d_mod(l, PRIMARY, "UCB")) for l in ls if d_mod(l, PRIMARY, "UCB") is not None}
        result[f"D5_second_pass_without_273K_or_I0|{PRIMARY}|UCB"] = cluster_mean_rho(rho, clusters)

    # --- H2 : seuils B1, cohortes (a) et (b), RMSE centrée et brute, écart apparié nul - chaîne (A3, A4)
    def rmse(x, centered):
        x = np.asarray(x, float); x = x[np.isfinite(x)]
        if len(x) == 0:
            return None
        if centered:
            x = x - x.mean()
        return float(np.sqrt(np.mean(x ** 2)))

    h2 = {}
    for coh, ls in (("a", [l for l in data if meta[l]["in_a"]]), ("b", [l for l in data if meta[l]["in_b"]])):
        for centered in (True, False):
            key = f"{coh}|{'centered' if centered else 'raw'}"
            h2[key] = {}
            chains = [("null", None, None)] + [(f"{g}|{p}", g, p) for g in gens for p in PREDICTORS]
            pass_flags = {}
            for name, g, p in chains:
                pass_ca, pass_both, better = defaultdict(list), defaultdict(list), defaultdict(list)
                rm, per_prot = [], {}
                for l in ls:
                    ca = np.array([v for _, v in data[l]["nuc"]["CA"]]); cb = np.array([v for _, v in data[l]["nuc"]["CB"]])
                    if len(ca) < 10:
                        continue
                    if g is None:
                        e_ca, e_cb = rmse(ca, centered), rmse(cb, centered)
                    else:
                        G = data[l]["gen"].get((g, p))
                        if G is None or len(G["sec_CA"]) != len(ca):
                            continue
                        e_ca = rmse(ca - G["sec_CA"], centered)
                        e_cb = rmse(cb - G["sec_CB"], centered) if len(G["sec_CB"]) == len(cb) else None
                        better[clusters[l]].append(rmse(ca, centered) < e_ca)
                    if e_ca is None:
                        continue
                    ok_both = e_ca <= 0.45 and (e_cb is not None and e_cb <= 0.50)
                    rm.append(e_ca)
                    pass_ca[clusters[l]].append(e_ca <= 0.45)
                    pass_both[clusters[l]].append(ok_both)
                    per_prot[l] = (e_ca <= 0.45)
                if not pass_ca:
                    continue
                h2[key][name] = {"pass_CA": boot_rate(pass_ca), "pass_both": boot_rate(pass_both),
                                 "rmse_CA_quartiles": [float(np.percentile(rm, q)) for q in (25, 50, 75)]}
                if better:
                    h2[key][name]["null_better_CA"] = boot_rate(better)
                pass_flags[name] = per_prot
            # écart apparié de taux de passage Cα, nul - chaîne, sur protéines communes, bootstrap de clusters
            for name in pass_flags:
                if name == "null":
                    continue
                common = sorted(set(pass_flags["null"]) & set(pass_flags[name]))
                byc = defaultdict(list)
                for l in common:
                    byc[clusters[l]].append(float(pass_flags["null"][l]) - float(pass_flags[name][l]))
                if not byc:
                    continue
                ks = sorted(byc)
                v = np.array([np.mean(byc[k]) for k in ks])
                b = v[boot_idx(len(v), SEED + 5)].mean(axis=1)
                h2[key][name]["paired_passCA_null_minus_chain"] = {
                    "diff": float(v.mean()), "ci95": [float(np.percentile(b, 2.5)), float(np.percentile(b, 97.5))],
                    "n_clusters": len(ks)}
    # H2 descriptif : taux de passage Cα (cohorte a, centrée) par tranche de G mesuré
    tranches = {}
    for lo, hi in ((0.0, 0.5), (0.5, 0.7), (0.7, 0.85), (0.85, 1.01)):
        for name, g, p in (("null", None, None), (f"{PRIMARY}|UCB", PRIMARY, "UCB")):
            flags = defaultdict(list)
            for l in data:
                if not meta[l]["in_a"] or not (lo <= float(tab[l]["mean_gscore"]) < hi):
                    continue
                ca = np.array([v for _, v in data[l]["nuc"]["CA"]])
                if len(ca) < 10:
                    continue
                if g is None:
                    e = rmse(ca, True)
                else:
                    G = data[l]["gen"].get((g, p))
                    if G is None or len(G["sec_CA"]) != len(ca):
                        continue
                    e = rmse(ca - G["sec_CA"], True)
                flags[clusters[l]].append(e <= 0.45)
            tranches[f"G[{lo},{hi})|{name}"] = boot_rate(flags) if flags else None
    h2["a|centered|by_measured_G"] = tranches
    result["H2"] = h2

    # --- puissance (clusters CONFIRM attendus après la même attrition qu'en DEV)
    prim = result.get(f"rho|{PRIMARY}|UCB")
    n_conf = split["summary"]["a_clusters_CONFIRM"]
    att = result["attrition"]
    n_conf_exp = n_conf * att["a_clusters_ge20"] / max(att["a_clusters_in_part"], 1)
    if prim and prim.get("sd_z_cluster"):
        result["power"] = {"sd_z_cluster_DEV": prim["sd_z_cluster"], "n_clusters_CONFIRM_split": n_conf,
                           "n_clusters_CONFIRM_expected_scored": round(n_conf_exp, 1),
                           "mde_z": 2.80 * prim["sd_z_cluster"] / math.sqrt(max(n_conf_exp, 1))}
    result["n_residues_excluded_restype_absent_from_DEV"] = {k: len(v) for k, v in n_excl_restype.items()}

    # --- verdict H1 (F2)
    def ok(x, key="rho", thr=0.0):
        return bool(x) and not isinstance(x, str) and x[key] >= thr

    r = result.get(f"rho|{PRIMARY}|UCB")
    conds = {
        "rho_ge_0.10_and_ci_low_gt_0": bool(r) and r["rho"] >= 0.10 and r["ci95"][0] > 0,
        "rho_SPARTA_ge_0.05": ok(result.get(f"rho|{PRIMARY}|SPARTA"), thr=0.05),
        "C1_shifted_ci_contains_0": bool(result.get(f"C1_rho_shifted|{PRIMARY}|UCB")) and
            result[f"C1_rho_shifted|{PRIMARY}|UCB"]["ci95"][0] <= 0 <= result[f"C1_rho_shifted|{PRIMARY}|UCB"]["ci95"][1],
        "C1_rho_minus_shifted_ge_0.08": bool(result.get(f"C1_rho_minus_shifted|{PRIMARY}|UCB")) and
            result[f"C1_rho_minus_shifted|{PRIMARY}|UCB"]["rho_a_minus_rho_b"] >= 0.08,
        "rho_without_potenci_training_ge_0.05": ok(result.get(f"rho_without_potenci_training|{PRIMARY}|UCB"), thr=0.05)
            if not isinstance(result.get(f"rho_without_potenci_training|{PRIMARY}|UCB"), str) else "NON EVALUABLE",
        "rho_ctx_ge_0.05": ok(result.get(f"rho_ctx|{PRIMARY}|UCB"), thr=0.05),
    }
    d2 = result.get("D2_raw")
    d2_null = bool(d2) and d2["ci95"][0] <= 0 <= d2["ci95"][1]
    refuted = bool(r) and r["ci95"][1] < 0.10

    def decide(cs):
        confirmed = all(v is True for v in cs.values()) and not d2_null
        v = "CONFIRMEE" if confirmed else ("REFUTEE" if refuted else "NON CONCLUSIVE")
        if split["summary"]["stop_rule_lt40_confirm_clusters"]:
            v = "DESCRIPTIF SEULEMENT (règle d'arrêt : < 40 clusters CONFIRM)"
        return v

    # É9 : double verdict — texte d'origine, puis C1 remplacé par T (borne basse de l'IC > 0,15)
    conds_e9 = dict(conds)
    del conds_e9["C1_shifted_ci_contains_0"]
    t = result.get(f"C1_T_E9|{PRIMARY}|UCB")
    conds_e9["C1_T_ci_low_gt_0.15"] = bool(t) and t["ci95"][0] > 0.15
    v0, v9 = decide(conds), decide(conds_e9)
    label = "verdict" if part == "CONFIRM" else "verdict_indicatif_DEV"
    result["H1_verdict"] = {f"{label}_texte_origine": v0, f"{label}_ecart_E9": v9,
                            "citation": (f"{v9} sous l'écart É9, {v0} selon le texte d'origine" if v0 != v9 else v0),
                            "conditions_origine": conds, "conditions_E9": conds_e9, "D2_ci_contains_0": d2_null}

    # --- sorties
    per = []
    for l in A:
        rec = {"label": l, "cluster": clusters[l], "n_res": len(data[l]["residues"]),
               "n_comp_mismatch": data[l]["n_comp_mismatch"]}
        for p in PREDICTORS:
            dm = d_mod(l, PRIMARY, p)
            rec[f"rho_{PRIMARY}_{p}"] = pearson(dexp(l), dm) if dm is not None else None
        per.append(rec)
    (outdir / "per_protein.json").write_text(json.dumps(per, indent=1))
    (outdir / "summary.json").write_text(json.dumps(strip(result), indent=1, default=str))
    print(json.dumps(strip({k: v for k, v in result.items() if k.startswith((f"rho|{PRIMARY}", f"rho_ctx|{PRIMARY}", "C", "D2", "n_", "H1_"))}), indent=1, default=str))


def main():
    ap = argparse.ArgumentParser()
    sp = ap.add_subparsers(dest="cmd", required=True)
    a = sp.add_parser("disorder"); a.add_argument("--network", default="V3")
    sp.add_parser("cohort")
    s = sp.add_parser("score"); s.add_argument("--part", choices=["DEV", "CONFIRM"], required=True)
    s.add_argument("--all-generators", action="store_true")
    s.add_argument("--rehearsal", action="store_true", help="branche CONFIRM sur DEV, paramètres gelés, sans réécriture")
    sp.add_parser("freeze")
    args = ap.parse_args()
    {"disorder": cmd_disorder, "cohort": cmd_cohort, "score": cmd_score, "freeze": cmd_freeze}[args.cmd](args)


if __name__ == "__main__":
    main()
