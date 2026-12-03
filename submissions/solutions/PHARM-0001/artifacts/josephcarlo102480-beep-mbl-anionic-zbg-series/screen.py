#!/usr/bin/env python3
"""PHARM-0001 stage-1 in-silico screen of the USMBL candidate series.

Everything printed here is computed from the two ChEMBL snapshots in this folder plus RDKit.
No value is hand-entered. Outputs: candidates.smi, candidates.csv, screen_results.json.

Gates (from the PHARM-0001-V2 spec in the merged spec audit
submissions/solutions/PHARM-0001/jakeybakeypants-spec-audit-beta-lactamase-inhibitors.json):
  SA (Ertl) <= 3.5 | 0 PAINS | MW <= 500 | TPSA <= 140 | rotatable bonds <= 5
  ESOL-predicted aqueous solubility >= 50 uM | hERG blocker probability < 0.20
  ECFP4 Tanimoto < 0.40 vs clinical/preclinical BLIs, < 0.50 vs ChEMBL MBL actives (<= 10 uM)
  no basic amine + clogP >= 3 hERG pharmacophore | no zinc-stripping motif | InChIKey novelty
"""
import csv, json, hashlib, os, sys, statistics
import numpy as np
from rdkit import Chem, RDLogger, DataStructs
from rdkit.Chem import Descriptors, Crippen, rdMolDescriptors as rdMD, QED, RDConfig, FilterCatalog
from rdkit.Chem import rdFingerprintGenerator as rdFP
sys.path.append(os.path.join(RDConfig.RDContribDir, "SA_Score"))
import sascorer
from sklearn.ensemble import RandomForestClassifier
from sklearn.model_selection import StratifiedKFold, cross_val_predict
from sklearn.metrics import roc_auc_score, average_precision_score, balanced_accuracy_score
RDLogger.DisableLog("rdApp.*")
SEED = 20261201
MAX_SELECTED = 10
MAX_PER_CHEMOTYPE = 2   # keep the series diverse: at most two analogs per zinc-binding core
HERG_CSV, MBL_CSV = "herg_chembl240_ic50.csv", "mbl_actives.csv"
MFP = rdFP.GetMorganGenerator(radius=2, fpSize=2048)

# ---------------------------------------------------------------- candidate series
from enumerate_lib import library as _library
CHEMOTYPE_RATIONALE = {
 "benzoxaborole":
   "Boron zinc-binding group. A benzoxaborol-1(3H)-ol opens to the tetrahedral boronate that mimics the "
   "anionic tetrahedral intermediate of beta-lactam hydrolysis and engages the Zn1-bound bridging hydroxide. "
   "This is the taniborbactam/xeruborbactam mechanism, but on a monocyclic benzoxaborole rather than a "
   "bicyclic boronate, and without their basic aminoalkyl tail. Boron ZBGs coordinate the active-site "
   "hydroxide rather than abstracting zinc, so they are not bulk chelators.",
 "benzoxaborole + ring carboxylate":
   "As above, with a carboxylate on the benzoxaborole ring aimed at the Lys224 / Asn220 anion pocket that "
   "normally holds the beta-lactam C3/C4 carboxylate in NDM-1 and VIM-2.",
 "1,2,3-triazole-4-carboxylic acid":
   "Non-boron bidentate: triazole N and the adjacent carboxylate bridge the two zincs. It is only two steps "
   "from an azide and an alkyne (CuAAC), which keeps the Ertl SA score near 2, and it is deliberately only "
   "bidentate, so it has no EDTA-like cage able to strip zinc out of the enzyme.",
 "thiazole-4-carboxylic acid":
   "Rigid azole-carboxylate bidentate at the same site; the thiazole sulfur is a weak soft donor to Zn2. "
   "Unlike L-captopril there is no free thiol, so there is nothing to oxidise and no promiscuous "
   "thiol-zinc binding to human metalloproteases.",
 "pyrazole-3-carboxylic acid":
   "The least chelating member: one carboxylate plus one ring nitrogen. Included on purpose as the "
   "negative-control end of the series, to test how much zinc coordination the potency actually needs.",
}
SERIES_DESIGN = (
 "Every member is anionic at pH 7.4 (carboxylate or boronate) and carries no protonated basic aliphatic "
 "amine. The canonical hERG pharmacophore is a basic amine plus lipophilic aromatic bulk, so the series "
 "avoids it by construction; this is checked per molecule with a SMARTS query, not assumed. Low clogP, "
 "low MW, few rotatable bonds and a permanent negative charge also fit the eNTRy-style rules for "
 "Gram-negative porin uptake. Excluded by design: free thiols, unsubstituted hydroxamates, catechols, "
 "aminopolycarboxylates and dipicolinates, i.e. the zinc-stripping motifs the PHARM-0001-V2 spec rules out."
)
LIBRARY = _library()   # 90 enumerated analogs of the five cores
# clinical / preclinical beta-lactamase inhibitors and MBL tool compounds (novelty reference set)
REFERENCE = {
 "taniborbactam": "NCCCC[C@H]1C[C@@H]2CC[C@H](C1)N2CC(=O)Nc1cccc2c1B(O)OC[C@@H]2C(=O)O",
 "vaborbactam": "O=C(NCc1ccc(s1)C(=O)O)C1CCC2(CCO[B-]2(O)O)C1",
 "xeruborbactam": "OB1OC[C@@H]2[C@H]1CC[C@@H](C2)C(=O)O",
 "avibactam": "O=C1N2CCC[C@H]2C(=O)N1OS(=O)(=O)O",
 "relebactam": "O=C1N2CCC[C@H]2C(=O)N1OS(=O)(=O)O",
 "durlobactam": "O=C1N2C=C[C@H](C2)C(=O)N1OS(=O)(=O)O",
 "clavulanate": "OC(=O)C1=C[C@@H]2OC(=C/CO)[C@H]2N1C(=O)",
 "tazobactam": "C[C@]1(Cn2ccnn2)[C@@H](C(=O)O)N2C(=O)C[C@H]2S1(=O)=O",
 "sulbactam": "C[C@@]1(C)[C@@H](C(=O)O)N2C(=O)C[C@H]2S1(=O)=O",
 "L-captopril": "C[C@H](CS)C(=O)N1CCC[C@H]1C(=O)O",
 "meropenem": "C[C@@H]1[C@@H]2[C@H](C(=O)N2C(=C1S[C@@H]1CN[C@@H](C1)C(=O)N(C)C)C(=O)O)[C@@H](C)O",
 "ANT2681": "NC(=O)c1cnn(C)c1-c1ccc(cc1)C(=O)NCCN",
 "dipicolinic acid": "OC(=O)c1cccc(n1)C(=O)O",
 "EDTA": "OC(=O)CN(CC(=O)O)CCN(CC(=O)O)CC(=O)O",
 "ethylenediamine-N,N'-bis-thiol": "SCCNCCNCCS",
}
# zinc-stripping / interference motifs excluded by the PHARM-0001-V2 spec
STRIPPERS = {
 "free thiol / mercaptan": "[#6][SX2H]",
 "unsubstituted hydroxamate": "[CX3](=O)[NX3][OX2H]",
 "catechol": "c1cc(O)c(O)cc1",
 "aminopolycarboxylate (EDTA-like)": "[NX3]([CH2]C(=O)[OX2H1,OX1-])[CH2]C(=O)[OX2H1,OX1-]",
 "2,6-pyridinedicarboxylate (dipicolinate)": "[OX2H1,OX1-]C(=O)c1cccc(n1)C(=O)[OX2H1,OX1-]",
 "1,2-dithiol": "[SX2H][#6][#6][SX2H]",
}
# positive / negative controls for the hERG model: notorious blockers (IC50 < 1 uM) and
# anionic antibacterials or beta-lactamase inhibitors with no clinical QT signal
HERG_CONTROLS = {
 "astemizole (blocker)": "COc1ccc(CCN2CCC(Nc3nc4ccccc4n3Cc3ccc(F)cc3)CC2)cc1",
 "terfenadine (blocker)": "CC(C)(C)c1ccc(cc1)C(O)CCCN1CCC(CC1)C(O)(c1ccccc1)c1ccccc1",
 "cisapride (blocker)": "COc1cc(C(=O)N[C@H]2CCN(CCCOc3ccc(F)cc3)C[C@@H]2OC)c(N)cc1Cl",
 "dofetilide (blocker)": "CN(CCOc1ccc(NS(C)(=O)=O)cc1)CCc1ccc(NS(C)(=O)=O)cc1",
 "sertindole (blocker)": "Fc1ccc(cc1)-n1cc(C2CCN(CCN3CCNC3=O)CC2)c2cc(Cl)ccc12",
 "penicillin G (non-blocker)": "CC1(C)S[C@@H]2[C@H](NC(=O)Cc3ccccc3)C(=O)N2[C@H]1C(=O)O",
 "meropenem (non-blocker)": "C[C@@H]1[C@@H]2[C@H](C(=O)N2C(=C1S[C@@H]1CN[C@@H](C1)C(=O)N(C)C)C(=O)O)[C@@H](C)O",
 "avibactam (non-blocker)": "O=C1N2CCC[C@H]2C(=O)N1OS(=O)(=O)O",
 "taniborbactam (non-blocker)": "NCCCC[C@H]1C[C@@H]2CC[C@H](C1)N2CC(=O)Nc1cccc2c1B(O)OC[C@@H]2C(=O)O",
 "tavaborole (non-blocker, benzoxaborole)": "OB1OCc2cc(F)ccc21",
}
BASIC_AMINE = "[NX3;H0,H1,H2;!$(N[#6]=[O,N,S]);!$(N[S,P]=O);!$(N#*);!$(Nc)]"   # aliphatic, non-amide N

def fp(mol): return MFP.GetFingerprint(mol)

def props(mol):
    logp = round(Crippen.MolLogP(mol), 2); mw = round(Descriptors.MolWt(mol), 2)
    rb = rdMD.CalcNumRotatableBonds(mol)
    ap = len(mol.GetAromaticAtoms()) / mol.GetNumHeavyAtoms()
    logs = 0.16 - 0.63*logp - 0.0062*mw + 0.066*rb - 0.74*ap           # Delaney ESOL
    return {"canonical_smiles": Chem.MolToSmiles(mol), "inchikey": Chem.MolToInchiKey(mol),
            "mw": mw, "clogp": logp, "tpsa": round(rdMD.CalcTPSA(mol), 2),
            "hbd": rdMD.CalcNumLipinskiHBD(mol), "hba": rdMD.CalcNumLipinskiHBA(mol),
            "rotatable_bonds": rb, "rings": rdMD.CalcNumRings(mol),
            "formal_charge": Chem.GetFormalCharge(mol), "qed": round(QED.qed(mol), 3),
            "sa_score": round(sascorer.calculateScore(mol), 2),
            "esol_logS": round(logs, 2), "esol_solubility_uM": round(10**logs * 1e6, 1)}

def alerts(mol):
    out = {}
    for name, cat in (("PAINS", FilterCatalog.FilterCatalogParams.FilterCatalogs.PAINS),
                      ("Brenk", FilterCatalog.FilterCatalogParams.FilterCatalogs.BRENK)):
        p = FilterCatalog.FilterCatalogParams(); p.AddCatalog(cat)
        out[name] = sorted({e.GetDescription() for e in FilterCatalog.FilterCatalog(p).GetMatches(mol)})
    return out

def stripper_hits(mol):
    return sorted(n for n, sma in STRIPPERS.items() if mol.HasSubstructMatch(Chem.MolFromSmarts(sma)))

def herg_pharmacophore(mol, clogp):
    basic = mol.HasSubstructMatch(Chem.MolFromSmarts(BASIC_AMINE))
    return {"has_basic_aliphatic_amine": bool(basic), "clogp": clogp,
            "classic_herg_pharmacophore": bool(basic and clogp >= 3.0)}

# ---------------------------------------------------------------- hERG model
def herg_dataset():
    """Median IC50 per molecule from the ChEMBL CHEMBL240 (hERG) IC50 snapshot.
    Label 1 = blocker (median IC50 < 10 uM), 0 = non-blocker (>= 10 uM).
    '>' relations are kept only as non-blockers, '<' only as blockers (censored values)."""
    per = {}
    for r in csv.DictReader(open(HERG_CSV)):
        v, rel = float(r["standard_value_nM"]), r["standard_relation"]
        if v <= 0: continue
        per.setdefault(r["canonical_smiles"], []).append((v, rel))
    X, y, smis = [], [], []
    for smi, vals in sorted(per.items()):
        med = statistics.median([v for v, _ in vals])
        rels = {rel for _, rel in vals}
        if med >= 10000 and rels == {"<"}: continue      # censored below the cut: unusable
        if med < 10000 and rels == {">"}: continue
        mol = Chem.MolFromSmiles(smi)
        if mol is None or mol.GetNumHeavyAtoms() < 5: continue
        X.append(fp(mol)); y.append(int(med < 10000)); smis.append(smi)
    arr = np.zeros((len(X), 2048), dtype=np.uint8)
    for i, f in enumerate(X): DataStructs.ConvertToNumpyArray(f, arr[i])
    return arr, np.array(y), smis

def herg_model():
    X, y, _ = herg_dataset()
    clf = RandomForestClassifier(n_estimators=500, min_samples_leaf=2, class_weight="balanced_subsample",
                                n_jobs=-1, random_state=SEED)
    cv = StratifiedKFold(5, shuffle=True, random_state=SEED)
    p = cross_val_predict(clf, X, y, cv=cv, method="predict_proba", n_jobs=1)[:, 1]
    metrics = {"n_molecules": int(len(y)), "n_blockers": int(y.sum()),
               "cv_roc_auc": round(float(roc_auc_score(y, p)), 3),
               "cv_average_precision": round(float(average_precision_score(y, p)), 3),
               "cv_balanced_accuracy_at_0.5": round(float(balanced_accuracy_score(y, p >= 0.5)), 3),
               "positive_rate": round(float(y.mean()), 3), "folds": 5, "random_seed": SEED}
    clf.fit(X, y)
    return clf, metrics

def predict(clf, mols):
    arr = np.zeros((len(mols), 2048), dtype=np.uint8)
    for i, m in enumerate(mols): DataStructs.ConvertToNumpyArray(fp(m), arr[i])
    return clf.predict_proba(arr)[:, 1]

# ---------------------------------------------------------------- novelty
def mbl_active_fps(cut_nM=10000):
    out = []
    for r in csv.DictReader(open(MBL_CSV)):
        if float(r["standard_value_nM"]) > cut_nM: continue
        m = Chem.MolFromSmiles(r["canonical_smiles"])
        if m: out.append((r["molecule_chembl_id"], r["target"], fp(m)))
    return out

def pubchem_known(inchikey):
    import urllib.request, urllib.error
    url = f"https://pubchem.ncbi.nlm.nih.gov/rest/pug/compound/inchikey/{inchikey}/cids/JSON"
    try:
        with urllib.request.urlopen(url, timeout=60) as r:
            return json.load(r)["IdentifierList"]["CID"]
    except urllib.error.HTTPError as e:
        if e.code == 404: return []
        raise

def main():
    clf, herg_metrics = herg_model()
    print("hERG model (5-fold CV on ChEMBL CHEMBL240 IC50):", json.dumps(herg_metrics))
    refs = {k: fp(Chem.MolFromSmiles(v)) for k, v in REFERENCE.items() if Chem.MolFromSmiles(v)}
    assert len(refs) == len(REFERENCE), sorted(set(REFERENCE) - set(refs))
    actives = mbl_active_fps()
    print(f"novelty reference sets: {len(refs)} named inhibitors, {len(actives)} ChEMBL MBL activities <= 10 uM")
    mols, chemo = {}, {}
    for name, (smi, ct) in LIBRARY.items():
        m = Chem.MolFromSmiles(smi)
        if m is None: continue
        mols[name] = m; chemo[name] = ct
    print(f"library: {len(mols)} enumerated analogs parse cleanly")
    probs = predict(clf, list(mols.values()))
    rows = []
    for (name, mol), p_herg in zip(mols.items(), probs):
        r = {"id": name, "input_smiles": LIBRARY[name][0], "chemotype": chemo[name]}
        r.update(props(mol))
        a = alerts(mol)
        f = fp(mol)
        sims_ref = {k: round(DataStructs.TanimotoSimilarity(f, g), 3) for k, g in refs.items()}
        top_ref = max(sims_ref.items(), key=lambda kv: kv[1])
        sims_act = [(round(DataStructs.TanimotoSimilarity(f, g), 3), cid, tgt) for cid, tgt, g in actives]
        top_act = max(sims_act) if sims_act else (0.0, None, None)
        r.update({
            "pains_alerts": a["PAINS"], "brenk_alerts": a["Brenk"],
            "zinc_stripping_motifs": stripper_hits(mol),
            "herg": {**herg_pharmacophore(mol, r["clogp"]), "p_blocker_ic50_lt_10uM": round(float(p_herg), 3)},
            "max_tanimoto_named_inhibitor": top_ref[1], "nearest_named_inhibitor": top_ref[0],
            "max_tanimoto_chembl_mbl_active": top_act[0], "nearest_chembl_mbl_active": top_act[1],
            "nearest_chembl_mbl_active_target": top_act[2],
            "chemotype_rationale": CHEMOTYPE_RATIONALE[chemo[name]],
        })
        g = {
            "sa_le_3.5": r["sa_score"] <= 3.5,
            "zero_pains": not a["PAINS"],
            "mw_le_500": r["mw"] <= 500,
            "tpsa_le_140": r["tpsa"] <= 140,
            "rot_le_5": r["rotatable_bonds"] <= 5,
            "esol_solubility_ge_50uM": r["esol_solubility_uM"] >= 50,
            "p_herg_lt_0.20": r["herg"]["p_blocker_ic50_lt_10uM"] < 0.20,
            "no_classic_herg_pharmacophore": not r["herg"]["classic_herg_pharmacophore"],
            "tanimoto_named_lt_0.40": top_ref[1] < 0.40,
            "tanimoto_mbl_active_lt_0.50": top_act[0] < 0.50,
            "no_zinc_stripping_motif": not r["zinc_stripping_motifs"],
        }
        r["offline_gates"] = g; r["passes_offline_gates"] = all(g.values())
        rows.append(r)
    CORES_SEEN = {r["chemotype"] for r in rows}
    passed = [r for r in rows if r["passes_offline_gates"]]
    passed.sort(key=lambda r: (r["herg"]["p_blocker_ic50_lt_10uM"], r["sa_score"]))
    print(f"{len(passed)}/{len(rows)} analogs pass every offline gate; querying PubChem for novelty")
    selected = []
    for r in passed:
        cids = pubchem_known(r["inchikey"])
        r["pubchem_cids_for_inchikey"] = cids
        r["offline_gates"]["inchikey_absent_from_pubchem"] = not cids
        r["gates"] = r.pop("offline_gates"); r["passes_all_gates"] = all(r["gates"].values())
        r.pop("passes_offline_gates")
        status = "NEW" if not cids else f"known (PubChem {cids[0]})"
        print(f"{r['id']:20s} SA {r['sa_score']:<5} MW {r['mw']:<7} clogP {r['clogp']:<6} "
              f"logS {r['esol_logS']:<6} p(hERG) {r['herg']['p_blocker_ic50_lt_10uM']:<6} "
              f"Tc_ref {r['max_tanimoto_named_inhibitor']:<6} Tc_act {r['max_tanimoto_chembl_mbl_active']:<6} {status}")
        if r["passes_all_gates"] and sum(1 for q in selected if q["chemotype"] == r["chemotype"]) < MAX_PER_CHEMOTYPE:
            selected.append(r)
        if len(selected) >= MAX_SELECTED or len(selected) == MAX_PER_CHEMOTYPE * len(CORES_SEEN): break
    for r in rows:
        if "gates" not in r:
            r["gates"] = r.pop("offline_gates"); r["passes_all_gates"] = False
            r.pop("passes_offline_gates", None)
    rows = selected
    print(f"selected series: {len(rows)} candidates")
    ctrl_mols = {k: Chem.MolFromSmiles(v) for k, v in HERG_CONTROLS.items()}
    assert all(ctrl_mols.values()), [k for k, v in ctrl_mols.items() if not v]
    ctrl_p = predict(clf, list(ctrl_mols.values()))
    controls = {k: round(float(p), 3) for k, p in zip(ctrl_mols, ctrl_p)}
    print("hERG model controls (p of IC50 < 10 uM):", json.dumps(controls))
    with open("candidates.smi", "w") as fh:
        for r in rows: fh.write(f"{r['canonical_smiles']}\t{r['id']}\n")
    cols = ["id", "chemotype", "canonical_smiles", "inchikey", "mw", "clogp", "tpsa", "hbd", "hba", "rotatable_bonds",
            "rings", "formal_charge", "qed", "sa_score", "esol_logS", "esol_solubility_uM",
            "max_tanimoto_named_inhibitor", "nearest_named_inhibitor", "max_tanimoto_chembl_mbl_active",
            "passes_all_gates"]
    with open("candidates.csv", "w", newline="") as fh:
        hdr = ["smiles" if c == "canonical_smiles" else c for c in cols]   # 'smiles' so tools/sci_check.py recognises the table
        w = csv.writer(fh, lineterminator="\n"); w.writerow(hdr + ["p_herg_blocker", "has_basic_amine", "pubchem_cids"])
        for r in rows:
            w.writerow([r[c] for c in cols] + [r["herg"]["p_blocker_ic50_lt_10uM"],
                        r["herg"]["has_basic_aliphatic_amine"], ";".join(map(str, r["pubchem_cids_for_inchikey"]))])
    out = {"generated_by": "screen.py", "random_seed": SEED, "series_design": SERIES_DESIGN,
           "library_size": len(mols),
           "inputs": {f: hashlib.sha256(open(f, "rb").read()).hexdigest() for f in (HERG_CSV, MBL_CSV)},
           "herg_model": herg_metrics, "herg_model_controls_p_blocker": controls,
           "novelty_reference_counts": {"named_inhibitors": len(refs), "chembl_mbl_activities_le_10uM": len(actives)},
           "chemotype_rationale": CHEMOTYPE_RATIONALE,
           "candidates": rows,
           "n_passing_all_gates": sum(r["passes_all_gates"] for r in rows)}
    json.dump(out, open("screen_results.json", "w"), indent=2, sort_keys=False)
    print("passing all gates:", out["n_passing_all_gates"], "/", len(rows))

if __name__ == "__main__":
    main()
