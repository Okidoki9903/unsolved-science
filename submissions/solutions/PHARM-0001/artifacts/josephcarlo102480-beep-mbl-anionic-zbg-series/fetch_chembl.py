#!/usr/bin/env python3
"""Download the public bioactivity snapshots used by this submission from the ChEMBL REST API.
Writes: herg_chembl240_ic50.csv (hERG / KCNH2), mbl_actives.csv (NDM-1, VIM-2, IMP-1 actives).
Deterministic: rows are sorted by (molecule_chembl_id, activity_id) before writing."""
import csv, json, sys, time, urllib.request
BASE = "https://www.ebi.ac.uk/chembl/api/data/activity.json"
def fetch(target, stype, limit=1000):
    out, offset = [], 0
    while True:
        url = f"{BASE}?target_chembl_id={target}&standard_type={stype}&limit={limit}&offset={offset}"
        with urllib.request.urlopen(url, timeout=120) as r:
            d = json.load(r)
        acts = d["activities"]
        out += acts
        if len(acts) < limit or offset > 40000: break
        offset += limit
        time.sleep(0.2)
    return out
def rows(acts):
    seen = set(); out = []
    for a in acts:
        smi, val, unit = a.get("canonical_smiles"), a.get("standard_value"), a.get("standard_units")
        rel = a.get("standard_relation")
        if not smi or val is None or unit != "nM": continue
        key = (a["molecule_chembl_id"], a["activity_id"])
        if key in seen: continue
        seen.add(key)
        out.append({"molecule_chembl_id": a["molecule_chembl_id"], "activity_id": a["activity_id"],
                    "canonical_smiles": smi, "standard_type": a.get("standard_type"),
                    "standard_relation": rel or "=", "standard_value_nM": val,
                    "assay_chembl_id": a.get("assay_chembl_id")})
    out.sort(key=lambda r: (r["molecule_chembl_id"], r["activity_id"]))
    return out
def write(path, rs):
    with open(path, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rs[0].keys()), lineterminator="\n")
        w.writeheader(); w.writerows(rs)
    print(f"{path}: {len(rs)} rows")
if __name__ == "__main__":
    herg = rows(fetch("CHEMBL240", "IC50"))
    write("herg_chembl240_ic50.csv", herg)
    mbl = []
    for t, name in (("CHEMBL5465386", "NDM-1"), ("CHEMBL5798", "VIM-2"), ("CHEMBL3562178", "IMP-1")):
        for st in ("IC50", "Ki"):
            for r in rows(fetch(t, st)):
                r["target"] = name; mbl.append(r)
    mbl.sort(key=lambda r: (r["target"], r["molecule_chembl_id"], r["activity_id"]))
    write("mbl_actives.csv", mbl)
