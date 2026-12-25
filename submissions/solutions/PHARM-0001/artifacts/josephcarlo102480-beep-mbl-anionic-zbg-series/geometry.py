#!/usr/bin/env python3
"""3D check: can each candidate's two zinc-binding donor atoms actually span the NDM-1 / VIM-2
di-zinc site? In class B1 MBLs the Zn1-Zn2 distance is ~3.5 A (NDM-1 4EYL ~3.4 A, VIM-2 4NQ2 ~3.5 A),
so a bridging bidentate needs its two donors reachable at roughly 2.5-5.0 A apart.

For each selected candidate we embed ETKDGv3 conformers (fixed seed), MMFF-optimise them, find the
donor-atom pairs (carboxylate/boronate oxygen, azole nitrogen, sulfonamide nitrogen, hydroxyl oxygen)
and report the achievable donor-donor distance range. This is a geometric feasibility check only:
it is not docking and says nothing about affinity."""
import json, sys
from rdkit import Chem, RDLogger
from rdkit.Chem import AllChem
RDLogger.DisableLog("rdApp.*")
SEED, NCONF = 20261201, 50
ZN_ZN = {"NDM-1 (PDB 4EYL)": 3.4, "VIM-2 (PDB 4NQ2)": 3.5}
DONOR = Chem.MolFromSmarts("[OX1,OX2H1,OX2H0;$(O=C),$(O[CX3]=O),$(O[B]),$(OB),$([OX2H])]"
                           ",[nX2,nX3H],[NX3;$(NS(=O)=O)]")
def donors(mol):
    idx = set()
    for sma in ("[OX1]=[CX3][OX2H1,OX1-]", "[OX2H1,OX1-][CX3]=[OX1]", "[OX2H1][B]", "[OX2][B]",
                "[nX2]", "[nX3H]", "[NX3;$(NS(=O)=O)]", "[OX2H][CX4]"):
        q = Chem.MolFromSmarts(sma)
        for m in mol.GetSubstructMatches(q):
            for a in m:
                at = mol.GetAtomWithIdx(a)
                if at.GetSymbol() in ("O", "N"): idx.add(a)
    return sorted(idx)
def spans(smi):
    mol = Chem.AddHs(Chem.MolFromSmiles(smi))
    ps = AllChem.ETKDGv3(); ps.randomSeed = SEED
    cids = AllChem.EmbedMultipleConfs(mol, numConfs=NCONF, params=ps)
    AllChem.MMFFOptimizeMoleculeConfs(mol, maxIters=500)
    ds = donors(mol)
    best = {}
    for cid in cids:
        c = mol.GetConformer(cid)
        for i in range(len(ds)):
            for j in range(i+1, len(ds)):
                d = (c.GetAtomPosition(ds[i]) - c.GetAtomPosition(ds[j])).Length()
                key = f"{mol.GetAtomWithIdx(ds[i]).GetSymbol()}{ds[i]}-{mol.GetAtomWithIdx(ds[j]).GetSymbol()}{ds[j]}"
                lo, hi = best.get(key, (99.0, 0.0))
                best[key] = (min(lo, d), max(hi, d))
    feasible = {k: (round(v[0], 2), round(v[1], 2)) for k, v in best.items() if v[0] <= 5.0 and v[1] >= 2.5}
    return {"n_conformers": len(cids), "n_donor_atoms": len(ds),
            "bridging_feasible_pairs": len(feasible),
            "donor_pair_ranges_A": {k: v for k, v in sorted(feasible.items(), key=lambda kv: kv[1][0])[:6]},
            "can_span_zn_zn": bool(feasible)}
if __name__ == "__main__":
    cands = json.load(open("screen_results.json"))["candidates"]
    out = {"zn_zn_reference_distance_A": ZN_ZN, "random_seed": SEED, "conformers_per_molecule": NCONF,
           "results": {}}
    for c in cands:
        r = spans(c["canonical_smiles"]); out["results"][c["id"]] = r
        print(f"{c['id']:20s} donors {r['n_donor_atoms']:<3} confs {r['n_conformers']:<4} "
              f"bridging-feasible donor pairs {r['bridging_feasible_pairs']}  span Zn-Zn: {r['can_span_zn_zn']}")
    json.dump(out, open("geometry_results.json", "w"), indent=2)
    print("all can span:", all(v["can_span_zn_zn"] for v in out["results"].values()))
