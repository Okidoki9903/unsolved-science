#!/usr/bin/env python3
"""Combinatorial enumeration of the USMBL series around five zinc-binding cores.

Cores and substituents carry a labelled attachment point ([*:1]) and are joined with RDKit's
Chem.molzip, so ring-closure indices can never collide and every product is a real molecule
(each one is re-sanitised before it leaves this module)."""
from rdkit import Chem, RDLogger
RDLogger.DisableLog("rdApp.*")

CORES = {
 "BOX":      ("OB1OCc2cc([*:1])ccc21",            "benzoxaborole"),
 "BOX-COOH": ("OB1OCc2cc([*:1])cc(C(=O)O)c21",    "benzoxaborole + ring carboxylate"),
 "TRZ":      ("OC(=O)c1cn([*:1])nn1",             "1,2,3-triazole-4-carboxylic acid"),
 "THZ":      ("OC(=O)c1csc([*:1])n1",             "thiazole-4-carboxylic acid"),
 "PYZ":      ("OC(=O)c1cc([*:1])n[nH]1",          "pyrazole-3-carboxylic acid"),
}
SUBS = {
 "A1": "[*:1]C(=O)NCC(=O)O",              # glycinamide
 "A2": "[*:1]C(=O)N[C@@H](CO)C(=O)O",     # L-serinamide
 "A3": "[*:1]C(=O)NCCO",                  # ethanolamide
 "A4": "[*:1]C(=O)NCC(=O)NCC(=O)O",       # Gly-Gly amide
 "A5": "[*:1]C(=O)Nc1cnccn1",             # 2-aminopyrazine amide
 "A6": "[*:1]C(=O)Nc1ccncc1",             # 4-aminopyridine amide
 "S1": "[*:1]S(=O)(=O)NCC(=O)O",          # sulfonyl glycine
 "S2": "[*:1]S(=O)(=O)NCCO",
 "S3": "[*:1]S(=O)(=O)Nc1cnccn1",
 "T1": "[*:1]c1cn(CC(=O)O)nn1",           # triazolyl acetic acid
 "T2": "[*:1]c1cn(CCO)nn1",
 "T3": "[*:1]c1cn(CC(=O)NCC(=O)O)nn1",
 "C1": "[*:1]CC(=O)O",                    # acetic acid
 "C2": "[*:1]OCC(=O)O",                   # aryl glycolate ether (stable; replaces an earlier carbonate half-ester)
 "C3": "[*:1]CC(=O)NCC(=O)O",
 "B1": "[*:1]Cc1ccc(cc1)C(=O)O",          # 4-carboxybenzyl
 "B2": "[*:1]Cc1ccc(F)cc1",
 "B4": "[*:1]c1ccc(cc1)C(=O)O",           # 4-carboxyphenyl
 "B5": "[*:1]c1cnc(cn1)C(=O)N",           # pyrazine-2-carboxamide
 "B6": "[*:1]c1ccc(O)cc1C(=O)O",          # salicylate-like (hydroxy-benzoic)
 "B7": "[*:1]c1c[nH]cn1",                 # imidazol-4-yl
 "B8": "[*:1]CCS(=O)(=O)N",               # sulfonamide tail
 "B9": "[*:1]CC(=O)NO",                   # substituted N-hydroxy amide tail
}
N_ONLY = {"C1", "C3", "B1", "B2", "T1", "T2", "T3", "B8", "B9"}   # N-substituents for TRZ

def join(core_smi, sub_smi):
    a, b = Chem.MolFromSmiles(core_smi), Chem.MolFromSmiles(sub_smi)
    if a is None or b is None: return None
    try:
        prod = Chem.molzip(a, b)
        smi = Chem.MolToSmiles(prod)
    except Exception:
        return None
    m = Chem.MolFromSmiles(smi)
    return Chem.MolToSmiles(m) if m is not None else None

def library():
    out = {}
    for cid, (tpl, chemo) in CORES.items():
        pool = {k: v for k, v in SUBS.items() if (k in N_ONLY if cid == "TRZ" else True)}
        for sid, sub in pool.items():
            smi = join(tpl, sub)
            if smi: out[f"USMBL-{cid}-{sid}"] = (smi, chemo)
    return out

if __name__ == "__main__":
    lib = library()
    print(f"{len(lib)} products")
    for k, (s, c) in list(lib.items())[:6]: print(" ", k, s)
