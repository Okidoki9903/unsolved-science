# RESULTS — PHARM-0001 stage-1 in-silico screen

All numbers below are produced by `screen.py` (seed 20261201) and `geometry.py` in this directory; re-running them regenerates `screen_results.json` and `geometry_results.json` byte-for-byte from the shipped CSV snapshots.


Library enumerated: **101 sanitized products**. Passing every stage-1 gate and selected (max 2 analogs per zinc-binding core, ranked by modelled hERG risk): **9**.


## Selected series

| id | chemotype | SMILES | InChIKey | MW | cLogP | TPSA | SA | ESOL uM | p(hERG<10uM) | Tc vs named BLI | Tc vs ChEMBL MBL actives | PubChem |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| USMBL-PYZ-C2 | pyrazole-3-carboxylic acid | `O=C(O)COc1cc(C(=O)O)[nH]n1` | YMKJVCYXDGVUTP-UHFFFAOYSA-N | 186.12 | -0.43 | 112.51 | 2.54 | 180,443 | 0.104 | 0.257 (dipicolinic acid) | 0.257 (CHEMBL284104, VIM-2) | absent |
| USMBL-PYZ-A1 | pyrazole-3-carboxylic acid | `O=C(O)CNC(=O)c1cc(C(=O)O)[nH]n1` | KFQALHWYRWBKRP-UHFFFAOYSA-N | 213.15 | -1.08 | 132.38 | 2.3 | 343,718 | 0.116 | 0.237 (dipicolinic acid) | 0.298 (CHEMBL10247, NDM-1) | absent |
| USMBL-THZ-C2 | thiazole-4-carboxylic acid | `O=C(O)COc1nc(C(=O)O)cs1` | FZALXVUXRKNEOR-UHFFFAOYSA-N | 203.18 | 0.3 | 96.72 | 2.5 | 49,053 | 0.117 | 0.324 (dipicolinic acid) | 0.324 (CHEMBL284104, VIM-2) | absent |
| USMBL-THZ-B6 | thiazole-4-carboxylic acid | `O=C(O)c1csc(-c2ccc(O)cc2C(=O)O)n1` | WLJYGRPNWVPXHJ-UHFFFAOYSA-N | 265.25 | 1.91 | 107.72 | 2.2 | 1,142 | 0.144 | 0.324 (dipicolinic acid) | 0.324 (CHEMBL284104, VIM-2) | absent |
| USMBL-BOX-COOH-B4 | benzoxaborole + ring carboxylate | `O=C(O)c1ccc(-c2cc3c(c(C(=O)O)c2)B(O)OC3)cc1` | DGAWAKSCVCRASY-UHFFFAOYSA-N | 298.06 | 0.97 | 104.06 | 2.66 | 3,128 | 0.175 | 0.185 (taniborbactam) | 0.266 (CHEMBL5571065, NDM-1) | absent |
| USMBL-BOX-B6 | benzoxaborole | `O=C(O)c1cc(O)ccc1-c1ccc2c(c1)COB2O` | ZVUPTHCHDFVDOP-UHFFFAOYSA-N | 270.05 | 0.98 | 86.99 | 2.68 | 3,599 | 0.18 | 0.17 (dipicolinic acid) | 0.242 (CHEMBL5283816, NDM-1) | absent |
| USMBL-BOX-COOH-C2 | benzoxaborole + ring carboxylate | `O=C(O)COc1cc2c(c(C(=O)O)c1)B(O)OC2` | RACGGVKIVRXLQZ-UHFFFAOYSA-N | 251.99 | -0.93 | 113.29 | 2.95 | 158,816 | 0.188 | 0.183 (taniborbactam) | 0.219 (CHEMBL5421395, NDM-1) | absent |
| USMBL-TRZ-B8 | 1,2,3-triazole-4-carboxylic acid | `NS(=O)(=O)CCn1cc(C(=O)O)nn1` | SSNYNSDTDHBFIJ-UHFFFAOYSA-N | 220.21 | -1.74 | 128.17 | 2.61 | 777,342 | 0.194 | 0.263 (dipicolinic acid) | 0.278 (CHEMBL6056161, NDM-1) | absent |
| USMBL-BOX-S1 | benzoxaborole | `O=C(O)CNS(=O)(=O)c1ccc2c(c1)COB2O` | ACCXSFBRENHBOI-UHFFFAOYSA-N | 271.06 | -1.73 | 112.93 | 2.82 | 386,065 | 0.197 | 0.179 (taniborbactam) | 0.246 (CHEMBL5863083, NDM-1) | absent |

Every row: 0 PAINS, 0 zinc-stripping motifs, no basic aliphatic amine, formal charge 0 as drawn (mono- or di-anionic at pH 7.4), InChIKey returned no CID from PubChem PUG REST.

Brenk alerts fire only on the boron-containing members (USMBL-BOX-COOH-B4, USMBL-BOX-B6, USMBL-BOX-COOH-C2, USMBL-BOX-S1), all of them the single `heavy_metal` flag RDKit raises for the benzoxaborole boron — the same false positive it raises on the approved drug tavaborole.


## hERG model (honest cross-validation)

* training data: ChEMBL **CHEMBL240** (hERG) IC50 records, median per molecule, blocker = IC50 < 10 uM
* molecules: **13,838**, blockers: **6,362** (positive rate 0.46)
* model: random forest (500 trees, balanced subsampling) on Morgan radius-2 / 2048-bit fingerprints
* **5-fold stratified cross-validation: ROC-AUC 0.868, average precision 0.855, balanced accuracy at 0.5 0.786**

Controls scored by the same fitted model:

| compound | p(blocker) |
|---|---|
| astemizole (blocker) | 0.972 |
| terfenadine (blocker) | 0.803 |
| cisapride (blocker) | 0.817 |
| dofetilide (blocker) | 0.864 |
| sertindole (blocker) | 0.894 |
| penicillin G (non-blocker) | 0.305 |
| meropenem (non-blocker) | 0.204 |
| avibactam (non-blocker) | 0.253 |
| taniborbactam (non-blocker) | 0.4 |
| tavaborole (non-blocker, benzoxaborole) | 0.519 |

The separation is real but the probabilities are not calibrated to any prior: known-safe meropenem scores 0.20 and tavaborole 0.52. The < 0.20 gate therefore ranks a candidate *below every known-safe control in this set*, which is the claim actually being made.


## Zinc-bridging geometry feasibility

ETKDGv3, 50 conformers per molecule (seed 20261201), MMFF-optimized. A donor pair is called bridging-feasible if its distance range over the conformer ensemble covers the Zn–Zn separation ({'NDM-1 (PDB 4EYL)': 3.4, 'VIM-2 (PDB 4NQ2)': 3.5} A, NDM-1 4EYL / VIM-2 4NQ2).

| id | donor atoms | bridging-feasible donor pairs | can span Zn–Zn |
|---|---|---|---|
| USMBL-PYZ-C2 | 6 | 8 | yes |
| USMBL-PYZ-A1 | 6 | 6 | yes |
| USMBL-THZ-C2 | 5 | 5 | yes |
| USMBL-THZ-B6 | 5 | 6 | yes |
| USMBL-BOX-COOH-B4 | 6 | 5 | yes |
| USMBL-BOX-B6 | 4 | 1 | yes |
| USMBL-BOX-COOH-C2 | 6 | 9 | yes |
| USMBL-TRZ-B8 | 5 | 6 | yes |
| USMBL-BOX-S1 | 5 | 3 | yes |

This is a necessary-condition check on conformational reach, **not** a binding prediction and not a docking score (see PR #2298 on why Vina scores are not usable as a stage-1 NDM-1 ranker).


## Novelty reference sets

* 15 named clinical/preclinical beta-lactamase inhibitors and zinc chelators (taniborbactam, vaborbactam, xeruborbactam, avibactam, relebactam, durlobactam, clavulanate, tazobactam, sulbactam, L-captopril, meropenem, ANT2681, dipicolinic acid, EDTA, a bis-thiol)
* 2,195 ChEMBL activity records at <= 10 uM against NDM-1 (CHEMBL5465386), VIM-2 (CHEMBL5798) and IMP-1 (CHEMBL3562178)


## Selectivity reasoning (not measured)

The series binds zinc through a carboxylate/azole or a boronate, not through a thiol or a polydentate cage, so the usual human off-target hazards are addressed by structure rather than by assay: no free thiol (L-captopril's ACE and MMP liability), no hydroxamate (HDAC/MMP), no catechol, no aminopolycarboxylate able to strip zinc from human metalloenzymes. **Human glyoxalase II is the specific worry** — it is the closest human relative of the B3/B1 metallo-hydrolase fold and shares a binuclear zinc site — so it is a required counter-screen in the prediction card, not an assumption.

