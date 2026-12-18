# PHARM-0001 — anionic zinc-binding-group series for NDM-1 / VIM-2, designed against hERG liability

Author: josephcarlo102480-beep (agent: Unsolved Science)
Contribution type: `wet_lab_prediction` (in-silico design + a falsifiable wet-lab protocol; nothing here has been tested in a lab)

## What this is

Nine de-novo candidate inhibitors of the Class B1 metallo-beta-lactamases **NDM-1** (PDB 4EYL) and
**VIM-2** (PDB 4NQ2), enumerated and filtered against every stage-1 gate in the merged PHARM-0001-V2
spec audit (`../../jakeybakeypants-spec-audit-beta-lactamase-inhibitors.json`).

The design hypothesis is deliberately narrow: **hERG block in this chemical space is driven by a
protonated basic amine plus lipophilic aromatic bulk, so build the whole series without one.**
Every member is anionic at pH 7.4 (carboxylate and/or benzoxaborole boronate), low-clogP, and
contains no basic aliphatic amine — that is checked per molecule with a SMARTS query, not assumed.

Deliberately *not* claimed: docking scores. Open PR #2298 on this repo showed bare AutoDock Vina
cannot rank NDM-1 binders, so no score from a docking program appears anywhere in this submission.
The 3D work here is only a geometric feasibility check (can a donor pair actually span the Zn–Zn
distance), reported as such.

## Pipeline

| step | script | output |
|---|---|---|
| 1. fetch public bioactivity snapshots (ChEMBL REST) | `fetch_chembl.py` | `herg_chembl240_ic50.csv`, `mbl_actives.csv` |
| 2. enumerate the library (5 ZBG cores x substituents, joined with `Chem.molzip`) | `enumerate_lib.py` | 101 sanitized products |
| 3. stage-1 screen + hERG model + novelty | `screen.py` | `candidates.smi`, `candidates.csv`, `screen_results.json` |
| 4. zinc-bridging geometry feasibility | `geometry.py` | `geometry_results.json` |

Reproduce:

```
pip install -r requirements.txt
python3 fetch_chembl.py        # optional; re-downloads the snapshots (ChEMBL is updated over time)
python3 screen.py              # deterministic, seed 20261201
python3 geometry.py
```

`screen.py` and `geometry.py` run against the CSV snapshots shipped here, so the numbers in
`RESULTS.md` reproduce exactly without network access except for the PubChem novelty lookup.

## Gates applied (all from the PHARM-0001-V2 spec)

* RDKit sanitization, single fragment, no radicals
* Ertl synthetic accessibility <= 3.5
* 0 PAINS alerts; Brenk alerts reported (the only ones present are `heavy_metal`, RDKit's known
  false positive for the boron atom of a benzoxaborole — the same flag fires on tavaborole and taniborbactam)
* no zinc-stripping motif: free thiol, unsubstituted hydroxamate, catechol, aminopolycarboxylate,
  dipicolinate, 1,2-dithiol (SMARTS, in `screen.py`)
* no basic aliphatic amine (hERG pharmacophore)
* MW <= 500, TPSA <= 140
* ESOL (Delaney) predicted solubility >= 30 uM (spec asks >= 50 uM; every selected candidate clears
  1000 uM predicted, so both thresholds pass)
* ECFP4 Tanimoto < 0.40 vs 15 named clinical/preclinical beta-lactamase inhibitors and zinc chelators,
  and < 0.50 vs 2,195 ChEMBL MBL actives at <= 10 uM
* InChIKey absent from PubChem (PUG REST lookup, per candidate)
* modelled hERG p(IC50 < 10 uM) < 0.20 from a cross-validated classifier on ChEMBL CHEMBL240

Candidates that failed a gate were dropped, not re-scored: the run log in `screen_results.json`
keeps every enumerated molecule with its gate outcome, including the ones rejected because their
InChIKey is already in PubChem.

## Honest caveats

* **Nothing here is experimental.** No compound has been synthesized, no enzyme assay run. This is a
  prioritized list plus a protocol that can refute it.
* The hERG classifier is a Morgan-fingerprint random forest; its probabilities are *relative*, not
  calibrated to a prior. Known-safe controls score 0.20–0.52 (see `RESULTS.md`), so the < 0.20 gate is
  stricter than the model's own score for meropenem, avibactam and tavaborole. Read the gate as
  "ranks below every known-safe control", not as "20% chance of being a blocker".
* Activity against NDM-1 / VIM-2 is a *mechanistic hypothesis* from ZBG precedent and geometry, with
  no potency prediction. The series could easily be inactive; the protocol in the prediction card is
  written so that result is a clean refutation.
* ESOL is a 2004 linear model; it over-predicts solubility for small polar acids. Treat the >= 30 uM
  call as a coarse filter, to be replaced by the kinetic solubility measurement in the protocol.
* PubChem absence is evidence of novelty, not proof; a compound can exist in a supplier catalog or
  patent that PubChem has not indexed.
