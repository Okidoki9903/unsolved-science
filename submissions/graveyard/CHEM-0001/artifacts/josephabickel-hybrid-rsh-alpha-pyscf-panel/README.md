# CHEM-0001 dead-end artifacts

Constraint-gated global / range-separated hybrids and α-tuned PBE-hybrids in PySCF.

## Reproduce

```bash
pip install 'pyscf>=2.4'
python3 chem0001_pyscf_harness.py --basis def2-svp --out chem0001_results.json
```

Runtime ~9 minutes on a single CPU for the full panel (6 reactions × many XC variants + constraint probes).

## Result (def2-SVP, grid level 4)

| Functional | MAE (kcal/mol) | held-out MAE | pass MAE&lt;1 |
|------------|---------------:|-------------:|:------------:|
| PBE0 (best shelf) | 8.83 | 10.92 | no |
| α=0.25 PBE-hybrid (best on dev) | 8.83 | 10.91 | no |
| CAM-B3LYP / ωB97X / SCAN / TPSS | ≫1 | ≫1 | no |

Published ROST61 floor: **1.6 kcal/mol** (PWPB95-D4) — still above catalog **1.0**.

Lieb–Oxford bound: pass on tested hybrids. Stretched H2+ SIE remains large (delocalization error).

## Not a repeat of DEAD-0003

DEAD-0003 covers pure semi-local GGAs. This attempt starts from the suggested next step (exact exchange / RSH) and shows it is **necessary but not sufficient** for the catalog MAE target.
