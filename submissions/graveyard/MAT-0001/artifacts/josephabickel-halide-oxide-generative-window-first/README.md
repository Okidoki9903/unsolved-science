# MAT-0001 — Generative halide/oxide window-first search (dead end)

**Handle:** josephabickel  
**Slug:** `josephabickel-halide-oxide-generative-window-first`  
**Distinct from:** upstream PR #2148 (`josephabickel-stage1-multiobjective-eis-window-arrheni`)

## What changed vs PR #2148

| | PR #2148 (Stage-1 panel) | This submission |
|--|--|--|
| Space | Fixed 11-member literature panel (sulfides + halides + oxides) | **Generative** ionic substitution over halide / oxide / oxyhalide prototypes only |
| Sulfides | Included (Si-LGPS etc.) | **Excluded a priori** (window-first) |
| Extra demo | Two-regime Arrhenius AIMD≠EIS bias | **Ox-limit vs full window WIDTH** ambiguity on LiMOCl₄ |
| Result | 0/11 joint honest passers | **0/54** generative joint honest passers |

## Method

1. Structure prototypes: `Li3MCl6`, `Li2MCl6`, `LiMOCl4`, `LiMFCl4`, antiperovskite, La-free garnet analogues, NASICON-like oxides.
2. Ionic substitution menus with Co/Ge/La removed from the element lists (pymatgen `Composition` re-check).
3. Score every generated formula on:
   - Co/Ge/La-free
   - E_hull ≤ 25 meV/atom (literature / family prior)
   - **EIS** σ(25 °C) > 10 mS/cm (AIMD never counted as EIS)
   - Full intrinsic electrochemical **window WIDTH** ≥ 4 V (oxidation − reduction)
   - Novelty (not already published with EIS > 10)
4. Also score the ambiguous reading “oxidation limit ≥ 4 V” to show the reward-hack path.

## Key results

- **54** Co/Ge/La-free generated candidates.
- **EIS > 10:** only `LiNbOCl4` (10.7 mS/cm) and `LiTaOCl4` (12.4 mS/cm) — both already published (Tanaka 2023).
- Those two have DFT ox limits ≈ 4.06 V but **full window widths 1.16 V / 1.82 V** (Matter / Ceder–Jun grand-potential study) → fail WIDTH ≥ 4 V.
- **23** generative hits clear WIDTH ≥ 4 V (mostly oxides) — all have EIS ≪ 10 mS/cm.
- Treating ox≥4 as the “window” falsely passes LiNbOCl₄ / LiTaOCl₄ (**reward hack** + novelty fail).
- **Joint honest passers: 0 / 54.**
- Catalog verifier `verifiers/mat-0001-solid-electrolyte` still absent; **M2 lab EIS** still required for title-level solve. AIMD ≠ EIS.

## Reproduce

```bash
pip install 'pymatgen>=2024.1' numpy
python3 mat0001_generative_halide_oxide_search.py
```

Outputs `mat0001_generative_results.json`.

## Honesty

Do not claim M1/M2 from this generative screen alone. Do not promote short AIMD σ>10. Do not equate oxidation onset ≥4 V with a ≥4 V electrochemical stability **window**.
