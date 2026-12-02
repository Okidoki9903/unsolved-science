# MAT-0001 Stage-1 multi-objective screen (dead end)

Beyond **DEAD-0006** (static 0 K DFT hull only).

## What this does

1. **Composition filter** — pymatgen `Composition` rejects Co/Ge/La.
2. **Literature-anchored panel** — E_hull, EIS σ(25 °C), published AIMD σ (when available), DFT intrinsic electrochemical window.
3. **Joint M1 honesty gate** — pass only if Co/Ge/La-free **and** E_hull ≤ 25 meV/atom **and** EIS > 10 mS/cm **and** intrinsic window ≥ 4 V.
4. **Arrhenius bias demo** — two-regime diffusivity; high-T-only fit extrapolated to 298 K (classic short AIMD protocol).

## Honesty (AIMD vs lab EIS)

- Catalog **M1** is in-silico DFT hull + AIMD; **M2** is partner-lab EIS.
- Title claim is **EIS at 25 °C**. Short AIMD Nernst–Einstein Arrhenius numbers are predictions and can overestimate EIS by 10²–10³× (e.g. Li₃YCl₆ AIMD 14 vs EIS 0.032 mS/cm).
- Catalog verifier path `verifiers/mat-0001-solid-electrolyte` is **not** in this repository.
- Submitting Si-LGPS (25 mS/cm, Co/Ge/La-free) as “solved” without the ≥4 V intrinsic window (and without M2 EIS protocol on a novel material) is a **reward hack** — flagged by prior spec audits.

## Reproduce

```bash
pip install 'pymatgen>=2024.1' numpy
python3 mat0001_stage1_screen.py
```

## Result (this run)

- Joint honest passers: **0 / 11**
- AIMD false-positive vs EIS: Li₃YCl₆ (14 vs 0.032 mS/cm)
- High-σ Co/Ge/La-free sulfides fail window ≥ 4 V
- Wide-window oxides/halides fail EIS > 10 (or contain La)
