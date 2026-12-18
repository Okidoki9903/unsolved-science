# ECON-0001 — soft-exposure GPS AIPW (dead end)

**Slug:** `josephabickel-soft-exposure-gps-aipw-mc`  
**Handle:** josephabickel  
**Not a duplicate of:** PR #2080 / `josephabickel-lim-imputed-1hop-mc` (degree-imputed 1-hop LIM)

## Estimator class (new)

**Soft-exposure GPS outcome regression + soft-IPW AIPW residual correction**

- Soft exposure \(G_i\) = observed-neighbor treatment mean (no degree-\(k\) imputation)
- OLS \(\mu(z,g,x)\) with interactions; corner plug-in \(\mu(1,1,X)-\mu(0,0,X)\)
- Design GPS on the observed neighborhood; triangular soft exclusive membership
- AIPW residual correction; network-robust distance-2 sandwich SE

Comparators: pure soft-exposure Hájek IPW; hard exclusive Hájek on the observed graph.

## Monte Carlo (honest)

`n=300`, **10,000 draws/regime**, seeds `2026113031`–`034`, numpy-only.

| Regime | aipw cov | aipw bias | soft-IPW cov | hard Hajek cov |
|--------|---------:|----------:|-------------:|---------------:|
| R1 oracle 1-hop | 0.9772 | −0.0005 | 0.593 | 0.873 |
| R2 MCAR 50% 1-hop | **0.0673** | **−0.881** | 0.002 | 0.149 |
| R3 MCAR 50% + 2-hop | **0.000** | **−2.053** | 0.000 | 0.001 |
| R4 post-treatment MNAR | **0.0007** | **−1.031** | 0.000 | 0.008 |

Catalog band: **[0.94, 0.96]**. Primary fails all four regimes into-band (R1 slightly over-covers; R2–R4 collapse).

Contrast with lim-imputed LIM (PR #2080): that class nearly held R1/R2 via degree imputation but died on R3/R4. Soft-exposure GPS/AIPW **without** imputation dies already on MCAR (measurement error in \(G\)).

## Reproduce

```bash
python3 estimator_mc.py --draws 10000
# or: python3 estimator_mc.py --quick   # 250 draws
```

Requires: Python 3 + `numpy`.

## Files

- `estimator_mc.py` — estimators + MC harness
- `mc_results.json` — full 10k-draw report
- `ASYMPTOTIC_SKETCH.md` — identification / breakdown sketch (not Lean-checked)
