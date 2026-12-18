# Pressure and chopper comparisons in the J-PARC neutron lifetime data

J-PARC reported four lifetime estimates from 49 gas fills using two pressures and two neutron spin-flip choppers. Its combined estimate was 877.2 s, and the combination had a reported χ² of 15.8 for three degrees of freedom. Desai proposed pressure-dependent detector response and backgrounds as an explanation for variation. The crossover below tests a narrower model in which the same pressure correction applies to both chopper configurations. It also tests linear interpolation against a subsequently presented 75 kPa point. [Fuwa et al., Tables I–III](https://arxiv.org/abs/2412.19519), [Desai (2026), article abstract](https://link.springer.com/article/10.1140/epja/s10050-026-01929-x).

## The four published conditions

| Comparison | Difference in seconds | Statistical SE in seconds | Central differences after cut shifts | Central differences after cut and other shifts |
|---|---:|---:|---:|---:|
| 50 − 100 kPa, old chopper | −2.7 | 8.46 | [−5.4, 2.8] | [−14.8, 12.5] |
| 50 − 100 kPa, new chopper | +16.5 | 4.66 | [13.7, 20.2] | [6.9, 26.6] |
| New − old at 100 kPa | −2.6 | 5.32 | [−7.3, 1.7] | [−16.0, 10.4] |
| New − old at 50 kPa | +16.6 | 8.07 | [12.6, 18.3] | [4.8, 25.4] |
| Difference between the two pressure responses | +19.2 | 9.66 | [10.9, 25.6] | [−5.6, 41.4] |

The statistical SE column assumes independent counting errors across the four sets of fills. The last two columns are deterministic sensitivity exercises. Each quoted asymmetric uncertainty is allowed to act as a signed shift across its entire published range. In the last column, the cut and other shifts add, and all four cells may move independently to favorable endpoints. The resulting intervals are bounds conditional on this shift rule. A jointly realizable nuisance model or a confidence interval would require the underlying covariance. Any single additive shift common to all cells cancels exactly.

For an additive pressure correction shared by the two choppers, the difference at a fixed pressure is invariant. The 50 kPa central gap therefore remains at least 4.8 s under the broad shift rule. For a shared positive multiplicative correction the corresponding invariant is the new/old ratio, which is at least (2935/2919=1.005481) under that same rule. With both a pressure factor and a constant chopper factor, the cross-ratio must be one. The four printed estimates give (12842872/12564301=1.022172), the new pressure ratio divided by the old pressure ratio.

For cell observations (y_i,y_j) with independent statistical variances (v_i,v_j), minimizing the two weighted squared residuals about a common mean gives ((y_i-y_j)^2/(v_i+v_j)). Use the sum over the two pressures to allow arbitrary means at 50 and 100 kPa. When shifted central estimates range over two intervals, replace (lvert y_i-y_jvert) by the distance between the intervals, zero when they overlap. Each pair uses different cells, so both minima are attained simultaneously. If the two pairs have a common additive calibration error, its contribution cancels before the minimization.

The pressure-only fit has χ² = 4.475 for two degrees of freedom using only the printed statistical errors (nominal p = 0.107). The conditional minima with freely adjustable shifts are 2.441 with the cut box and 0.354 with the cut-plus-other box. The latter two numbers describe deterministic profiles with no nominal χ² significance attached. Adding a common chopper intercept leaves only the contrast ((+1,-1,-1,+1)) in the order 100-old, 100-new, 50-old, 50-new. Its exact weighted residual sum is (6144/1555=3.951) for one degree of freedom (nominal p = 0.047). Treating half the width of each cut interval as an independent Gaussian standard error gives p = 0.064. The reduced model is compatible with pressure effects, while the evidence that the pressure response differs by configuration is sensitive to uncertainty assumptions.

Using the printed statistical errors alone, the constant fit is 877.490 s with χ² = 19.556 for three degrees of freedom. The collaboration treated cut-position uncertainties separately and applied globally correlated systematics as common shifts. Its reported combination uses additional details that this fit does not reconstruct. The old and new chopper data come from different run eras. The crossover cannot distinguish the chopper itself from era, changes in gas conditions, signal gain, or other configuration changes. [Fuwa et al., Tables I–III](https://arxiv.org/abs/2412.19519).

## The preliminary 75 kPa point

The collaboration also presented normalized preliminary data at 50, 75 and 100 kPa for the new chopper with the helium–carbon dioxide mixture. Linearity of normalized lifetime in pressure predicts the 75 kPa point at the mean of the plotted 50 and 100 kPa endpoints. At 260 dpi the plotted 75 kPa point exceeds that midpoint by 0.011284 in normalized lifetime, or 1.128 percentage points of the normalization. It exceeds the higher endpoint by 0.003477. If the plotted bars were independent one-standard-error measurements and are symmetrized, the two differences are 1.50 and 0.41 standard errors respectively. The plot gives no covariance for this calculation. The 75 kPa point therefore gives a direction for a curvature check without establishing a departure from either interpolation or monotonicity. At 20 kPa the experiment used pure carbon dioxide, so that point changes two variables and is excluded from the interpolation. The conference figure is analyzed separately because its normalized earlier points need not reproduce Table II and reuse overlapping measurements. [Mishima, CKM 2025, slides 17–20](https://indico.cern.ch/event/1440982/contributions/6591707/attachments/3136283/5565097/Mishima_CKM2025.pdf).

A pressure model for this dataset can be tested against two reported observables, the chopper difference at a fixed pressure and the 75 kPa midpoint contrast within the new setup. A matched comparison with the same gas mixture and calibration would distinguish shared pressure response from a setting-specific bias more directly. This analysis does not determine the true neutron lifetime or resolve the beam–bottle discrepancy.

## Replay

Run from this directory with Python 3.10 or newer.

```bash
python3 verify.py > /tmp/jparc-pressure-results.json
cmp results.json /tmp/jparc-pressure-results.json
```

The two-choice endpoint enumeration checks the exact contrast bounds. An independent floating-point weighted least-squares fit and box-constrained optimization agreed with the reported rational results. The figure readings can be reproduced with Poppler using `pdftoppm -f 19 -l 19 -r 130 -png` and the same command with `-r 260`. Convert vertical pixels using the labeled 1.030 and 0.985 axis lines. Read symbol centers as the midpoints of their colored pixel extents and the bar ends at the black caps. Across the two renderings the largest difference in any center or endpoint distance is 0.0000682. The archived reading sensitivity also allows two pixels per marker at 130 dpi.
