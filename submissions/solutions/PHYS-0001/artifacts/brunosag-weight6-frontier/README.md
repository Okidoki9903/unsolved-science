# PHYS-0001: Weight-6, Rate ≥ 0.15 Quantum LDPC Frontier (`d = 7` to `15`) & 6-Layer Stim Benchmark

This bundle accompanies `submissions/solutions/PHYS-0001/brunosag-weight6-frontier.json` (`PHYS-0001.M1`, superseding `PHYS-0001/rynkatze-bb72-12-6-certified`).

## Primary Live-CI-Certified Payload

- **`payload_100_20_7.json`**: `$[[100, 20, 7]]$` CSS code (rate $k/n = 0.2000$, check weight $6$, max qubit degree $3$ per sector, $4\times 10$ pair-partition CPM lift over $\mathbb{Z}_{10}$).
- Passes `verifiers/phys-0001-qldpc/verify.py` with `verified: true`, `meets_spec_targets: true`, and `distance_status: "exact"` via the verifier's own meet-in-the-middle routine (`d_X = 7`, `d_Z = 7`).

## Full Pareto Frontier (31 Pareto-Optimal Codes Across 45 Certified Codes)

Using pair-partition CPM lifts (Okada–Kasai, arXiv:2607.14091) over higher-girth degree-2 base column graphs—progressing from $4\times 10$ ($K_4$, permanent ceiling $10$) and $5\times 12$ ($\Theta(2,2,2)$, permanent ceiling $12$) to girth-6 $8\times 19$ $\Theta(3,3,3)$ (permanent ceiling $18$), $7\times 17$, $8\times 20$ Cube $Q_3$, and $6\times 15$ $K_{3,3}$—we obtained **45 certified weight-6 codes** at rate $k/n \ge 0.15$ (**31 Pareto-optimal in $(n, k, d)$**), all with check weight $6$, qubit degree $\le 3$ per sector, and exact certified distances $d = 7 \dots 15$:

| Code | Rate $k/n$ | Template & Lift | Exact $(d_X, d_Z)$ | Exact Certification |
|---|---:|---|---|---|
| `[[100,20,7]]` | 0.2000 | $4\times 10$, $\mathbb{Z}_{10}$ | $(7, 7)$ | Live `verify.py` MITM (`exact`) + `certify.py` |
| `[[110,22,7]]` | 0.2000 | $4\times 10$, $\mathbb{Z}_{11}$ | $(7, 7)$ | Live `verify.py` MITM (`exact`) + `certify.py` |
| `[[130,26,7]]` | 0.2000 | $4\times 10$, $\mathbb{Z}_{13}$ | $(7, 7)$ | Live `verify.py` MITM (`exact`) + `certify.py` |
| `[[132,23,7]]` | 0.1742 | $5\times 12$, $\mathbb{Z}_{11}$ | $(7, 7)$ | Live `verify.py` MITM (`exact`) + `certify.py` |
| `[[120,24,8]]` | 0.2000 | $4\times 10$, $\mathbb{Z}_{12}$ | $(8, 8)$ | `certify.py` + cap-lifted `verify.py` MITM + `certify_indep.cpp` |
| `[[130,26,8]]` | 0.2000 | $4\times 10$, $\mathbb{Z}_{13}$ | $(8, 8)$ | `certify.py` + cap-lifted `verify.py` MITM + `certify_indep.cpp` |
| `[[240,48,9]]` | 0.2000 | $4\times 10$, $\mathbb{Z}_{24}$ | $(9, 9)$ | `certify.py` + `certify_indep.cpp` |
| `[[300,50,10]]` | 0.1667 | $5\times 12$, $\mathbb{Z}_{25}$ | $(10, 10)$ | `certify.py` |
| `[[324,55,10]]` | 0.1698 | $5\times 12$, $\mathbb{Z}_{27}$ | $(10, 10)$ | `certify.py` |
| `[[580,116,10]]` | 0.2000 | $8\times 20\,(Q_3)$, $\mathbb{Z}_{29}$ | $(10, 10)$ | `certify.py` + `certify_indep.cpp` |
| `[[420,70,11]]` | 0.1667 | $5\times 12$, $\mathbb{Z}_{35}$ | $(11, >11)$ | `certify.py` |
| `[[492,82,12]]` | 0.1667 | $5\times 12$, $\mathbb{Z}_{41}$ | $(12, 12)$ | `certify.py` |
| `[[731,129,12]]` | 0.1765 | $7\times 17$, $\mathbb{Z}_{43}$ | $(12, 12)$ | `certify.py` + `certify_indep.cpp` |
| `[[817,129,13]]` | 0.1579 | $8\times 19\,\Theta(3,3,3)$, $\mathbb{Z}_{43}$ | $(13, 13)$ | `certify_indep.cpp` (zero-symmetry) |
| `[[1349,213,14]]` | 0.1579 | $8\times 19\,\Theta(3,3,3)$, $\mathbb{Z}_{71}$ | $(>14, 14)$ | `certify_indep.cpp` (zero-symmetry) |
| `[[1577,249,15]]` | 0.1579 | $8\times 19\,\Theta(3,3,3)$, $\mathbb{Z}_{83}$ | $(15, 15)$ | `certify_indep.cpp` (zero-symmetry, $1.126\times 10^{10}$ nodes) |

All 31 Pareto-optimal codes can be regenerated deterministically from `records.json` via `rebuild.py` and verified locally:

```bash
python3 rebuild.py --list
python3 rebuild.py "[[1577,249,15]]" -o /tmp/payload_1577_249_15.json
python3 ../../../../tools/unsolved.py verify PHYS-0001 /tmp/payload_1577_249_15.json
python3 certify.py payload_100_20_7.json
```

## 6-Layer Stim Circuit-Level Benchmark (1,055,907 Shots)

Optimized 6-layer hook-resistant CNOT schedules (`dem_report.json`) and Stim 1.16.0 memory experiments across 12 codes (both $Z$ and $X$ bases, $d$ rounds, uniform depolarizing noise $p \in [0.15\%, 0.70\%]$, `stim_analysis.json`):

- **Rate-1/6 crossings ($p_{\mathrm{th}}$ on per-round $\varepsilon_L = 1-(1-P_L)^{1/d}$):** $0.33\text{–}0.34\%$ under BP50/OSD-CS7 ($Z$, $d=7\dots 10$, 95% CI $0.29\text{–}0.36\%$); $0.30\text{–}0.37\%$ ($Z$) and $0.34\text{–}0.40\%$ ($X$) under BP50/LSD-CS4 ($d=7\dots 12$).
- **Rate-1/5 crossings ($k/n = 0.20$):** $0.35\text{–}0.36\%$ under BP50/OSD-CS7 ($Z$ & $X$, $d=7,8,9$, 95% CI $0.32\text{–}0.38\%$).
- **Per-round break-even pseudo-thresholds:** up to $0.644\%$ ($\varepsilon_L = kp$; $0.605\%$ exact $1-(1-p)^k$) on `[[300,50,10]]`, $0.639\%$ on `[[492,82,12]]` ($X$), and $0.628\%$ at rate $0.20$ on `[[150,30,8]]` ($Z$).

## Honest Scope Limits

- These are **finite-size abelian cyclic lifts** of fixed base templates (not bivariate bicycle codes and not an asymptotic $d \ge \Omega(\sqrt{n})$ family); distance per template remains permanently bounded by Smarandache–Vontobel permanent obstructions.
- Circuit-level crossings ($0.33\text{–}0.40\%$) and break-even pseudo-thresholds ($\le 0.644\%$) remain below the $0.8\%$ bar of `PHYS-0001.M2` (consistent with the merged spec audit `PHYS-0001/ihatesas-m2-threshold-rate-bound`).
