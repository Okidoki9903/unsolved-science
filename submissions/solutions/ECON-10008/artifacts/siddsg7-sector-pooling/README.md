# Pooling industries can reverse the sign of a domestic trade comparison

In the 2022 Germany–Netherlands quartet, the geometric domestic-to-cross-border ratio is **0.815 for carpets and rugs** and **0.524 for other wood products**. Summing the two industries' flows first gives a ratio of **1.971**. Both industries individually have a smaller domestic flow product, while the pooled domestic flow product is greater.

The result concerns a descriptive trade ratio built out of both countries' domestic and bilateral flows. Gravity-model border frictions require a structural model and an identification strategy. The earlier catalog audit established a separate dependence on domestic-flow coverage. Here each comparison uses complete and unchanged four-way flows in both constituent industries. [ITPD-E R2025 release](https://www.usitc.gov/data/gravity/gravity_portal_itpd_e) · [Anderson and van Wincoop (2003)](https://doi.org/10.1257/000282803321455214) · [Earlier catalog audit](../../jakeybakeypants-spec-audit-domestic-flows-and-coverage.json)

## What changes under pooling

For industry `i`, write `a_i,b_i` for the two domestic flows and `x_i,y_i` for the opposing international flows. On positive observed quartets define

```text
q_i = sqrt(a_i b_i / (x_i y_i)).
Q = sqrt[(sum a_i)(sum b_i) / ((sum x_i)(sum y_i))].
```

A value above one means that, for the specified support, the domestic flow product exceeds the cross-border product. Its log has the same sign and equals the geometric home-trade log wedge.

Let `S_D = sum sqrt(a_i b_i)` and `S_F = sum sqrt(x_i y_i)`. Define alignment factors `rho_D = sqrt[(sum a_i)(sum b_i)] / S_D` and `rho_F = sqrt[(sum x_i)(sum y_i)] / S_F`. Both factors are at least one by Cauchy–Schwarz. Equality holds when the two corresponding industry profiles are proportional. With weights `w_i = sqrt(x_i y_i) / S_F`,

```text
Q = (sum w_i q_i) rho_D / rho_F.
```

The weighted industry ratio and pooled-flow ratio differ by information about the distribution of flows across industries. In the Germany–Netherlands example the weighted ratio is **0.6564**, the domestic factor is **3.3216**, and the foreign factor is **1.1062**. German domestic flow is larger in the wood-products industry and Dutch domestic flow is larger in carpets. Their sums retain both large domestic entries, whereas the within-industry products each pair one large domestic entry with a small one.

A sharp universal bound follows for fixed foreign flows. If all `q_i >= q0 > 0`, then `Q >= q0 / rho_F`. For any qualifying foreign profile equality is attainable by choosing `a_i=b_i=q0 sqrt(x_i y_i)` in every industry. Thus the industry-wise lower bound `q0` guarantees `Q >= 1` for every consistent domestic profile exactly when `q0 >= rho_F`. When the two cross-border flow profiles are proportional this reduces to `q0 >= 1`. With nonproportional foreign profiles, an industry-wise preference for domestic trade can also reverse in theory. For example, two industries with domestic flows of 12 in each country, and international profiles `x=(100,1)`, `y=(1,100)`, have individual ratios of 1.2 and a pooled ratio of `24/101`.

## R2025 observations

The calculation uses AUT, BEL, DEU, DNK, ESP, FIN, FRA, ITA, NLD, POL, PRT and SWE from 2018 through 2023. For every year and unordered country pair, include an industry only when both domestic and both directional international flows are observed and strictly positive. Enumerate every unordered pair of eligible industries whose two ratios are strictly on the same side of one. The two-industry calculation pools each of the four cells across the same two industries. Products and sums are compared as integers scaled from the published decimals. [USITC file format and trade units](https://www.usitc.gov/data/gravity/itpde_guide/file_format/) · [USITC R2025 technical documentation](https://www.usitc.gov/publications/332/working_papers/lsy_itpd_e_r2025.pdf)

| Year | Positive complete industry quartets | Both industry ratios below one | Pooled ratio above one | Both industry ratios above one | Pooled ratio below one |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2018 | 3,879 | 34 | 9 | 118,683 | 0 |
| 2019 | 3,927 | 31 | 9 | 122,646 | 0 |
| 2020 | 3,650 | 10 | 0 | 107,947 | 0 |
| 2021 | 3,785 | 31 | 3 | 113,802 | 0 |
| 2022 | 3,869 | 51 | 15 | 118,711 | 0 |
| 2023 | 262 | 0 | 0 | 507 | 0 |
| **All** | **19,372** | **157** | **36** | **582,296** | **0** |

The 36 reversals span 20 country-pair-years. In 31, the industries are in the same USITC broad sector. Four have `flag_mirror = 0` in all four cross-border observations. The 2022 Germany–Netherlands example is in both groups. In 33 of the 36 reversals, the signs of both industry ratios and the pooled ratio survive independent ±1% perturbations to all eight observed flows. For that sensitivity check each ratio can change by at most a factor of `101/99` or its reciprocal. This is a numerical sensitivity scenario with fixed input support. The narrower 2023 complete sample is visible in the counts.

The featured flows are in millions of current US dollars. Industry codes and names follow the release. [USITC industry list](https://www.usitc.gov/data/gravity/gravity_portal_itpd_e_additional_downloads)

| 2022 industry | DEU → DEU | NLD → NLD | DEU → NLD | NLD → DEU | Square-root ratio |
| --- | ---: | ---: | ---: | ---: | ---: |
| 56, Carpets and rugs | 25.061276 | 169.836304 | 36.464481 | 175.806320 | 0.814825 |
| 69, Other wood products and articles of cork/straw | 824.195456 | 3.04762425 | 109.051668 | 83.944497 | 0.523822 |
| Sum | 849.256732 | 172.88392825 | 145.516149 | 259.750817 | 1.970892 |

## Replay

The source is the official R2025 archive without country or industry names. It is about 626 MB compressed. The script hashes the archive and the exact projected rows, uses scaled integers for sign and sensitivity checks, and outputs every detected reversal. A separate SQLite self-join with integer-product checks reproduced all same-sign sample sizes and reversal counts.

```sh
curl -fsSLO https://www.usitc.gov/data/gravity/itpd_e/r2025/ITPD_E_R2025_no_names.zip
python3 analyze.py --archive ITPD_E_R2025_no_names.zip --selection selected.csv > replay.json
cmp replay.json results.json
```
