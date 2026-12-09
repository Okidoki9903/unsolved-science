# Bounds on domestic equity overweight without market-cap weights

In the 2020 Global Capital Allocation Project fund sample, at least **three of seven** consistently observed fund domiciles overweight their own market under every common world benchmark. At least **two** exceed that benchmark by more than **10 percentage points**. The smallest possible largest overweight is **22.44 percentage points**, or **0.2928** on the usual normalized home-bias scale. These bounds use the lowest reported home share for each domicile across three issuer mappings. In every year from 2005 through 2018, at least four of the seven overweight home under that same rule. [GCAP data release](https://www.globalcapitalallocation.com/data).

| Panel and year | Fund domiciles | Minimum overweight | Minimum overweight by more than 10 pp | Smallest possible worst gap | Smallest possible worst normalized bias |
|---|---:|---:|---:|---:|---:|
| Balanced, 2005 | 7 | 4 | 3 | 33.93 pp | 0.4241 |
| Balanced, 2010 | 7 | 4 | 3 | 29.78 pp | 0.3979 |
| Balanced, 2015 | 7 | 4 | 3 | 27.00 pp | 0.3485 |
| Balanced, 2020 | 7 | 3 | 2 | 22.44 pp | 0.2928 |
| All available, 2020 | 8 | 4 | 3 | 25.33 pp | 0.3166 |

The balanced 2020 sample has USD 22.53 trillion in the measured equity books. Even a benchmark chosen to minimize total positive home excess leaves at least USD 687.2 billion of excess, or 3.05% of those books. That amount is the size of the overweight across the sampled portfolios under the best-fitting allocation, measured using the observed book sizes. It does not estimate traded amounts or net international flows.

## Source and comparison

These data are based on the work in Maggiori et al. (2020) and Coppola et al. (2021) and were obtained from the Global Capital Allocation Project. Use the aggregate-position file and the three equity bilateral-country-share files from the main Global Fund Holdings Summary Statistics archive. The domicile is the mutual fund or ETF's legal domicile. Domestic shares are the rows with the same issuer and investor code, including the authors' EMU aggregate. The seven balanced groups are Canada, Switzerland, Denmark, EMU, the United Kingdom, Norway, and the United States. These groups have disjoint issuer definitions within each year. The published country-detail EMU files are excluded, so member states are counted only inside EMU. Keep all nine available groups as a sensitivity panel, with eight in 2005 and 2020. There are 142 linked group-years. [Maggiori, Neiman and Schreger (2020)](https://doi.org/10.1086/705688) · [Coppola et al. (2021), replication files](https://github.com/global-capital-allocation-project/redrawing-the-map) · [GCAP file definitions and coverage](https://globalcapitalallocation.s3.us-east-2.amazonaws.com/FundHoldingsStatistics_ReadMe.pdf).

For each group use the minimum home share across the resident-issuer, tax-haven-only remapping and full-nationality mappings. Each map-specific bound is in the artifact. The groupwise minimum yields a conservative result even if the observed share is chosen separately among those mappings for each group, and even if the benchmark itself depends on the mapping. The optimizing benchmark may differ by year and by statistic. Fund domiciles do not necessarily match households' residences, especially for EMU funds, and these results identify neither the overweight domiciles individually nor its causes.

## Identification from the shared benchmark

Let (h_i) be the domestic share for group (i) and (w_ige0) its world market weight. The groups are disjoint, so (sum_i w_ile1), with the residual assigned anywhere outside the panel.

To make a group's gap (h_i-w_i) at most (q), give that group at least (max(0,h_i-q)) in world weight. Sort these minimum weights from smallest to largest. The longest prefix with sum at most one is the maximum number of groups whose gaps can be at most (q). Assign each of them its minimum weight to see attainment. The complement of that count gives the reported minimum number of groups above the cutoff.

For the minimax gap, let (S_k) be the sum of the (k) largest domestic shares. The smallest feasible maximum gap is
[
maxleft(0, max_{kgeq1}rac{S_k-1}{k}ight).
]
The normalized measure is (b_i=(h_i-w_i)/(1-w_i)). For (b_ile b<1), the group requires (w_igemax(0,(h_i-b)/(1-b))). Therefore its minimax value is
[
maxleft(0, max_{kgeq2}rac{S_k-1}{k-1}ight).
]
Both follow by summing the required shares over the active prefix. Assigning the minimum weights at the displayed thresholds constructs a common benchmark that attains the corresponding bound.

For positive dollar excess, let (V_i) be the reported size of group (i)'s equity portfolio. The quantity minimized is (sum_i V_imax(h_i-w_i,0)). A unit of extra benchmark weight allocated below group (i)'s home share removes (V_i) units of excess. Allocate available weight in descending order of (V_i), capping each allocation at its home share. The marginal remaining portfolio size also supplies a dual bound on the removable excess, checked exactly in the verifier.

## Replay

The Python program uses exact fractions for all comparisons and records the displayed normalized bounds as rational numbers. Exhaustive subset checks validate both count thresholds on every panel and basis. Independently implemented linear programs agreed with the three real-valued objectives for all 32 panel-year envelopes. The archive's reported shares are rounded, so the program also repeats the bounds after subtracting one part per million from each minimum. The count bounds and stated 2020 precision survive that sensitivity.

```sh
curl -fL https://globalcapitalallocation.s3.us-east-2.amazonaws.com/GCAP_FundHoldingsStatistics.zip -o fund.zip
python3 -B verify.py fund.zip > replay.json
cmp results.json replay.json
```

The verifier checks the SHA-256 of the public archive before use. Use Python 3.11 or newer.
