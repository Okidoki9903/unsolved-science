# A rank-one sensitivity test for the international consumption–output correlation gap

In a matched 16-country panel from the Jordà–Schularick–Taylor Macrohistory Database, adding 2020 reduces the average output-minus-consumption correlation gap from 0.377 to 0.020 when the baseline begins in 2008. Fifty-two of the 120 pairwise orderings change. Starting the panel in 1951 reduces the corresponding sensitivity to 0.138 versus 0.082, with 17 pairwise switches. A rank-one update identifies exactly where each pair changes as the magnitude of the observed 2020 growth vector is varied. [JST database](https://www.macrohistory.net/database/) · [Backus, Kehoe and Kydland (1992)](https://doi.org/10.1086/261838)

## Panel and estimand

Use JST Release 6, consulted December 1, 2026. Annual growth is computed from adjacent levels of real consumption per capita (`rconsbarro`) and real GDP per capita (`rgdpbarro`). Keep the 16 countries complete on both series in every window through 2020. Use identical years for output and consumption and weight all unordered country pairs equally. The four starts are 1951, 1970, 1990 and 2008. These are historical annual per-capita growth comparisons. The original puzzle concerns international business-cycle fluctuations and uses other transformations and frequencies. [JST Release 6 documentation](https://www.macrohistory.net/app/download/9834516169/JST_documentationR6.pdf?t=1676279836)

Input growth rates for the exact calculation are rounded to the nearest \(10^{-12}\) in fractional rather than percentage units, with ties to even. They are calculated from the rational representations of the stored Stata levels. Parallel calculations on unrounded simple growth and on log growth assess this choice.

## One observation gives a cubic crossing condition

Let \(x_t\) contain the consumption and GDP growth rates of a given country pair, and let \(S=\sum_{t=1}^{n}(x_t-\bar x)(x_t-\bar x)^\top\). Write \(u=x_{2020}-\bar x\). Add a point at \(\bar x+\sqrt{w}\,u\) for \(0\le w\le1\). At zero the added point is exactly the historical mean and leaves the correlations unchanged. At one it is actual 2020. Updating the mean and scatter gives
\[
S(w)=S+\frac{n}{n+1}w uu^\top.
\]
Each variance and covariance in the resulting correlations is a linear function of \(w\). For an output pair and a consumption pair let \(C_y,C_c\) denote the two covariance numerators and \(V_y,V_c\) the corresponding products of the two variances. The squared comparison is
\[
P(w)=C_y(w)^2 V_c(w)-C_c(w)^2 V_y(w).
\]
Its degree is at most three. The nominal fourth-degree terms are equal because the coefficient of \(w^2\) in each variance product is the square of that pair's coefficient of \(w\) in the covariance. If both covariances are positive the correlation difference has the sign of \(P\). If both are negative the sign is reversed, and if the covariances have opposite signs the comparison follows directly. The verifier uses integer coefficients and rational Sturm sequences to isolate roots and applies the original signed comparison on both sides. Each reported switch has a bracket at most \(2^{-32}\) wide in \(w\).

The direction stays fixed to the observed 2020 deviations. The parameter describes how much of their scatter enters the updated sample. For example, \(w=1/4\) adds half the 2020 growth deviation from the historical mean, yielding one quarter of its scatter update. This calculation measures sensitivity to one observation rather than a causal effect of the pandemic or a change in consumption insurance.

## Results

| Baseline start | Average gap before 2020 | Average gap with 2020 | Output leads before | Output leads after | Pairwise switches |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1951 | 0.137788 | 0.082431 | 106 | 91 | 17 |
| 1970 | 0.138542 | 0.058317 | 100 | 84 | 18 |
| 1990 | 0.217820 | 0.047289 | 103 | 77 | 26 |
| 2008 | 0.376852 | 0.020337 | 111 | 61 | 52 |

For the 2008 start, just one quarter of the scatter update lowers the mean gap to 0.145908 and reduces the count of output-leading pairs to 95. Among the full-weight reversals 51 move from output leading to consumption leading and one moves in the other direction. The Australian–Belgian pair changes at \(w\approx0.137220\). All four windows have the same number of interior switches as endpoint changes, with at most one switch in each individual pair. Log growth gives closely comparable average gaps, and the 2008 window has 54 switches with that definition. At weights 0, 1/4, 1/2 and 1, every exact rounded-data ordering agrees with direct recentering and correlations from unrounded simple growth. The sign changes also agree with the unrounded direct calculation \(10^{-5}\) outside each certified bracket.

Country pairs share members and the windows share observations. The table describes the sensitivity of a fixed panel and does not treat the 120 pairs as independent evidence. The archive ends in 2020, so the analysis holds that observation separate without addressing the recovery years.

## Reproduction

Run with Python 3, pandas and NumPy. The script verifies the original file's checksum. It also tests the root isolation on cubics with distinct and repeated roots.

```sh
curl -fL 'https://www.macrohistory.net/app/download/9834512469/JSTdatasetR6.dta?t=1720600177' -o JSTdatasetR6.dta
python3 verify.py JSTdatasetR6.dta > /tmp/econ-10010-replay.json
cmp results.json /tmp/econ-10010-replay.json
```

Dataset attribution. Òscar Jordà, Moritz Schularick, and Alan M. Taylor. 2017. “Macrofinancial History and the New Business Cycle Facts.” In *NBER Macroeconomics Annual 2016*, vol. 31. [NBER chapter](https://www.nber.org/books-and-chapters/nber-macroeconomics-annual-2016-volume-31/macrofinancial-history-and-new-business-cycle-facts) · [Original data and use terms](https://www.macrohistory.net/database/)
