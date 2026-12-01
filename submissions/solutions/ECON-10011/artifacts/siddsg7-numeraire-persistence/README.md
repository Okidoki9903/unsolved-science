# Exchange-rate observation dates change the measured PPP half-life

In the Jordà–Schularick–Taylor R.6 data, Ireland's post-1999 `xrusd` matches the reciprocal of the annual mean ECB USD-per-euro rate, after conversion to Irish pounds. All eight other original euro members present in the panel match the ECB's final daily observation in each calendar year. Mixing those conventions creates apparent nominal exchange-rate movements within the single currency. On all 36 within-euro pairs in 1999–2020, replacing only Ireland's `xrusd` with the common year-end convention moves the pooled AR(1) half-life from **0.82 to 4.96 years** and the annual change SD from **4.12 to 1.22 log points**. On all 153 pairs in the 18-country panel, the half-life moves from **1.76 to 1.88 years**. [JST R.6 database](https://www.macrohistory.net/database/) · [ECB reference rates](https://www.ecb.europa.eu/stats/policy_and_exchange_rates/euro_reference_exchange_rates/html/index.en.html)

## Source reconciliation

JST's documentation lists OECD exchange rates for Ireland on p. 102 and an IMF International Financial Statistics series for Germany on pp. 90–91. The OECD publishes both annual averages and end-of-period rates. Using the ECB's fixed legacy-currency conversion factors and 5,632 daily observations, the reconciliation checks all 22 years from 1999 through 2020. For each country, divide `xrusd` by its legacy units per euro. Numerically this matches the inverse last ECB quote within 0.000000000002 log points for Belgium, Germany, Spain, Finland, France, Italy, the Netherlands, and Portugal. Ireland matches the inverse daily-quote average within 0.00006 log points. Averaging the inverse daily rates instead gives a different value. The released Ireland–Germany log rate changes by as much as 14.39 log points from one year to the next even though the legacy currency conversion factors are fixed. [JST source documentation](https://www.macrohistory.net/app/download/9834516169/JST_documentationR6.pdf) · [OECD annual exchange-rate series](https://data-explorer.oecd.org/s/4cj) · [Eurostat's fixed conversion factors](https://ec.europa.eu/eurostat/cache/metadata/en/ert_bil_conv_esms.htm)

The common-timing calculation changes only Ireland and only after the euro's introduction. Keep countries, CPI, years, pair definitions, and fitted intercepts fixed. The comparison tests one exchange-rate convention and leaves the rest of the source panel as delivered. A wholly annual-average convention could also impose the common nominal rate within the euro area.

| 1999–2020 | Pairs | Delivered AR(1) | Year-end AR(1) | Delivered half-life | Year-end half-life |
| --- | ---: | ---: | ---: | ---: | ---: |
| Full panel | 153 | 0.6746 | 0.6922 | 1.76 | 1.88 |
| Two euro members | 36 | 0.4303 | 0.8695 | 0.82 | 4.96 |
| Ireland and another euro member | 8 | 0.1731 | 0.8806 | 0.40 | 5.45 |
| Two euro members excluding Ireland | 28 | 0.8613 | 0.8613 | 4.64 | 4.64 |

The two-euro result persists when 2020 is excluded, moving from 0.72 to 4.55 years over 1999–2019. The within-euro nominal contribution to \(\beta-1\) is −0.4561 under the delivered convention and zero to numerical precision under the common convention. The within-euro group represents about 2.66% of the delivered all-pair lag sum of squares. This helps explain the smaller full-panel change. The results are descriptive AR(1) fits. Their implied half-lives are conditional on a single autoregressive coefficient, and pairs that share countries are dependent.

## Reference-currency and price decomposition

Let \(q_i(t)=\log\mathrm{CPI}_i(t)-\log\mathrm{FX}_i(t)\) with \(\mathrm{FX}_i\) reported in local units per US dollar. The bilateral series is \(q_i-q_j\). Fit a common lag slope with separate pair intercepts on balanced time transitions. Taking differences, the slope minus one is exactly the contribution of relative inflation to the real-rate change minus the contribution of the nominal exchange-rate change, each evaluated with the same centered lag regressor. This makes a timing inconsistency visible directly in the fitted covariance.

For any two country arrays \(X,Y\) with per-country time means removed, the bilateral cross-product identity is

\[
\sum_{i<j}\langle X_i-X_j,Y_i-Y_j\rangle
   =N\sum_i\langle X_i-\bar X,Y_i-\bar Y\rangle.
\]

Thus pooling all pairs gives the same slope as using the equal-weight country basket and preserves the price and nominal slope components separately. With one country \(k\) as the reference, the pooled cross-product instead equals the right-hand sum without the prefactor \(N\), plus \(N\langle X_k-\bar X,Y_k-\bar Y\rangle\). The same identities hold for the lag sum of squares. With harmonized rates over 1999–2020 the all-pair half-life is 1.88 years, while single-country reference fits range from 1.00 to 2.76 years. The US-dollar reference gives 2.16 years. An empirical benchmark for the PPP puzzle should specify both rate-observation conventions and how the currency reference is selected. [Rogoff's statement of the puzzle](https://rogoff.scholars.harvard.edu/publications/purchasing-power-parity-puzzle) · [Papell and Theodoridis on numeraires](https://m.uh.edu/~dpapell/choice.pdf)

## Replay and attribution

Run `python3 verify.py JSTdatasetR6.dta` with NumPy and pandas. The source hash is checked. Add `--ecb-zip eurofxref-hist.zip` to rederive the bundled 22-year summary from the [ECB's daily reference-rate archive](https://www.ecb.europa.eu/stats/eurofxref/eurofxref-hist.zip). The replay checks the component and numeraire identities and compares all 153 individual-pair slopes against direct regressions in each window and timing scenario.

JST citation required by the provider includes Òscar Jordà, Moritz Schularick, and Alan M. Taylor (2017), “Macrofinancial History and the New Business Cycle Facts,” *NBER Macroeconomics Annual 2016*, vol. 31, edited by Martin Eichenbaum and Jonathan A. Parker, University of Chicago Press. Release R.6 was verified December 1, 2026. [JST download and license](https://www.macrohistory.net/database/)
