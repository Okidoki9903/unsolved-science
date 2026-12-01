# A finite-sample pricing restriction for the equity premium

In the United States, the annual 1950–2019 sample contains a constant-relative-risk-aversion (CRRA) coefficient between 100 and 200 at which a consumption-growth discount factor prices the observed equity excess return. Appending 2020 removes every such coefficient over the entire nonnegative real line. A more general positive discount factor that decreases with consumption growth can still price both the bill and equity in the longer sample. The proof and calculations below separate failure of the CRRA functional form from failure of the larger class of monotone discount factors.

## Data and moments

Use the Jordà–Schularick–Taylor Macrohistory Database Release 6, consulted December 1, 2026. For each country separately, align `rconsbarro` and `cpi` in calendar years \(t-1,t\) with `eq_tr` and `bill_rate` in year \(t\). Write \(g_t=C_t/C_{t-1}\), \(\pi_t=\mathrm{CPI}_t/\mathrm{CPI}_{t-1}\), real gross bill return \(b_t=(1+\text{bill}_t)/\pi_t\), and real excess return \(d_t=(\text{equity}_t-\text{bill}_t)/\pi_t\). Use complete adjacent-year records and retain country-window cells with at least 10 observations. Each observation has equal weight. The 1950–2019 base window excludes 2020 so its influence can be checked directly. The US 1889–1978 window follows the span discussed by Mehra and Prescott and uses JST's own series. These are annual bill-based pricing moments with realized inflation, which makes the real bill payoff vary. See the [JST source and terms](https://www.macrohistory.net/database/), [R6 variable definitions and historical sources](https://www.macrohistory.net/app/download/9834516169/JST_documentationR6.pdf?t=1676279836), and [Mehra and Prescott (1985)](https://rajnishmehra.com/publication/the-equity-premium-a-puzzle/).

For a general discount factor \(m(g)\), the two moments are \(\sum_t m(g_t)b_t=n\) and \(\sum_t m(g_t)d_t=0\), where \(n\) is the sample size. The empirical support and the two moment restrictions are fixed throughout. Population inference would require additional assumptions about serial dependence, historical regimes, and the sampling of rare events. The annual aggregate measure also leaves household heterogeneity, additional state variables, and conditional pricing restrictions outside the calculation.

## Exact lower-growth threshold test

Order the distinct observed growth values \(g_1<\cdots<g_k\), assign a single weight \(m_i\) to each tied group, and let \(D_j\) and \(B_j\) be cumulative excess and bill gross returns through group \(j\). Every \(B_j\) is positive. For nonnegative, nonincreasing weights set \(a_j=m_j-m_{j+1}\ge0\) with \(m_{k+1}=0\). Summation by parts gives \(\sum m d=\sum_j a_jD_j\) and \(\sum m b=\sum_j a_jB_j\). Their ratio is a convex combination of \(D_j/B_j\) with coefficients proportional to \(a_jB_j\). Each endpoint is attained by a single threshold and scaling to the bill moment. The attainable interval is therefore exactly \([\min_j D_j/B_j,\max_j D_j/B_j]\). Both moments can be satisfied with nonnegative weights precisely when this interval contains zero.

Strict positivity requires \(m_k>0\). The criterion and minimum dynamic range follow by scaling to \(m_k=1\). If \(D_k=0\), the constant discount factor works after bill rescaling, with range one. Otherwise use \(s=\operatorname{sign}(D_k)\). A positive decreasing discount factor exists exactly when \(L=\min_j sD_j<0\), since the signed excess moment consists of the positive baseline \(|D_k|\) plus nonnegative multiples of the proper cumulative sums. Under ratio cap \(m_1/m_k\le K\), the smallest possible signed excess moment on this scale is \(|D_k|+(K-1)\min(0,L)\). Put the whole available increment at a minimizing threshold to attain the bound. The sharp minimum cap is thus \(1+|D_k|/(-L)\), realized by a two-level discount factor. The verifier constructs it and checks both moments in exact arithmetic, using a normalization equivalent to dividing the empirical weights by \(n\).

For CRRA, \(m(g)=\beta g^{-\gamma}\), so its weight ratio is \((g_k/g_1)^\gamma\). The sharp unrestricted ratio gives a necessary lower bound on \(\gamma\) for this subclass. The report additionally tests the CRRA functional form directly. To do so, set \(a_i=g_1/g_i\) and write the rescaled excess moment as \(F(\gamma)=\sum_i d_i a_i^\gamma\), with \(d_i\) now the group excess sum. On \([h,h+1]\), every summand lies between its two endpoint values. For integer \(h\), the code computes those endpoints rationally, rounds outward to a grid of width \(10^{-12}\), and adds the resulting bounds. For a continuous tail beyond an integer \(H\), exact positive cumulative sums of the tilted payoffs \(d_i a_i^H\) suffice. Apply the same summation-by-parts argument to the new nonincreasing weights \(a_i^{\gamma-H}\). Thus positivity through \(H\) and positivity of all tilted prefixes certify exclusion of **every** \(\gamma\ge0\).

## Results

| Window | Country cells | Complete country-years | No positive monotone factor | Exact CRRA exclusion on [0, 10] by the unit-interval test |
| --- | ---: | ---: | ---: | ---: |
| 1900–1938 | 16 | 577 | 2 | 12 |
| 1950–2019 | 16 | 1,119 | 3 | 16 |
| 1950–2020 | 16 | 1,134 | 4 | 16 |
| All available | 16 | 2,128 | 5 | 16 |
| US 1889–1978 | 1 | 90 | 0 | 1 |

Canada and Ireland fall below the paired-data threshold in the multi-country windows. The windows reuse observations. The reported exclusion counts are for the continuous range, including its endpoints. Switzerland, Norway and Sweden fail the larger positive monotone class in the postwar base window. The Netherlands joins them when 2020 is included.

In the US 1950–2019 window, the relaxed bill-scaled lower endpoint is −0.323664 and the mean real excess is 7.5822 percentage points a year. The minimum discount-factor weight ratio is 17.5124, implying a CRRA coefficient of at least 40.6216. There is a sign change between \(\gamma=100\) and 200. Dropping only 1974 makes the larger positive monotone class infeasible.

In the US 1950–2020 window, the relaxed lower endpoint remains negative at −0.101472, the mean real excess is 7.6445 points, and the minimum weight ratio rises to 27.9531. Nevertheless, \(F\) is strictly positive on all 50 unit intervals up to 50. At 50, the smallest tilted prefix has a certified lower bound of 0.028663945206. This proves strict positivity for all higher coefficients. Equality thus fails for the entire CRRA class with positive \(\beta\), even when \(\beta\) is allowed to take any positive value. In windows with a sign-change bracket, it establishes a root for the excess moment. The bill moment can then fix a positive scale, whose interpretation as a conventional utility discount parameter would require further restrictions.

## Reproduction

Use Python 3 with pandas and NumPy. `results.json` contains aggregate summaries, a nominal-return sensitivity check, and leave-one-year-out feasibility switches. The finite support, arithmetic and exact signs refer to the Stata binary values as released. Cross-checking independently shifts and joins the panel, computes real gross returns separately, and compares the 65 country-window cells.

```sh
curl -fL 'https://www.macrohistory.net/app/download/9834512469/JSTdatasetR6.dta?t=1720600177' -o JSTdatasetR6.dta
python3 verify.py JSTdatasetR6.dta --output /tmp/econ-10005-replay.json
cmp results.json /tmp/econ-10005-replay.json
python3 crosscheck.py JSTdatasetR6.dta results.json
```

Dataset attribution. Òscar Jordà, Moritz Schularick, and Alan M. Taylor. 2017. “Macrofinancial History and the New Business Cycle Facts.” In *NBER Macroeconomics Annual 2016*, vol. 31. [NBER chapter](https://www.nber.org/books-and-chapters/nber-macroeconomics-annual-2016-volume-31/macrofinancial-history-and-new-business-cycle-facts). Òscar Jordà, Katharina Knoll, Dmitry Kuvshinov, Moritz Schularick, and Alan M. Taylor. 2019. “The Rate of Return on Everything, 1870–2015.” *Quarterly Journal of Economics* 134(3), 1225–1298. [Working paper and published citation](https://www.nber.org/papers/w24112).
