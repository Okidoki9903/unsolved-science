# Finite-nucleus Dirac thresholds at matched charge radii

For four spherical nuclear charge models with a common outer radius of 7 fm, the one-electron \(1s\) threshold spans \(Z=163.8175\) to \(169.8609\). Matching the root-mean-square charge radius at 7 fm narrows that span to \(169.6162\)–\(169.8609\). This comparison quantifies how much of the apparent shape dependence follows from what is held fixed. Across the six RMS radii from 4 to 10 fm, the four-model spread stays below 0.311 units of charge. The thresholds refer to the lower continuum of an electron in a static external potential. A many-electron atom, a choice of isotope, electronic correlations and quantum-electrodynamic corrections would require separate calculations. [Zel'dovich and Popov (1972)](https://ufn.ru/en/articles/1972/6/a/) · [Madsen (2008), finite spherical distributions and matching condition](https://arxiv.org/abs/0808.1739)

## Profiles and radius normalization

Use units \(\hbar=c=m_e=1\), \(q=Z\alpha\), \(\alpha^{-1}=137.035999177\), and electron reduced Compton wavelength 386.15926744 fm. For any outer radius \(R\), let \(t=r/R\), and write the potential inside as \(-q v(t)/R\). The outside potential is \(-q/r\). The ball profile with index \(j\) uses volume charge density proportional to \((1-t^2)^j\) for \(0\le t\le1\). Integrating the enclosed charge gives the following potentials.

| Charge profile | \(v(t)\) | \(\langle r^2\rangle/R^2\) |
| --- | --- | ---: |
| Shell | 1 | 1 |
| Uniform ball | \((3-t^2)/2\) | 3/5 |
| Ball, density proportional to \(1-t^2\) | \((15-10t^2+3t^4)/8\) | 3/7 |
| Ball, density proportional to \((1-t^2)^2\) | \((35-35t^2+21t^4-5t^6)/16\) | 1/3 |

At matched RMS radius the potentials need not be pointwise ordered. For example, the uniform ball and the shell with matched RMS cross at \(r/R_{\rm ball}=\sqrt{3-2\sqrt{5/3}}\), inside the shell. Inside that point the ball is more attractive. Between that point and the outer edge of the ball, the shell is more attractive. The threshold order is therefore checked by solving the radial problem. [CODATA inverse fine-structure constant](https://physics.nist.gov/cgi-bin/cuu/Value?alphinv) · [CODATA reduced electron Compton wavelength](https://physics.nist.gov/cgi-bin/cuu/Value?ecomwlbar)

## Matching at the lower continuum

Use the \(\kappa=-1\) channel and set \(E=-1\). For the interior upper and lower radial components \(G,F\), the equations in \(t\) are
\[
G'=G/t+qv(t)F,\qquad F'=-F/t+(2R-qv(t))G.
\]
Regularity gives \(G=t\sum g_n t^{2n}\) and \(F=t^2\sum f_n t^{2n}\), with \(g_0=1\). If \(qv(t)=\sum_k u_k t^{2k}\), then
\[
2n g_n=\sum_k u_k f_{n-k-1},\qquad
(2n+3)f_n=(2R-u_0)g_n-\sum_{k\ge1}u_k g_{n-k},
\]
where negative-index coefficients vanish. At the origin \(f_0=(2R-u_0)/3\).

Outside, eliminating \(F\) gives
\[
r^2G''+rG'+(q^2-1-2qr)G=0.
\]
The decaying upper solution is \(K_{i\nu}(x)\), where \(x=\sqrt{8qr}\) and \(\nu=2\sqrt{q^2-1}\). The determinant at the outer boundary is \([G(1)+qF(1)]K_{i\nu}(x) - G(1)xK'_{i\nu}(x)/2\). It vanishes exactly when the upper and lower components match up to scale. For the shell, the interior logarithmic derivative also has the closed form \(k\cot k\) with \(k^2=q(q-2R)\).

To check that the roots are in the nodeless \(1s\) channel, the interior series is bounded below on 32 intervals in \(t^2\). For the tail, each newly computed pair of series coefficients is bounded in magnitude by a fixed contraction factor times the maximum over the most recent coefficient block. The contraction is the maximum absolute coefficient sum in the two recurrence numerators divided by twice the first omitted index. Grouping new terms by the length of the potential polynomial and summing a geometric series bounds the remainder on \(0\le t\le1\). The exterior function is positive for \(x\ge\nu\). A last zero there would force \(xK'\) to become positive and increase, contradicting decay. Below \(\nu\), use the logarithmic coordinate \(s=\log x\). The equation becomes \(K_{ss}+(\nu^2-e^{2s})K=0\), so two consecutive zeros must be at least \(\pi/\nu\) apart by the interval Poincaré inequality. At every reported root, either the matching point is beyond \(\nu\), or the interval from the matching point to \(\nu\) is shorter than \(\pi/\nu\) and both endpoint values are positive. The numerical sign checks combine with these bounds to identify the nodeless solutions.

## Results

| RMS charge radius (fm) | Shell | Uniform ball | Linear density profile | Quadratic density profile |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 163.8964 | 163.8061 | 163.7549 | 163.7229 |
| 5 | 166.0774 | 165.9742 | 165.9157 | 165.8792 |
| 6 | 168.0472 | 167.9317 | 167.8662 | 167.8254 |
| 7 | 169.8609 | 169.7334 | 169.6611 | 169.6162 |
| 8 | 171.5536 | 171.4143 | 171.3355 | 171.2864 |
| 10 | 174.6644 | 174.5023 | 174.4106 | 174.3536 |

At the six common outer radii the four-model spread ranges from 4.607 to 7.265 charge units. The common-RMS spread ranges from 0.174 to 0.311. At an RMS radius of 7 fm, the difference between the two extreme profiles is equivalent to raising the quadratic profile's RMS radius by about 0.143 fm. The smaller matched-RMS spread can still straddle an integer charge at 5 and 6 fm in this benchmark.

The series and exterior Bessel calculation uses 45 decimal digits. Every reported root was independently reproduced by integrating the interior as an initial-value problem and evaluating the exterior using the real integral for \(K_{i\nu}\) and its differentiated integrand. The largest difference over 48 root comparisons was \(1.1\times10^{-10}\) charge units or less. Computational agreement does not account for uncertainty in physical nuclear radii or model choice.

## Reproduction

Install `mpmath==1.3.0` for the power-series calculation and SciPy for the independent check. Run from this directory.

```sh
python3 verify.py > /tmp/chem-10009-replay.json
cmp results.json /tmp/chem-10009-replay.json
python3 crosscheck.py
```
