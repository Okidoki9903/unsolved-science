# Liquid water with identical mean mass and different isotope sites

At 25 °C and atmospheric pressure, the published Kell correlation predicts densities of **1,109.345 and 1,103.786 kg/m³** for two waters with the same mean molar mass, **20.014809677 g/mol**. One contains ordinary hydrogen and oxygen-18. The other contains oxygen-16 and a deuterium atom fraction of **0.995871663**. Their volume difference is the largest attainable by any equal-mean-mass pair in the correlation's two-isotope composition square at this temperature. A polynomial certificate gives the same maximizing composition throughout 10–60 °C. The analysis is a test of a published empirical correlation. The matched mixtures themselves were not measured in this work. [Kell, equation 45](https://srd.nist.gov/jpcrdreprint/1.555561.pdf#page=13), [NIST hydrogen masses](https://physics.nist.gov/cgi-bin/Compositions/stand_alone.pl?ele=H), [NIST oxygen masses](https://physics.nist.gov/cgi-bin/Compositions/stand_alone.pl?ele=O)

## Same mean mass, different liquid volume

Let $x$ be the fraction of hydrogen atoms that are deuterium and $y$ the fraction of oxygen atoms that are oxygen-18. Set oxygen-17, tritium, and gauge pressure to zero. Write Kell's equation 45 in cm³/mol as

$$V(x,y)=V_0+A x+B y+Cxy+Qx(1-x),$$

where coefficients depend on the Celsius temperature on the IPTS-68 scale. In deriving $C$, the oxygen-series tail multiplied by $1-x$ contributes to the mixed coefficient as well as the oxygen-only coefficient. The pure isotope rectangular difference can then be evaluated either from $C$ or from the four separately evaluated corners. [Kell, equation 45](https://srd.nist.gov/jpcrdreprint/1.555561.pdf#page=13)

Put $h=2(m_D-m_H)$, $o=m_{18}-m_{16}$, and $r=o/h$. The mass increase from light water, measured in units of $h$, is $s=x+r y$. The allowed $x$ interval at fixed $s$ is $[\max(0,s-r),\min(1,s)]$. The derivative of $V$ along this interval is

$$A-B/r+C(y-x/r)+Q(1-2x).$$

On 10–60 °C the code certifies $C>0$ and $A-B/r-C/r-|Q|>0$, so the volume gap along any fixed-mass segment is attained at its endpoints. Let $G(s)$ be the difference from the upper-$x$ endpoint minus the lower-$x$ endpoint. Differentiating the two endpoints gives the following three slopes.

| Mass increase $s$ | $G'(s)$ |
| --- | --- |
| $0<s<r$ | $A-B/r+Q(1-2s)$ |
| $r<s<1$ | $-C-2Qr$ |
| $1<s<1+r$ | $(B+C)/r-(A+C)-Q[1-2(s-r)]$ |

The first derivative is positive, the second negative because $C+2Qr>0$, and the third negative by the same bound used for the segment derivative. Thus the maximum occurs at $s=r$, with endpoints $(0,1)$ and $(r,0)$. Its volume gap is $rA-B+r(1-r)Q$. The exact coefficients certify that this gap decreases across 10–60 °C. The mass-matched density differences below refer to this pair of compositions, which optimizes the volume gap.

| Temperature (°C) | Maximum equal-mass volume gap (cm³/mol) | Density gap of those two waters (kg/m³) |
| ---: | ---: | ---: |
| 10 | 0.112337 | 6.900 |
| 25 | 0.090862 | 5.559 |
| 30 | 0.085820 | 5.237 |
| 60 | 0.068352 | 4.072 |

Any rule using only temperature, pressure, and mean molecular mass has the same output for both matched waters, so at 25 °C one of the two predicted densities must miss by at least **2.779 kg/m³** if equation 45 describes them. The analogous unavoidable molar-volume error is **0.045431 cm³/mol**. At 30 °C, Kell's separate approximate equation 40 gives **0.085676 cm³/mol** for the matched volume gap, versus **0.085820** from equation 45. Both equations use overlapping source measurements. This comparison checks the order and scale of the effect without treating them as independent measurements. [Kell, equations 40 and 45](https://srd.nist.gov/jpcrdreprint/1.555561.pdf#page=11)

## The four pure liquids also constrain site-additive models

Kell identified nonadditivity between hydrogen and oxygen substitutions. The four-corner contrast $V(1,1)-V(1,0)-V(0,1)+V(0,0)=C$ is **0.019526 cm³/mol** at 25 °C. Any model that adds a hydrogen-only contribution to an oxygen-only contribution has zero contrast. If its four absolute errors were all smaller than $C/4$, their signed sum could not reach $C$. The lower bound is sharp. At the four corners a best affine approximation shifts the volume intercept by $-C/4$ and adds $C/2$ to each main-effect slope, giving errors of magnitude $C/4$. At 25 °C this bound is **0.004882 cm³/mol**. [Kell, §3.7](https://srd.nist.gov/jpcrdreprint/1.555561.pdf#page=12)

Two equilibrium preparations with $x=y=1/2$ illustrate the same contrast. Equal amounts of light water and doubly substituted water start from one diagonal. Equal amounts of the two singly substituted waters start from the other. At fixed temperature and pressure, assuming a single isotopically equilibrated liquid phase and retention of the same atom totals, both preparations reach the same final volume. Their endpoint-average volume estimates differ by $C/2$. The equation predicts that the shared final volume lies **0.004701 cm³/mol below** the first average and **0.005062 cm³/mol above** the second at 25 °C. The difference of the averages only uses the pure corners. The individual signed shifts also use the fitted hydrogen mixing term $Q$. [Kell, equations 44–45](https://srd.nist.gov/jpcrdreprint/1.555561.pdf#page=13)

This isolates composition dependence in an equilibrium observable. Comparisons between oxygen-18 and deuterium water have also been used in spectroscopy, where dynamical isotope effects can involve the moment of inertia as well as total mass. The present volume calculation supplies a bulk thermodynamic comparison without estimating a hydrogen-bond lifetime or assigning the discrepancy to specific microscopic quantum terms. [Isotope-resolved Raman–THz experiment](https://doi.org/10.1073/pnas.1818182116)

## Reproduction

~~~sh
python3 analyze.py > reproduced.json
diff -u results.json reproduced.json
~~~

The script evaluates the printed coefficients and isotope masses as exact rationals. It obtains interval signs by expressing each polynomial in the Bernstein basis on fifty one-degree subintervals. Each point value is a convex combination of those basis coefficients, so a positive lower coefficient bound certifies the sign on the full interval. The final output rounds to decimal for inspection. The coefficient arithmetic is exact for the printed correlation. Kell's source-fit uncertainty and the use of isotope-enriched measurements in the underlying fits still govern the accuracy for real water.
