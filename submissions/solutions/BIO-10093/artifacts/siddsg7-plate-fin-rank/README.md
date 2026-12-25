# Stegosaur plates can change heat-transfer rank with thermal penetration depth

The 40 plates identified as wide or tall in Saitta's morphometry workbook yield 400 cross-morph comparisons. In **33** comparisons, the plate with the larger recorded surface area has the narrower base. In a base-heated fin model those plates exchange heat-transfer rank between the nearly isothermal and shallow-penetration limits. The reversal holds for any width profile satisfying the assumptions below. Nineteen reversals occur among the 47 pairs within 25% in area. The reported largest wide plate still exceeds the largest tall plate in both area and base width. [Measurements and methods](https://doi.org/10.1371/journal.pone.0123503) · [Original workbook](https://doi.org/10.1371/journal.pone.0123503.s001)

| Comparison | Pairs | Nominal rank reversals | After rounding | With up to 10% hidden area and ±5% effective base-width variation, plus rounding |
| --- | ---: | ---: | ---: | ---: |
| All wide–tall pairs | 400 | 33 | 25 | 14 |
| Larger area at most 1.25 times smaller | 47 | 19 | 13 | 6 |
| Green outlines and neither measurement flagged as estimated | 132 | 12 | 9 | 3 |
| Both the area and outline restrictions | 16 | 7 | 5 | 2 |

The workbook's area is twice the lateral outline area. Saitta included the base that may have been embedded in skin, so the measured area is an upper estimate for the model's exposed area. The hidden-area column allows each plate independently to lose up to 10% of its measured area. The effective-breadth sensitivity additionally allows independent ±5% changes to the measured base width after applying half-unit rounding to both measurements. The checker also reports other allowances. These are assumed sensitivity ranges. They are descriptive pair counts from shared specimens and plate positions. [Measurement definitions and specimen scope](https://doi.org/10.1371/journal.pone.0123503)

## Why the two limits give different rankings

Consider a plate with constant thickness \(t\), conductivity \(k\), thickness-averaged temperature, and uniform surface heat-transfer coefficient \(h\) on both broad faces. All plates in a comparison share \(k,t,h\). Heat enters at a base held at unit excess temperature. Let \(w(x)\) be the width at height \(x\), continuous at the base with \(w(0)=B>0\) and continuous and positive for \(0\le x<L\). It can taper to zero at the tip. Let \(S=2\int_0^L w(x)\,dx\) be the two-face area. Treat the thin edges and tip as insulated. With penetration depth \(\delta=\sqrt{kt/(2h)}\), the conductance \(G\) is

\[
G= 2h\,\inf_{f(0)=1}\int_0^L w(x)\bigl[\delta^2 f'(x)^2+f(x)^2\bigr] \mathop{}\!dx.
\]

The minimization gives the fin equation with the natural zero-flux tip condition. Integrating that equation against the temperature profile gives the base heat flux as the displayed energy. The formulation concerns base heating only. [Fin treatment](https://bpb-us-e1.wpmucdn.com/sites.mit.edu/dist/6/1810/files/2024/04/AHTTv600.pdf#page=179)

For large \(\delta\), the constant trial profile gives \(G/h\le S\). On any closed subinterval beginning at the base and ending before the tip, \(w\) is bounded below by a positive number. Bounded energy forces the derivative norm to fall as \(1/\delta\), giving convergence to the unit base value throughout that subinterval. Taking longer subintervals gives \(G/h\to S\).

For small \(\delta\), choose a fixed base interval of length \(\epsilon\) on which \(B-\eta\le w(x)\le B+\eta\). Dropping the rest of the plate and freeing the right endpoint gives a lower energy bound from the uniform-width insulated interval, \((B-\eta)\delta\tanh(\epsilon/\delta)\). Setting the trial temperature to zero at \(\epsilon\) and beyond gives an upper bound \((B+\eta)\delta\coth(\epsilon/\delta)\). These bound the infimum inside the display. First sending \(\delta\) to zero and then \(\eta\) to zero gives \(G/\sqrt{2hkt}\to B\). The energy minimum is continuous in positive \(\delta\), as a finite nonnegative concave function of \(\delta^2\) before multiplication by \(2h\). A strictly opposite ordering of \(S\) and \(B\) therefore implies at least one rank crossing.

## Two measured examples

A rectangle with the same area and base width has length \(S/(2B)\) and normalized conductance \(G/\sqrt{2hkt}=B\tanh(S/(2B\delta))\). In this equivalent rectangle the crossing is unique when the limits are oppositely ordered. To see this, the derivative of \(\log\tanh(a x)\) is \(2a/\sinh(2ax)\), which decreases as \(a\) grows for fixed \(x>0\). The ratio of the two tanh terms is strictly monotone in \(x=1/\delta\).

- The illustrated dorsal plates JRDI 5ES-256 and JRDI 5ES-237 have recorded areas of 7,657 and 5,952 cm² and bases of 44 and 49 cm, respectively. The first area is marked estimated. The two equal-area and equal-base rectangles cross at approximately 48.31 cm penetration depth. [Dorsal sections and plate labels](https://doi.org/10.1371/journal.pone.0123503.s009)
- The wide VFSMA 001 anterior caudal plate and tall SMA 0092 last caudal plate have areas of 445 and 477 cm² and bases of 15 and 11 cm, respectively. Both workbook outlines are green and neither number is marked estimated. The two rectangles cross at approximately 32.22 cm. These are plates from different positions in the caudal series. [Morphometry workbook](https://doi.org/10.1371/journal.pone.0123503.s001)

The depth values illustrate a geometric model. The fossils do not establish an in-life penetration depth, uniform plate thickness, exposed area, blood temperature, or a base-only supply. Vascular canals and surface grooves indicate that internal transport may matter, and Farlow and colleagues explicitly considered blood flow and wind orientation. The results constrain what can be inferred from surface area and base geometry about heat exchange. The primary evolutionary function remains open. [Wind-tunnel study](https://pubmed.ncbi.nlm.nih.gov/17748675/) · [Plate vascular histology](https://doi.org/10.1111/j.1475-4983.2011.01122.x)

## Replay

Download Saitta's original workbook and run `python3 verify.py WORKBOOK` with `openpyxl`. The script verifies the source hash, reads the color-coded completeness and measurement cells, and reproduces the exact rank counts and both rectangle crossings. Reading the workbook's raw XML separately reproduced the 20 wide rows, 20 tall rows, and 33 nominal reversals.
