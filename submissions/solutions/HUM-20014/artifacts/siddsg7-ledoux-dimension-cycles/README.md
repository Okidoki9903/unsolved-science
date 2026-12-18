# Do the rounded proportions describe one Ledoux plan?

Mahbub Rashid's Table 1 gives exact geometric proportions and commensurable substitutes for the Paris tollhouses. The ratios obtained by substituting the printed fractions fail a basic dimensional consistency check on plate Ledoux 26. The paper's dimension bars also let us check which fraction differs most from the schematic. These findings concern the geometry in the University of Kansas manuscript. [Rashid, Table 1 and Appendix 1](https://kuscholarworks.ku.edu/bitstreams/52f18dc3-591f-4876-bcc4-eb1801b3666f/download) · [Article record](https://doi.org/10.1080/13602360701470042)

## Plate 26

Table 1, PDF page 8, gives the following three entries. The radical expressions obey the identity $(x_1/x_3)(x_3/x_2)=x_1/x_2$.

| Dimension pair | Exact geometric ratio | Printed fraction |
|---|---:|---:|
| $x_1/x_2$ | $\sqrt{2}/(1+2\sqrt{2})$ | $1/2$ |
| $x_1/x_3$ | $\sqrt{2}$ | $7/5$ |
| $x_3/x_2$ | $1/(1+2\sqrt{2})$ | $6/23$ |

The substitutes give $(7/5)(6/23)=42/115\approx0.36522$, while the table gives $1/2$ for that pair. The two sides differ by a factor of $115/84\approx1.36905$. This is the only independent dimension cycle in the 62-row table. I obtained the same result when leaving the unlabeled first row of page 8 unattributed and when including it under the preceding plate, Ledoux 22.

Even distributing the discrepancy optimally across all three entries requires changing at least one by a factor of at least $(115/84)^{1/3}\approx1.11038$. If every ratio can change by a factor between $1/F$ and $F$, the closure discrepancy can shrink by at most $F^3$. Equality is achieved by dividing the printed $x_1/x_2$ by $F$ and multiplying both other ratios by $F$.

The horizontal dimension bars on manuscript PDF page 28 put $x_1/x_2$ within the conservative pixel envelope $[51/161,63/152]$, or approximately $[0.317,0.415]$. This contains the radical value of about 0.36940 and $42/115$. The printed $1/2$ is above the envelope. Both other printed fractions are within their respective pixel envelopes. If those two fractions are held fixed, the forced replacement $42/115$ contains the prime 23 and loses the 7-smooth harmonic classification and the $1:2$ treatise correspondence. This is a conditional consequence of preserving those two entries.

## Repeated approximation of a square-root ratio

Table 1 gives $1/\sqrt5$ as $4/5$ twice, on plate 5 ($x_2/y_2$, PDF page 7) and plate 33 ($x_1/x_4$, PDF page 8). The simpler $1/2$ lies strictly between $1/\sqrt5\approx0.44721$ and $4/5=0.8$. It has smaller numerator and denominator and is already used elsewhere in the same table. The horizontal dimension bars for plate 33 on PDF page 32 give an envelope of approximately $[0.377,0.531]$. It includes the radical value and excludes $4/5$.

## Method and scope

I extracted the embedded appendix images directly and measured the five labeled dimension bars on the right-hand schematics. The script takes the longest contiguous dark span at the listed pixel row and repeats this at grayscale cutoffs of 150, 185 and 220. It expands each endpoint by two additional pixels and uses the extreme width ratios as an envelope. The coordinates, spans and exact fractions are in `results.json`. These are width measurements of Rashid's schematic dimension bars. The 1847 engravings and the buildings themselves would provide separate architectural measurements.

A joint reconstruction should assign a single positive length to each dimension label and derive all reported ratios from those lengths. If approximate ratios are reported individually, a verifier can score their error and cycle closure separately and avoid using an inconsistent set to count design correspondences. The earlier audit checked the integer dictionary and the consistency of rounding identical values. A second contribution measured how matching rules alter baseline coverage. [Earlier audit](https://github.com/Okidoki9903/unsolved-science/pull/271) · [Matching-rule analysis](https://github.com/Okidoki9903/unsolved-science/pull/2514)

To reproduce the report, download the KU manuscript and run `python3 replay.py PATH_TO_PDF` with pypdf and Pillow. The script checks the PDF hash. Projection was tested with pypdf 6.21.4 and Pillow 13.0.0. [KU manuscript](https://kuscholarworks.ku.edu/server/api/core/bitstreams/52f18dc3-591f-4876-bcc4-eb1801b3666f/content)
