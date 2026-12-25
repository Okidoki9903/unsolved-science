# Weight-six generator audit for high-rate cyclic bicycle codes

December 1, 2026 · PHYS-0001

I reconstructed 37 cyclic bicycle presentations from Tables II–IV of the divisor-driven search preprint. Seventeen table entries, representing **15 distinct published presentations**, encode at least 15% of their physical qubits. **None contains a nonidentity stabilizer of weight six or less.** Consequently, changing the generating basis cannot make any of these presentations satisfy the milestone’s weight-six check requirement. That conclusion applies to the original physical qubits and stabilizer groups. Constructions with auxiliary qubits or a different code are outside this audit. [Divisor-driven search, Tables II–IV](https://arxiv.org/html/2608.09115v1#S5)

| Selected code parameters from the preprint | Published generator weight | Smallest nonzero stabilizer weight |
| --- | ---: | ---: |
| \([[66,20,5]]\) | 15 | 14 |
| \([[66,20,6]]\) | 22 | 12 |
| \([[66,20,7]]\) | 19 | 12 |
| \([[42,16,6]]\) | 22 | 12 |
| \([[54,16,6]]\) | 18 | 12 |
| \([[70,16,7]]\) | 38 | 14 |

The support sizes in Table II refer to the lifts \(u,v\). Multiplication by the common factor \(g\) can increase the check weights substantially. In the \([[66,20,6]]\) example both lifts have three terms. The actual check polynomials \(a=gu\), \(b=gv\) have 11 terms each, giving weight 22. Direct binary rank computation and the polynomial gcd independently reproduce all 37 reported dimensions and check weights. The \([[90,16,6]]\) presentation in Table II commutes as required for a CSS code, but reconstruction gives \(a\bar b+b\bar a\ne0\), an exception to the stronger symmetry stated for all entries in Remark 3. The audit does not recompute every advertised code distance. [Lift definitions and stronger symmetry](https://arxiv.org/html/2608.09115v1#S3)

## Exact weight test

For each CSS check row space, I reduce the unit vectors into its binary quotient space. Every support of size at most six splits into two supports of size at most three. Its vector belongs to the row space precisely when the two halves have equal quotient projections. Within each bucket of equal projections, XORing one fixed representative with all others spans every pairwise difference. This computes the exact span of all stabilizers of weight at most six. For the 17 eligible rows, both the X- and Z-type spans have rank zero. A mixed X/Z stabilizer has physical support equal to the union of its X- and Z-type supports, so it cannot be lighter than either component.

For the eligible row spaces with rank at most 29, an independent C++ checker enumerates every stabilizer by Gray code and computes its exact minimum nonzero weight. It checks 24 X- or Z-type table presentations, including repeated entries in different tables. For each of the three published 66-qubit variants it examines \(2^{23}=8{,}388{,}608\) binary vectors per basis. Those checks give the exact minima in the table. The absence of weight-six stabilizers applies even to generating sets with redundant checks or code-preserving qubit permutations and single-qubit Clifford gates.

## Reproduction

Use Python 3.12 and a C++17 compiler with `unsigned __int128` support. The reconstruction reads the pinned arXiv HTML and the exact weight checker uses the resulting stabilizer matrices. The saved JSON and TSV are included.

```sh
curl -fLsS https://arxiv.org/html/2608.09115v1 -o source.html
python audit_bicycle.py source.html reproduced.json
cmp reproduced.json audit-results.json
c++ -O3 -std=c++17 -o span_weights span_weights.cpp
python emit_span_rows.py reproduced.json | ./span_weights > reproduced-weights.tsv
cmp reproduced-weights.tsv span-weights.tsv
```
