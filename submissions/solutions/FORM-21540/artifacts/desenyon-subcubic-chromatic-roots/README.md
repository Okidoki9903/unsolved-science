# FORM-21540, Sokal's Question 3.4(a): chromatic roots of graphs of maximum degree 3

**Source.** A. D. Sokal, "A personal list of unsolved problems concerning lattice gases and antiferromagnetic Potts
models", arXiv:cond-mat/0004231, Question 3.4(a): *"What is the sharp bound C_opt(Δ)? … Is C_opt(3) = 3?"*

C_opt(Δ) is the smallest radius such that every chromatic root of every graph of maximum degree Δ lies in
|q| ≤ C_opt(Δ). K4 has P(q) = q(q−1)(q−2)(q−3), so C_opt(3) ≥ 3. G. Royle (blog "Chromatic Roots I", 2011)
conjectures more strongly that among r-regular graphs the root of largest modulus belongs to K_{r,r}, with the sole
exception K4 for r = 3. Royle reports no counterexample found in 20 years. As far as we know, the question is open.

## Result (exact, exhaustive; evidence, NOT a proof of C_opt(3) = 3)

**Reduction to 2-connected graphs.** P_G is the product of the chromatic polynomials of the blocks of G divided by
q^{(#blocks − 1)}. So the zero set of G is {0} together with the union of its blocks' zero sets. A block of a graph
of maximum degree ≤ 3 is K2 (zeros 0, 1) or a 2-connected graph of maximum degree ≤ 3. It is therefore enough to
check every 2-connected graph of maximum degree ≤ 3, which nauty enumerates as `geng -C -D3 n`.

**Method (pure Python, exact integers and rationals).**
- `chrompoly.py`: chromatic polynomial by deletion-contraction.
- `schur.py`: Cohn's Schur-stability recursion applied to p(Rz), which decides exactly whether every zero lies in the
  open disc |q| < R. Content normalization at each step changes neither the zeros nor the tests.

| n | 2-connected graphs with max degree ≤ 3 (`geng -C -D3 n`) | not all zeros in \|q\| < 3 | not all zeros in \|q\| < 29/10 |
|---|---|---|---|
| 3 | 1 | 0 | 0 |
| 4 | 3 | 1 (K4) | 1 (K4) |
| 5–12 | 4 + 10 + 18 + 49 + 115 + 349 + 1,011 + 3,421 = 4,977 | 0 | 0 |
| 13 | 11,679 | 0 | 0 |
| 14 | 43,418 | 0 | 0 |
| 15 | 165,993 | 0 | 0 |
| **total, n ≤ 15** | **226,071** | **K4 only** | **K4 only** |

**Theorem (computer-verified).** Let G be any graph of maximum degree ≤ 3 all of whose blocks have at most 15
vertices; in particular, any graph of maximum degree ≤ 3 on at most 15 vertices.
- If no block of G is K4, then every chromatic root of G satisfies |q| < 29/10.
- Otherwise, the only chromatic root with |q| ≥ 29/10 is q = 3.

So for these graphs C_opt(3) = 3, and the gap is real: the next-largest modulus is below 2.9. K_{3,3} has
|q| = 2.8948 (`test_chromatic.py` certifies that it lies in |q| < 29/10 and not in |q| < 289/100).

**Reproduce.** `brew install nauty`, then:
```
for n in $(seq 3 15); do geng -C -D3 -q $n | python3 -I exhaustive.py $n; done
```
`python3 -I test_chromatic.py` runs the independent checks:
- the chromatic polynomial against brute-force colouring counts (k = 0..4, 60 random subcubic graphs);
- known polynomials (K4, Petersen, K_{3,3});
- Schur-Cohn positive and negative controls.

**Limits.** This is evidence for C_opt(3) = 3. It is not a proof, which would need graphs of every size. A random
hill-climbing search over graphs with up to 16 vertices also found nothing above K_{3,3}.
