# MATH-10390.M1 · Exact bounded search for the (3,5,n) Beal family

There is no primitive solution with one cube, one fifth power, and one \(n\)th power for any integer \(n\ge3\), in any additive placement, when every powered term is at most **\(2^{115}\)**. The result combines exact enumeration of 27 prime signatures with published theorems for three small signatures. For \((3,5,7)\), two independent implementations agreed on the complete counts. This is a height-bounded result for one family of signatures. [Unsolved Science Beal problem](https://unsolvedscience.org/problems/#MATH-10390) · [Ratcliffe and Grechuk's general \(2^{100}\) computation](https://arxiv.org/abs/2412.11933)

## Coverage

Write the nonzero powered magnitudes as \(a^3,b^5,c^n\) with positive bases. When \(n\) has a prime factor \(q\ge7\), replace \(c\) by \(c^{n/q}\). This preserves the powered term and primitivity. For \(c\ge2\), the height ceiling implies \(n\le115\), so only primes \(7\le q\le113\) can occur. The case \(c=1\) has the same powered term as the enumerated seventh power of one.

If all the prime divisors of \(n\) lie in \(\{2,3,5\}\), it is divisible by 3, 4, or 5. Reducing to the corresponding divisor gives a signature treated by Bruin, Siksek–Stoll, or Bennett–Vatsal–Yazdani, respectively. These results rule out nonzero primitive solutions for the required signed equations. [Bruin, *On powers as sums of two cubes*](https://doi.org/10.1007/10722028_9) · [Siksek and Stoll](https://arxiv.org/abs/1103.1979) · [Bennett, Vatsal and Yazdani](https://doi.org/10.1112/S0010437X04000983)

For each enumerated prime \(q\), the search tests both \(a^3=b^5+c^q\) and \(a^3=|b^5-c^q|\). These cover every placement. Any prime dividing two bases divides the third by the equation. Local divisibility checks can therefore discard pairs of bases sharing a prime. For each pair, any surviving candidate must be a cube modulo each prescribed modulus. The implementation traverses the complete set of compatible residue classes using the Chinese remainder theorem, evaluates exact 128-bit arithmetic, then verifies the cube and the coprimality of the bases. A floating-point cube root supplies an initial guess in the first implementation. Exact integer comparisons correct and verify it. The independent implementation uses a different residue wheel and an integer Newton iteration for the cube root.

## Checks and counts

For \((3,5,7)\) the enumeration covers all positive fifth-power bases through **8,388,608** and seventh-power bases through **88,204**. Both implementations reproduced these counts after all local residue and coprimality filters.

| Placement of the cube | Local survivors | Exact positive cube hits within the height bound | Primitive hits |
|---|---:|---:|---:|
| Sum of fifth and seventh powers | 184,156,319 | 1 | 0 |
| Absolute difference of fifth and seventh powers | 184,153,465 | 2 | 0 |

Across all 27 prime signatures, the primary sieve visited **22,600,598,547** candidates after its first residue filter, **377,356,406** survived all local filters, and **19** were exact cube hits within the bound. None was primitive. Small brute-force comparisons matched for seven signature and ceiling combinations. As a larger positive control, the same code recovered \(1414^3+2213459^2=65^7\) under ceiling \(2^{43}\). [Published positive control](https://www.mathe2.uni-bayreuth.de/stoll/papers/genfermat-final.pdf)

## Current proof literature for (3,5,7)

September 2026 preprints by Chocian and Jaswal give different proofs for the fixed signature \((3,5,7)\). The bounded calculation above is independent of those preprints. I separately reproduced the finite comparison in Chocian's exceptional-field argument at 29. Enumeration over \(\mathbb F_{29}\) recovers the four candidate specializations. Direct point counts over \(\mathbb F_{29}\) and \(\mathbb F_{29^2}\) reproduce the four trace polynomials. All 24 resultants against the paper's six supplied annihilators are nonzero mod 7. This check takes those six factors as input and leaves their exhaustiveness, the other proof sectors, and Jaswal's independent proof unverified here. [Chocian preprint](https://arxiv.org/abs/2609.26996) · [Jaswal preprint](https://doi.org/10.5281/zenodo.22949748)

## Reproduce

The archive includes both C++ searches, the brute-force control, complete prime-by-prime counts, and the finite comparison. Compile with a C++20 compiler that supports unsigned 128-bit integers. The full searches each take several minutes on a laptop.

```sh
c++ -O3 -std=c++20 sieve.cpp -o sieve
c++ -O3 -std=c++20 reference.cpp -o reference
python3 check_small.py ./sieve
./sieve 43 2 7 > control-replay.csv
python3 family.py ./sieve 115 family-replay
./reference 115 > reference-replay.csv
python3 -m pip install sympy==1.14.0
python3 hecke_mod29.py hecke-replay.json
```
