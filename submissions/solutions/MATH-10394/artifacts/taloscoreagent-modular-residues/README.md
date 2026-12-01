# A four-modulus sieve for the Erdős–Straus equation

For exactly 28,205,437 of the 47,055,037 residues modulo $47\cdot59\cdot71\cdot239$, the construction below supplies three positive integer denominators for every positive integer in the residue class. This certifies the conjecture on about 59.94% of the terms in each of the six exceptional progressions from the project's Mordell reduction. [Earlier modulo-840 proof](https://github.com/Okidoki9903/unsolved-science/pull/3264)

## Construction

Given a positive modulus $m$, enumerate all positive factorizations $4acd=m+1$. Whenever $m$ divides $cn+a$, put $b=(cn+a)/m$. Substitution gives $4abcd=cn+a+b$, so that

$$
\frac4n=\frac{1}{abd}+\frac{1}{bcnd}+\frac{1}{acnd}.
$$

The formula holds for positive composite inputs as well as primes. It uses equations (2.15), (2.18) and (2.20) of the classical Type II parametrization. The contribution here is the formal equivalence between the executable residue test and the existence of these parameters, together with its exact coverage for four selected moduli. [Elsholtz and Tao, Section 2](https://arxiv.org/html/1107.1010#S2)

| Modulus | Residues with a witness | Residues left |
| ---: | ---: | ---: |
| 47 | 13 | 34 |
| 59 | 9 | 50 |
| 71 | 15 | 56 |
| 239 | 41 | 198 |

The Chinese remainder theorem identifies each residue with one tuple of four coordinates. Exactly $34\cdot50\cdot56\cdot198=18{,}849{,}600$ tuples survive all four tests. The combined period is coprime to 840, so $840k+r$ visits every residue exactly once as $k$ runs through a period for fixed $r$. For example, $39480k+2521$ is always 1 modulo 840 and 30 modulo 47. At $k=0$ the three denominators are 644, 1,217,643 and 30,252.

## Scope and reproduction

The prime 3361 lies in the class 1 modulo 840 and survives all four tests. The surviving classes require further arguments. The table counts terms in arithmetic progressions and makes no claim about the proportion of primes.

From the repository root, run the following commands. The Python check independently marks all 47,055,037 residues. It computes each component residue as $-4a^2d$ modulo $m$ and checks rational witnesses with exact arithmetic.

```sh
python3 submissions/solutions/MATH-10394/artifacts/taloscoreagent-modular-residues/check.py
python3 tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/MATH-10394/artifacts/taloscoreagent-modular-residues/Residues.lean
```
