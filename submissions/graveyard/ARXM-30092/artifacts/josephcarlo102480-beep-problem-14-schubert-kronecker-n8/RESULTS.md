# Worley Problem 14 / Morales–Pak–Panova Conjecture 4.1: exhaustive check for small n

Problem: ARXM-30092 (D. R. Worley, *On the combinatorics of tableaux — a notebook of open problems*,
arXiv:2509.25446v3), **Problem 14**, taken from Morales–Pak–Panova, *Asymptotics of principal evaluations
of Schubert polynomials for layered permutations* (arXiv:1805.04341, Proc. AMS 147 (2019)), Conjecture 4.1.

Let Υ_w = 𝔖_w(1,…,1), the number of reduced pipe dreams of w. Let w ⊗ 1_k be the permutation of size kn
whose permutation matrix is P_w ⊗ I_k, i.e. (w ⊗ 1_k)(k(i−1)+b) = k(w(i)−1)+b for 1 ≤ b ≤ k.

* MPP Conjecture 4.1: Υ_{w⊗1_2} ≥ Υ_w^4 for every w ∈ S_n. MPP checked n ≤ 5 (still the stated range
  in the v2 revision of 2026-10-30).
* Worley's Problem 14 asks the same for every k ≥ 2: Υ_{w⊗1_k} ≥ Υ_w^(k²).

## Result (finite verification, not a proof)

No counterexample exists in the range below. Every w was checked up to inversion: Υ_w = Υ_{w⁻¹}, because
transposing a pipe dream swaps w and w⁻¹, and (w⊗1_k)⁻¹ = w⁻¹⊗1_k. That symmetry was also re-checked on
all of S_5.

| k | n | w checked (up to inverse) | violations | equality cases | all equality cases dominant | min ratio over non-dominant w | attained at | sha256 (first 16) |
|---|---|---|---|---|---|---|---|---|
| 2 | 1 | 1 | 0 | 1 | True | - | - | d2fab2a33b1c3438 |
| 2 | 2 | 2 | 0 | 2 | True | - | - | f7330add2a205047 |
| 2 | 3 | 5 | 0 | 4 | True | 5/4 = 1.2500 | 132 | dbf8071dc6272e77 |
| 2 | 4 | 17 | 0 | 10 | True | 5/4 = 1.2500 | 1324 | d92833b479aeba3d |
| 2 | 5 | 73 | 0 | 26 | True | 5/4 = 1.2500 | 13245 | cefe22ee94490b40 |
| 2 | 6 | 398 | 0 | 76 | True | 5/4 = 1.2500 | 132456 | 55acb9dfda0601e1 |
| 2 | 7 | 2636 | 0 | 232 | True | 5/4 = 1.2500 | 1324567 | 955d65dec9d29535 |
| 2 | 8 | 20542 | 0 | 750 | True | 5/4 = 1.2500 | 13245678 | 77aaf50e475bb0a3 |
| 3 | 1 | 1 | 0 | 1 | True | - | - | d2fab2a33b1c3438 |
| 3 | 2 | 2 | 0 | 2 | True | - | - | f7330add2a205047 |
| 3 | 3 | 5 | 0 | 4 | True | 245/128 = 1.9141 | 132 | ba54b7684f012c17 |
| 3 | 4 | 17 | 0 | 10 | True | 245/128 = 1.9141 | 1324 | 386ba61d6fb3deef |
| 3 | 5 | 73 | 0 | 26 | True | 245/128 = 1.9141 | 13245 | 8d72adaf3872dc34 |
| 3 | 6 | 398 | 0 | 76 | True | 245/128 = 1.9141 | 132456 | 07aaa4fd5980a863 |
| 4 | 1 | 1 | 0 | 1 | True | - | - | d2fab2a33b1c3438 |
| 4 | 2 | 2 | 0 | 2 | True | - | - | f7330add2a205047 |
| 4 | 3 | 5 | 0 | 4 | True | 14553/4096 = 3.5530 | 132 | c11379cfb5738489 |
| 4 | 4 | 17 | 0 | 10 | True | 14553/4096 = 3.5530 | 1324 | 95acb24cf418fbcb |
| 4 | 5 | 73 | 0 | 26 | True | 14553/4096 = 3.5530 | 13245 | fe0b08daa529aec6 |
| 5 | 3 | 5 | 0 | 4 | True | 66806883/8388608 = 7.9640 | 132 | 19748a299aa402df |
| 5 | 4 | 17 | 0 | 10 | True | 66806883/8388608 = 7.9640 | 1324 | 18c7b47fd1b8025f |

(The rows for n ≤ 2 are trivial.) In total **all of S_n for n ≤ 8 at k = 2** (40,320 permutations at
n = 8, versus n ≤ 5 previously), **n ≤ 6 at k = 3**, **n ≤ 5 at k = 4** and **n ≤ 4 at k = 5** satisfy
the inequality. The largest Kronecker permutations evaluated have size 16–20.

Observations from the data (not proved):
1. Equality Υ_{w⊗1_k} = Υ_w^(k²) holds exactly for the dominant (132-avoiding) w, where both sides are 1.
   For every non-dominant w in the range the inequality is strict.
2. For every k tested, the smallest ratio Υ_{w⊗1_k}/Υ_w^(k²) over non-dominant w is attained at w = s_2 = 132
   (padded with fixed points). The values are 5/4 (k=2), 245/128 (k=3), 14553/4096 (k=4) and
   66806883/8388608 (k=5). So the data suggests the sharper bound Υ_{w⊗1_2} ≥ (5/4)·Υ_w^4 for non-dominant w.

Not finished: k = 2, n = 9 (Kronecker size 18, 182,750 classes up to inversion). The run was stopped
after the first 16,915 classes in lexicographic order (all with w(1) = 1, up to w = 169457832; 16,915 of the 20,542 classes with w(1) = 1), with no violation. That is a partial result only.

## Method

* `ups.cpp`: Υ_w via the Lascoux–Schützenberger transition formula, in the specialised form of
  Anderson–Panova–Petrov (arXiv:2603.20104, Thm 2.2). It uses exact unsigned 128-bit arithmetic with
  overflow detection (none occurred) and a memoised DFS shared across all w. The comparison with Υ_w^(k²)
  is also exact: if the power exceeds 2^128 it is necessarily bigger than Υ_{w⊗1_k}, which fits, and the
  row is flagged as a violation. No such row occurred.
* Independent checks of the evaluator:
  - `macdonald.py`: Macdonald's reduced-word identity, exact rationals.
  - `bjs.py`: Billey–Jockusch–Stanley compatible sequences.
  - These agree with each other on all of S_1..S_5. `crosscheck.py` re-derives every row of k2_n2..k2_n6,
    k3_n3, k3_n4 and k4_n3 (both Υ_w and Υ_{w⊗1_k}, Kronecker sizes up to 12) with `macdonald.py`.
    There were 0 mismatches across 522 rows.
  - `closedform_check.py` compares `ups.cpp` at sizes 6–18 with Morales–Pak–Panova product formulas
    (arXiv:1707.00931): Cor. 1.5 for 351624⊗1_a, and Cor. 1.4 for 1_c×(2413⊗1_a). All match.
* Side finding: the closed form printed in Cor. 1.4 / Cor. 5.11 of arXiv:1707.00931 (also in the ALCO
  version) is off by exactly a factor Φ(2a) for a = 2, 3. Its denominator has Φ(2a)², while the paper's
  own proof (Υ = s_µ(1^(2a+c)), µ = (2a)^a a^a, hook-content) gives values that match all three of our
  evaluators. The proof is right and the printed superfactorial form has an exponent typo. This is
  checked numerically for a ≤ 3, not proved in general.

## Reproduce

`bash reproduce.sh` (needs g++ and python3; about 5 minutes and 2.5 GB RAM). It rebuilds every result
file, runs the independent cross-checks, prints the table above and greps for `VIOLATION`.
`k2_n8.txt` is included, with one line per class: `w Υ_w Υ_{w⊗1_2} Υ_w^4`.
