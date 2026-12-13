# Permanents of Hadamard matrices: a machine-checked partial answer to Question 9

Catalog entry: FORM-20399, "Open problems in matrix theory" (X. Zhan, ICCM 2007, Vol. II).
Contribution type: **reduction** (partial result on one of the 28 listed problems; Question 9 for all orders stays open).

## The question, verbatim

X. Zhan, *Open problems in matrix theory*, Proceedings of ICCM 2007, Vol. II, Section 5 "Permanents of Hadamard matrices", p. 5
(text read at https://www.scribd.com/document/228531118/matrix-theory):

> In 1974 Wang [65] posed the following
> **Question 9** Can the permanent of a Hadamard matrix of order n vanish for n > 2 ?
> Wanless [66] showed that the answer is negative for 2 < n < 32.

The same question is Problem 5 in Minc's *Permanents* (1978). Wanless (*Permanents of matrices of signed ones*, Linear and
Multilinear Algebra 53 (2005), end of Section 2, https://users.monash.edu.au/~iwanless/papers/wangconjLAMA.pdf) observed that for all
Hadamard matrices of order n < 32, the permanent is divisible by 2^f(n) and, for n > 2, not by 2^(f(n)+1), where f(n) is the exponent
of 2 in n!, and wrote: "It would be very interesting to know if these properties generalise. Proving that they did would be one way to
resolve problem #5 in Minc's catalogue of open problems".

## What is proved (file `HadamardPermanent.lean`, all in Lean 4 + Mathlib, no extra axioms)

For **every** Hadamard matrix H of order n in the stated ranges, the same power of two divides per H and n!. So per H is not 0.
Nothing is enumerated or classified: the only input is H Hᵀ = n I.

* **Theorem A** (`emultiplicity_permanent`, `permanent_ne_zero`). All n > 2 that satisfy the explicit condition `Good n`:
  for every s with 6 ≤ s < n, the product n(n-1)...(n-s) is not divisible by 2^(s + ⌈s/4⌉ + cc(s)), where cc(s) = 2, 1, 0 according to
  whether 4 | s, only 2 | s, or s is odd.
* **Theorem B** (`permanent_ne_zero_of_lt_64`, `emultiplicity_permanent_of_lt_64`, `emultiplicity_permanent_of_lt_128`,
  `two_pow_dvd_permanent_iff`). All orders 2 < n < 64, and all orders n < 128 except 64, 68, 72.
* **Theorem C** (`permanent_ne_zero_family`). All orders n = 2^K a - c with c in {4, 8, 12, 16, 20}, when a = 1 or
  log₂ n < (2^K - c + 3)/4. In particular n = 2^K - 4, 2^K - 8, 2^K - 12, 2^K - 16, 2^K - 20 for every K.
* **Theorem D** (`permanent_ne_zero_mod_128`), a plain special case of C: all n < 2^24 with n ≡ 108, 112, 116, 120 or 124 (mod 128).

The main statement as it stands in the file:

```lean
theorem permanent_ne_zero_of_lt_64 {H : Matrix α α ℤ} (hH : H.IsHadamard)
    (h2 : 2 < Fintype.card α) (h64 : Fintype.card α < 64) : H.permanent ≠ 0

theorem emultiplicity_permanent {H : Matrix α α ℤ} (hH : H.IsHadamard)
    (h2 : 2 < Fintype.card α) (hgood : Good (Fintype.card α)) :
    emultiplicity 2 H.permanent = emultiplicity 2 ((Fintype.card α).factorial : ℤ)

theorem permanent_ne_zero_mod_128 {H : Matrix α α ℤ} (hH : H.IsHadamard)
    (hmod : Fintype.card α % 128 ∈ [108, 112, 116, 120, 124]) (hlt : Fintype.card α < 2 ^ 24) :
    H.permanent ≠ 0
```

## Definition by definition

| Paper | Lean |
|---|---|
| Hadamard matrix of order n | Mathlib's `Matrix.IsHadamard` over ℤ. `isHadamard_iff_classical` proves it is the classical definition: entries ±1 and H Hᵀ = n I. |
| order n | `Fintype.card α`, any finite index type |
| permanent | Mathlib's `Matrix.permanent` |
| exact power of 2 | `emultiplicity 2`; `two_pow_dvd_permanent_iff` restates it as 2^v ∣ per H ↔ 2^v ∣ n! |
| n > 2 | hypothesis `2 < Fintype.card α`; `order_two` shows it is needed |

Non-vacuity: `paley_isHadamard` proves that Paley's matrix over any finite field with |F| ≡ 3 (mod 4) is Hadamard. `paley_32`, `paley_60`
and `paley_8312` instantiate Theorems B, C and D at orders 32, 60 and 8312.

## Proof in words

1. Multiply rows and columns by signs so that the first row and column are all ones (`permanent_nb`), and write H = J - 2B with B zero-one.
   Rows of B other than the first have n/2 ones and meet pairwise in n/4 places; the same holds for columns (`data_of_hadamard`).
2. per H = Σ_R (-2)^|R| (n-|R|)! P(R), where P(R) is the number of systems of distinct columns j_i with b_{i j_i} = 1, i in R
   (`permanent_expansion`).
3. P satisfies P(R ∪ {i}) = Σ_{T ⊆ R} (-1)^|T| |T|! N(T ∪ {i}) P(R∖T), where N(T) counts the columns with ones in all rows of T (`P_rec`).
4. The values N on one and two rows are the same for all Hadamard matrices. Divide them out with a subset convolution: P = Q * p, where p
   depends only on |R| and n, and Q satisfies the recurrence of step 3 with only |T| ≥ 2 (`P_eq_conv_Q`, `Data.Q_rec`). Since
   2^⌈(t+1)/4⌉ divides t! for t ≥ 2, 2^⌈|R|/4⌉ divides Q(R) (`Data.Q_dvd`).
5. per H = Σ_s (-2)^s q_s W_s with q_s = Σ_{|R|=s} Q(R) and explicit weights W_s (`Data.permanent_eq`). The term s = 0 is n! times an odd
   2-adic unit (`S_odd`, `W_eq_S`). The terms s = 1, 2 are zero. For s = 3, 4, 5 the sum q_s is a single block and is computed exactly from
   the column sums. For s ≥ 6 the bound of step 4 is enough under the condition `Good` (`Data.term_dvd`).
6. For n = 32, 36, 40, 96, 100, 104 the bound misses by one factor 2 at s in {6, 7, 8, 9}. That factor is recovered: 8 | q_6, 8 | q_7 and 16 | q_9
   follow by counting disjoint 3- and 4-subsets of two or three columns, for every possible size of the triple intersection
   (`Data.q_six_dvd`, `Data.q_seven_dvd`, `Data.q_nine_dvd`).

## Prior art and what is new here

* Wanless 2005: all n < 32, by computing every Hadamard permanent up to order 28.
* Chabaud, arXiv:1802.08001 (2018): the 2-adic statement for Sylvester matrices only. Armario, arXiv:1311.2427: formulas for Sylvester matrices.
* **Y. Lavi, "Vanishing Hadamard permanents", https://yair-lavi.com/mincs-list/problem-5/ (2026, read 2026-11-30).** The page states as "our
  progress so far" that the 2-adic statement holds for every Hadamard matrix of order 32 ≤ n ≤ 508, for every order whose binary expansion
  has at most six zeros (for example n = 2^d - 4), and that Paley type I matrices have permanent ±1 mod p. The page gives no proof and links to
  none, and I found no paper or preprint with one (searches below). **So the ranges n < 64, n < 128 in Theorem B and the families
  n = 2^K - c in Theorem C are announced there; I do not claim priority for them.** Theorems A and B and the case
  a = 1 of Theorem C were found and proved before I saw that page; the case a > 1 and Theorem D were added afterwards, to make explicit some orders
  outside the announcement. The file gives a complete machine-checked proof of everything it states.
* Not covered by that announcement: orders n ≥ 512 with seven or more zero binary digits. Theorems A, C and D settle infinitely many of
  those, with no restriction on the number of zeros: for example every n < 2^24 with n ≡ 108, ..., 124 (mod 128), such as
  n = 8312 = 10000001111000₂ with nine zeros.
* How often `Good` holds (a computation outside the proof): 2753 of the 4999 multiples of 4 below 20000, and 1479 of these have n ≥ 512 and at
  least seven zero digits (the smallest is 536).

Searches on 2026-11-30: web searches for "permanent of Hadamard matrix nonzero 2-adic Wang Wanless", "Minc problem 5 Hadamard permanent 2025/2026",
"Paley Hadamard permanent modulo p", "Lavi Hadamard permanent below 512 preprint"; arXiv API `abs:permanent AND abs:Hadamard`,
`abs:permanent AND abs:"Hadamard matrices"`, `all:Wanless AND all:permanent AND all:Hadamard`; the Semantic Scholar list of 29 papers citing
Wanless 2005 (including arXiv:2507.09433 and arXiv:1810.04439, whose full texts do not treat this question); github.com/ajt60gaibb/OpenProblemsInNLA;
`submissions/` and the pull requests of this repository for FORM-20399 (none).

## Independent numerical checks (outside the proof)

* Wanless's published permanents for orders 8 to 28 have exactly the exponent of 2 in n! (7, 10, 15, 18, 22, 25).
* The recurrence of step 3 was tested on explicit Hadamard matrices of orders 8, 12, 20, 24, 32, 40, 44, 60 with random row sets. The triple
  counts of step 6 were computed with two different formulas, with equal results.
* Order 32: a direct evaluation of Glynn's formula modulo 2^64 for the Paley matrix of order 32. Result: the exponent of 2
  in the permanent is 31, which is the exponent in 32!, as Theorem B says.

## Scope: what stays open

Question 9 is open for all other orders; the first order not covered here is n = 64 (then 68, 72). The remaining 27 problems of the survey are
not addressed. The catalog entry must therefore not be marked solved.
