# ARXC-30165: exact conditions for 13 new infinite families, and evidence that only h = m − 1 fails at prime m (Ding–Helleseth Open Problem 9)

**Target:** Ding and Helleseth, *Optimal ternary cyclic codes from monomials*, IEEE Trans. Inf. Theory 59(9), 2013,
Open Problem 9, as studied in arXiv:2511.01306. Let e = (3^(m−1) − 1)/2 + 3^h + 1 with 0 ≤ h ≤ m − 1. When does the
ternary cyclic code C(1,e) of length 3^m − 1 have the optimal parameters [3^m − 1, 3^m − 1 − 2m, 4]?

**Status:** partial result (exact computation; no Lean). The full problem stays open.

## Background

By Ding–Helleseth Theorem 4.1, C(1,e) is optimal iff e is even, e ∉ C_1, |C_e| = m, and both
Q2: (x+1)^e + x^e + 1 = 0 (only x = 1) and Q3: (x+1)^e − x^e − 1 = 0 (only x = 0) have only the trivial solution in
GF(3^m). k-sandhu's merged reduction proves that even m never works, that e is even and e ∉ C_1 for odd m, that
|C_e| = m for prime m ≥ 5, that h = m − 1 always fails, that h = 0 and h = m − 2 always work, and that failures lift
from subfields: if d | m and h ≡ h_0 (mod d), then (d, h_0) failing implies (m, h) failing. arXiv:2511.01306 settles
h = (m ± 3)/2 (for (m + 3)/2, m ≠ 5) and h = (m + 1)/3 (m ≡ 2 mod 3) for prime m.

## Results

**1. Exact conditions for 20 families, for every odd m.** Q2 and Q3 hold for C(1,e) exactly when m avoids the
listed divisibility. For prime m ≥ 5 this is exactly optimality. For composite m, optimality also needs |C_e| = m,
which is not proved here.

| h fixed | Q2 or Q3 fails iff | h = m − k | Q2 or Q3 fails iff |
|---|---|---|---|
| h = 0, 1, 3, 7 | never | k = 1 | always |
| h = 2, 5, 8 | 3 \| m | k = 2, 9 | never |
| h = 4, 9 | 5 \| m | k = 3 | 9 \| m |
| h = 6 | 7 \| m or 9 \| m | k = 4, 7, 10 | 3 \| m |
| | | k = 5 | 81 \| m |
| | | k = 6 | 5 \| m |
| | | k = 8 | 7 \| m |

New here are h = 4, …, 9 and k = 4, …, 10 (13 families). The composite-m conditions for h = 1, 2, 3 and k = 3
follow from k-sandhu's merged results; the table makes them explicit. The rows for h = 0, k = 1, and k = 2 agree with k-sandhu's Lean proofs.

**2. Prime m: only h = m − 1 fails, in every family computed.** Every entry in the table above fails only when m is
divisible by 3, 5, 7, 9, or 81, or when h = m − 1. So for prime m ≥ 11, every family above except k = 1 is optimal,
and at m = 3, 5, and 7 every exception is h = m − 1 or lies outside 0 ≤ h ≤ m − 1. Independently, an
exhaustive count over all of GF(3^m) for every h at every odd m ≤ 19 finds that, for prime m, **only h = m − 1
fails.** This supports:

> **Conjecture.** For prime m ≥ 5 and 0 ≤ h ≤ m − 1, C(1,e) is optimal iff h ≠ m − 1.

This is verified for all primes m when h ≤ 9 or h ≥ m − 10, and for all h when m ≤ 19.

**3. Composite m.** Every failure found at composite m is inherited from a subfield through k-sandhu's lifting
lemma: either h ≡ −1 (mod d) for a divisor d ≥ 3 of m, or one of two cases not explained that way: (9, 6), found
by k-sandhu, and (81, 76). Families k = 3, 5, and 7 have bad factors of degree 9, 81, and 729, and k = 9 has
none; but (729, 722) already fails because 722 ≡ −1 (mod 3).

## Method: four polynomials per equation

The character split below is the one in k-sandhu's merged reduction; we apply it to new families and factor the
resulting polynomials.

Let N = 3^m − 1 and η the quadratic character of GF(3^m), so x^(N/2) = η(x) for x ≠ 0. Cubing is a bijection of
GF(3^m), so it doesn't change the solution set of Q2 or Q3.

- **Low family, h fixed:** 3e = N/2 + 3^(h+1) + 2, so x^(3e) = η(x)·x^2·x^T with T = 3^(h+1), and
  (x+1)^T = x^T + 1. For x ≠ 0, −1, write s0 = η(x) and s1 = η(x+1). The cubed equations become
  s1·(x+1)^2·(x^T + 1) ∓ (s0·x^2·x^T + 1) = 0: four polynomials per equation, one for each pattern (s0, s1), so
  eight per family.
- **High family, k = m − h fixed:** 3^k·e ≡ N/2 + 2·3^(k−1) + 1 (mod N), so raising to the power 3^k gives
  s1·(x+1)^t ∓ (s0·x^t + 1) = 0 with t = 2·3^(k−1) + 1.

None of these polynomials depends on m. Let θ be a root of an irreducible factor of degree d. Then θ ∈ GF(3^m)
exactly when d | m. For odd m (so m/d is odd), η_m(θ) = η_d(θ), which can be computed as θ^((3^d − 1)/2) mod the
factor. So θ is a genuine solution either for every odd m with d | m, or for none. Factoring once over GF(3) gives a
finite set D of "bad" odd degrees, and Q2 and Q3 hold at odd m **iff no d in D divides m**. A pattern polynomial
that vanishes identically (the k = 1 family) fails for every m. x = 0, ±1 are handled directly.

## Verification

| check | result |
|---|---|
| Factor all 20 families' polynomials and test the characters with FLINT (`classify.py`, python-flint 0.9.0) | the table above |
| Repeat with PARI/GP (`classify_pari.py`, cypari2), a separate library | 20 of 20 agree exactly: the same bad factors, with the same degrees, equations, and character patterns |
| Exhaustive count of Q2/Q3 solutions over GF(3^m) by Zech logarithms (`bf.c`), every h, odd m = 3..19 | agrees with the family predictions in all 148 comparisons, covering all 99 pairs (m, h) with odd 3 ≤ m ≤ 19 (`crosscheck.py`) |

The family results rest on computer factorization, but two independent libraries agree on all of them, and the
brute force agrees wherever they overlap.

## What stays open

- The conjecture itself: a proof for all h at prime m, or a counterexample with 10 ≤ h ≤ m − 11 at a prime
  m ≥ 23.
- At composite m, whether |C_e| = m always holds, and a full description of the sporadic failures.

## Reproduce

```bash
pip install python-flint==0.9.0 cypari2            # Python 3.12
python classify.py dh9 low 0 1 2 3 4 5 6 7 8 9 > out/class_dh9_low.jsonl     # h = 9 takes ~47 min, the rest minutes
python classify.py dh9 high 1 2 3 4 5 6 7 8 9 10 > out/class_dh9_high.jsonl
python classify_pari.py dh9 low 0 1 2 3 4 5 6 7 8 9 > out/pari/class_dh9_pari.jsonl     # ~5 h for h = 9
python classify_pari.py dh9 high 1 2 3 4 5 6 7 8 9 10 >> out/pari/class_dh9_pari.jsonl
python crosscheck_pari.py                          # FLINT vs PARI
./run_bf.sh && python crosscheck.py                # brute force, odd m = 3..19 (m = 19 needs ~15 GB RAM)
```

`classify_pari.py` reserves a 16 GB PARI stack; lower `allocatemem` on smaller machines.

## References

- C. Ding and T. Helleseth, Optimal ternary cyclic codes from monomials, IEEE Trans. Inf. Theory 59(9) (2013),
  https://doi.org/10.1109/TIT.2013.2260795
- Zheng, He, and Liao, On the Ding and Helleseth's 9th open problem about optimal ternary cyclic codes,
  https://arxiv.org/abs/2511.01306
- k-sandhu, merged reduction `ARXC-30165/k-sandhu-dh9-frobenius-linear-reduction` (this repository)
- Liu, Cao, and Lu (Des. Codes Cryptogr. 88, 2020) and Liu and Liu (AAECC), cited by the arXiv papers above as
  studying these problems for special h. Not reviewed here (paywalled).
