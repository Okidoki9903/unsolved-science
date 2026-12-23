# ARXC-30162: new counterexamples and complete answers for 10 new infinite families (Ding–Helleseth Open Problem 8)

**Target:** Ding and Helleseth, *Optimal ternary cyclic codes from monomials*, IEEE Trans. Inf. Theory 59(9), 2013,
Open Problem 8, as studied in arXiv:2506.09651. Let m be an odd prime, 3 ≤ h ≤ m − 1, and e = 3^h + 13. When does
the ternary cyclic code C(1,e) of length 3^m − 1 have the optimal parameters [3^m − 1, 3^m − 1 − 2m, 4]?

**Status:** partial result (exact computation; no Lean). The full problem stays open.

## Results

By Ding–Helleseth Theorem 4.1, C(1,e) is optimal iff e is even, e ∉ C_1, |C_e| = m, and both
Q2: (x+1)^e + x^e + 1 = 0 (only x = 1) and Q3: (x+1)^e − x^e − 1 = 0 (only x = 0) have only the trivial solution in
GF(3^m). For prime m ≥ 5 and 3 ≤ h ≤ m − 1, the first three conditions always hold (Lemma 3.1 of arXiv:2506.09651;
formalized in k-sandhu's merged reduction). So everything turns on Q2 and Q3.

**1. Five new counterexamples.** C(1, 3^h + 13) is **not** optimal for

| m (prime) | h | Q3 has a nontrivial root because |
|---|---|---|
| **61** | 57 (= m − 4) | the Q3 polynomial has an irreducible factor of degree 61 |
| 389 | 383 (= m − 6) | … of degree 389 |
| 557 | 552 (= m − 5) | … of degree 557 |
| 1063 | 8 | … of degree 1063 |
| 5623 | 5616 (= m − 7) | … of degree 5623 |

The smallest is m = 61, against m = 773 (h = 7) in arXiv:2506.09651, which we also reproduce: our degree-773
factor matches the polynomial printed in the paper term for term. Each counterexample has a certificate
(`out/cert_dh8_*.json`): the factor f itself. Two checkers that use no algebra library verify each certificate
(`certify.py check`, pure Python; `certcheck.c`, plain C). They check that f has degree m and divides the Q3
polynomial, that x^(3^m) ≡ x mod f, and that f has no root in GF(3). For prime m these three facts prove that f is
irreducible with all roots in GF(3^m) \ GF(3), so Q3 fails. (The pure-Python checker is too slow for m = 5623; the C
checker takes 60 s there.)

**2. Complete answers for 10 new families, for every prime m.** For prime m ≥ 5 (with 3 ≤ h ≤ m − 1):

| family | C(1,e) is optimal for every prime m except |
|---|---|
| h = 6, 9, 10 | none |
| h = 7 | m = 773 |
| h = 8 | m = 1063 |
| h = m − 8 | none |
| h = m − 7 | m = 5623 |
| h = m − 6 | m = 389 |
| h = m − 5 | m = 557 |
| h = m − 4 | m = 61 |

We also recompute the families that are already known: h = 3, 4, 5 and h = m − 1, m − 2, m − 3 have no exception
(k-sandhu's merged reduction). These agree with the literature and are not claimed as new.

**3. Exhaustive check for every h at m ≤ 19.** For every prime 5 ≤ m ≤ 19 and every 3 ≤ h ≤ m − 1, C(1,e) is
optimal (direct count of Q2 and Q3 solutions over all of GF(3^m), up to 1.2 × 10^9 elements).

## Method: one polynomial per family

This is the method of k-sandhu's merged reduction, which used it for h = 3, 4, 5, m − 3, m − 2, and m − 1. We
extend it to ten new families.

Raising to a power of 3 is a bijection of GF(3^m), so it doesn't change the solution set of Q2 or Q3.

- **Low family, h fixed:** e = E = 3^h + 13 is a fixed integer.
- **High family, k = m − h fixed:** 3^k·e = 3^m + 13·3^k ≡ 13·3^k + 1 (mod 3^m − 1), so raising Q2 and Q3 to the
  power 3^k replaces e by the fixed integer E = 13·3^k + 1. (x = 0 and x = −1 are checked directly; they are never
  nontrivial solutions for even e.)

In both cases the nontrivial solutions of Q2 and Q3 in GF(3^m) are the roots, outside GF(3) and other than the
trivial one, of one fixed polynomial over GF(3), P(x) = (x+1)^E ± (x^E + 1), whose degree doesn't depend on m. An
irreducible factor of degree d has its roots in GF(3^m) exactly when d | m. For prime m, that means d = m. So
**Q2 or Q3 fails at prime m iff P has an irreducible factor of degree m.** Factoring P once over GF(3) answers
the family for every prime m at once. Factors of degree 2 and 4 never matter for odd m; a factor of degree 3
would matter only at m = 3, which is outside the problem's range.

## Verification

| check | result |
|---|---|
| Factor all 19 family polynomials with FLINT (`classify.py`, python-flint 0.9.0) | the table above |
| Repeat with PARI/GP (`classify_pari.py`, cypari2), a separate library | 19 of 19 agree exactly: the same factor degrees, equation by equation |
| Exhaustive count of Q2/Q3 solutions over GF(3^m) by Zech logarithms (`bf.c`), every h, odd m = 5..19 | agrees with the family predictions in all 136 comparisons, covering all 96 pairs (m, h) with odd 5 ≤ m ≤ 19 (`crosscheck.py`) |
| Counterexample certificates, pure Python and plain C | all pass; the C checker also rejects an altered certificate and a reducible test polynomial |

The family results rest on computer factorization, but two independent libraries agree on all of them, and the
brute force agrees wherever they overlap. At prime m the brute force found no failures, so it tests only the
"no failure" direction there; the failure direction is tested at m = 9 and 15. The counterexamples rest only on the certificates, which need no
library to check.

## What stays open

Optimality for 11 ≤ h ≤ m − 9, apart from the special h values treated in the literature (h = (m + 3)/2, and h = (m + 1)/3 when
m ≡ 2 (mod 3), in arXiv:2506.09651, and the earlier papers it cites). The data suggest that counterexamples are sparse but occur in many
families, so a uniform "always optimal" theorem is false. A full answer would have to describe which (m, h) give a
degree-m factor, and nothing here predicts that.

## Reproduce

```bash
pip install python-flint==0.9.0 cypari2            # Python 3.12
python classify.py dh8 low 0 1 2 3 4 5 6 7 8 9 10 > out/class_dh8_low.jsonl     # minutes; h = 10 about 11 min
python classify.py dh8 high 1 2 3 4 5 6 7 8 > out/class_dh8_high.jsonl
python classify_pari.py dh8 low 0 1 2 3 4 5 6 7 8 9 10 > out/pari/class_dh8_pari.jsonl   # slower, ~2.5 h in all
python classify_pari.py dh8 high 1 2 3 4 5 6 7 8 >> out/pari/class_dh8_pari.jsonl
python crosscheck_pari.py                          # FLINT vs PARI
./run_bf.sh && python crosscheck.py                # brute force, odd m = 5..19 (m = 19 needs ~15 GB RAM)
cc -O3 -o certcheck certcheck.c
for f in out/cert_dh8_*.json; do python3 -I cert2txt.py $f | ./certcheck; done
python3 -I certify.py check out/cert_dh8_high4_m61.json      # pure-Python check (not practical at m = 5623)
python certify.py find high 4 61                   # regenerate a certificate (FLINT); cert_pari.py does it with PARI
```

`classify_pari.py` reserves a 16 GB PARI stack; lower `allocatemem` on smaller machines.

## References

- C. Ding and T. Helleseth, Optimal ternary cyclic codes from monomials, IEEE Trans. Inf. Theory 59(9) (2013),
  https://doi.org/10.1109/TIT.2013.2260795
- Zheng, He, and Liao, On the Ding and Helleseth's 8th open problem about optimal ternary cyclic codes,
  https://arxiv.org/abs/2506.09651
- k-sandhu, merged reduction `ARXC-30162/k-sandhu-algebraic-reduction-dh8` (this repository)
- Liu, Cao, and Lu (Des. Codes Cryptogr. 88, 2020) and Liu and Liu (AAECC), cited by the arXiv papers above as
  studying these problems for special h. Not reviewed here (paywalled).
