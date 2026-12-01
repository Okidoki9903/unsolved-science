# The coordinate gcd condition does not characterise just touching covering systems

## Target

J.-M. De Koninck and I. Kátai, *On an open question regarding generalized number systems in Euclidean
spaces*, Annales Univ. Sci. Budapest., Sect. Comp. 52 (2021), 93-96 (the source of FORM-21940; full text
read). Section 2 poses the open question "Under what condition is it true that (A, M) is a JTCS?" and then,
for M = diag(m_1, ..., m_k) with |m_j| > 1, derives the necessary condition

> GCD(a_1^(j), ..., a_{t-1}^(j)) = 1 for each j = 1, ..., k

and ends with: **"The question is: Is this condition sufficient?"**

Here A contains 0 and is a complete residue system modulo M Z^k (the source prints "modulo t" in this
paragraph; with vectors this is the residue system modulo M of its Section 2), H = {sum_{v>=1} M^{-v} c_v :
c_v in A}, and (A, M) is a JTCS if different integer translates of H overlap in Lebesgue measure 0.

## Result

**No.** For every k >= 2 and every diagonal M with all |m_j| > 1 there is a complete residue system A that
satisfies all the gcd conditions and is not a JTCS. Moreover:

- if some |m_j| >= 3, A can be chosen to generate Z^k as a group, so strengthening the condition to
  "A generates Z^k" does not help either;
- the failure occurs under the source's standing hypothesis |λ_1| > ... > |λ_k| > 1, for every k >= 2;
- smallest instance in this family with a generating digit set: M = diag(3, 2) and
  A = {(0,0), (1,0), (2,1), (0,3), (1,3), (2,4)};
- in the positive direction, for a product digit set A = A_1 x ... x A_k the one-dimensional
  representations combine, so with Theorem A of the source (Michalek) the gcd condition is sufficient there.

## Construction

Pick coordinates i0 != i1 and put q = |m_{i1}| + 1, which is 1 modulo m_{i1}. Start with the standard digits
0 <= d_j < |m_j| and replace the i1-th coordinate by b(d_{i0}) + q d_{i1}, where b = 1 for the largest digit
in coordinate i0 and b = 0 otherwise. Residues: q d = d modulo m_{i1}, so this is still a complete residue
system. gcd: every coordinate takes the value 1.

## Proof that it is not a JTCS

*Arithmetic form.* If sum_v M^v (c_v - d_v) = e_{i1}, the i0-coordinate gives sum_v m_{i0}^v (a_v - a'_v) = 0
with digits in [0, |m_{i0}|), hence a_v = a'_v for all v. Then the b-terms cancel in coordinate i1, and the
i1-coordinate of the sum is a multiple of q >= 3, not 1. So Γ - Γ is not Z^k.

*Measure form (the definition itself, no external theorem).* Let L be the sublattice of integer vectors whose
i1-coordinate is divisible by q. Expanding the i0-coordinate first, then (x_{i1} - g)/q, where g is the
contribution of the b-terms, shows H + L = R^k. If (A, M) were a JTCS, then e_{i1} + H would meet each
H + n, n in L, in measure 0, because e_{i1} is not in L. Since these translates cover R^k, H would have
measure 0, and then so would R^k.

## Scope and prior art

- This settles the yes/no question that closes the source. The broader prompt "under what condition" is not
  given a new complete characterisation.
- Mechanism: the obstruction is an instance of the quasi-product form that Lagarias and Wang (J. Fourier
  Anal. Appl. 3, 1997) identified as the exceptional case for lattice tilings by self-affine tiles with
  reducible characteristic polynomial. That paper could not be opened here (the host refuses automated
  access); it is cited through arXiv:1203.0758, Remark 1.2. No answer to the De Koninck-Kátai question and
  no citing paper was found in a literature search (November 2026), and no novelty is claimed for the
  general tiling mechanism.
- Theorem A (the one-dimensional gcd theorem of Michalek) is not formalised; the product statement in Lean
  takes the one-dimensional representations as hypotheses.

## Lean

`JustTouching.lean`: `gcd_condition_never_sufficient`, `generating_not_sufficient`, `question_answer`,
`question_answer_distinct_eigenvalues`, `smallest_instance`, `product_digits_suffice`.
Check with `python tools/lean_check.py <path>/JustTouching.lean`.
