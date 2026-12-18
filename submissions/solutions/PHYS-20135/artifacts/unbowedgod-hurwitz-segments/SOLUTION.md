# PHYS-20135: Open Problems 2 and 6 on segments of Hurwitz polynomials

Type: reduction (two of the ten open problems of the source).

## The questions

Source: B. Aguirre-Hernández, F. R. García-Sosa, C. A. Loredo-Villalobos, R. Villafuerte-Segura, E.
Campos-Cantón, *Open Problems Related to the Hurwitz Stability of Polynomials Segments*, Math. Probl. Eng.
2018, Article ID 2075903, doi:10.1155/2018/2075903, open access (CC BY). Read in full in the authors'
repository copy, https://repositorio.ipicyt.edu.mx/handle/11627/4747.

Section 3.2, page 2 and top of page 3:

> **Lemma 5** (see [4, 5]). Let p1(s) and p2(s) be n-degree Hurwitz polynomials with leading coefficients of
> the same sign. Then the segment of polynomials [p1(s), p2(s)] is Hurwitz, if and only if there are not
> ω > 0 that satisfies the three conditions: (1) p1e(ω)p2o(ω) − p2e(ω)p1o(ω) = 0, (2) p1e(ω)p2e(ω) ≤ 0,
> (3) p1o(ω)p2o(ω) ≤ 0.
>
> **Open Problem 2.** Is it possible to get a result, based on the approach of the Segment Lemma, to be
> applicable when polynomials p0 and p1 have different degrees?

Section 4, page 4:

> **Open Problem 6.** Will there be a stable segment of polynomial that satisfies Rantzer's conditions but
> does not satisfy (11) or (17)?

Here (11) is `E(n,n)c È 0` and (17) is `Dc È 0`, two systems of linear inequalities in the coefficients `c` of
`p1` ("all components nonnegative and at least one positive"). Example 8 of the source is a segment that
satisfies (11) but neither (17) nor Rantzer's conditions, so Open Problem 6 asks for the converse.

## The answers

**Open Problem 2: yes, the Segment Lemma holds verbatim.** For Hurwitz polynomials of any degrees, with
leading coefficients of the same sign, the segment is Hurwitz if and only if no `ω > 0` satisfies (1), (2) and
(3). No extra condition for the drop of the degree is needed. The reason: if `deg p0 ≥ deg p1`, the degree is
constant on `0 < t ≤ 1` for `t p0 + (1 - t) p1`, the only degree drop is at the end point `t = 0`, and that end
point is Hurwitz by hypothesis. The boundary crossing argument therefore runs on the half-open interval.

**Open Problem 6: yes.** Take `p0 = s³ + s² + 5s + 1`, `p1 = s³ + s² + 4s + 2`. Then `p1 - p0 = 1 - s`, the
segment is `s³ + s² + (4 + t)s + (2 - t)`, which is Hurwitz because `4 + t > 2 - t`, and
`∂ arg(1 - iω)/∂ω = -1/(1 + ω²) < 0`, so all four of Rantzer's conditions (i) to (iv) hold. But
`E(3,3)c = (1, -8, 17, 2)` and `D(3,3)c = (0, 2, -6)`, so (11) and (17) fail. They also fail when the end points
are exchanged: `(1, -8, 17, 2)` and `(0, -2, 6)`.

## The Lean file

`HurwitzSegments.lean` (Lean 4.36.0, Mathlib; axioms propext, Classical.choice, Quot.sound).

| paper | Lean |
| --- | --- |
| Definition 1, Hurwitz polynomial | `Hurwitz p`: every complex root has negative real part |
| `t p0 + (1 - t) p1`, stable segment (Definition 2) | `seg`, `SegmentHurwitz` |
| `p^e(ω)`, `p^o(ω)`, formula (5) | `pe`, `po`; `aeval_I` proves `p(iω) = p^e(ω) + iω p^o(ω)` |
| Rantzer's conditions (6), (7), (8), (9) | `Rantzer1`, `Rantzer2`, `Rantzer3`, `Rantzer4` |
| `E(3,3)`, `D(3,3)` from (10), (14) | `E3`, `D3`; `example_8` reproduces both vectors printed in Example 8 |
| the sign relation in (11), (17) | `Semipos` |

```lean
theorem segment_lemma (p₀ p₁ : ℝ[X]) (h₀ : Hurwitz p₀) (h₁ : Hurwitz p₁)
    (hl : 0 < p₀.leadingCoeff * p₁.leadingCoeff) :
    SegmentHurwitz p₀ p₁ ↔ ¬ ∃ w : ℝ, 0 < w ∧ pe p₀ w * po p₁ w - pe p₁ w * po p₀ w = 0 ∧
      pe p₀ w * pe p₁ w ≤ 0 ∧ po p₀ w * po p₁ w ≤ 0

theorem open_problem_6 :
    Hurwitz (cubic 1 5 1) ∧ Hurwitz (cubic 1 4 2) ∧ SegmentHurwitz (cubic 1 5 1) (cubic 1 4 2) ∧
      Rantzer1 (cubic 1 5 1) (cubic 1 4 2) ∧ Rantzer2 (cubic 1 5 1) (cubic 1 4 2) ∧
      Rantzer3 (cubic 1 5 1) (cubic 1 4 2) ∧ Rantzer4 (cubic 1 5 1) (cubic 1 4 2) ∧
      ¬ Semipos ((E3 1 5 1).mulVec ![1, 1, 4, 2]) ∧ ¬ Semipos ((D3 1 5 1).mulVec ![1, 1, 4, 2]) ∧
      ¬ Semipos ((E3 1 4 2).mulVec ![1, 1, 5, 1]) ∧ ¬ Semipos ((D3 1 4 2).mulVec ![1, 1, 5, 1])
```

`segment_lemma` has no hypothesis on the degrees, so it contains Lemma 5 (equal degrees) as well;
`segment_lemma_of_natDegree_lt` is the case asked for. The proof uses no citation: the openness and
closedness of the Hurwitz set along the segment are derived from the product formula over the roots.
`∂ arg` is the derivative of the principal argument; for the example `1 - iω` stays in the right half plane,
so the principal argument has no jump.

`test_segment.py` compares the criterion with numerical roots on 400 random pairs of different degrees
(142 with a crossing, 258 without, no mismatch). It needs numpy. The Lean proof does not depend on it.

## Prior art

* The equal-degree Segment Lemma is due to Chapellat and Bhattacharyya. The boundary crossing method is
  standard. The contribution is the observation, with proof, that nothing changes for different degrees. It
  is elementary, and zero exclusion with a drop of the degree at an end point may be known to specialists. I
  found no source that states the lemma for different degrees.
* The survey by the same first authors, *Polynomial approaches in control theory*, Bol. Soc. Mat. Mex. 2026,
  doi:10.1007/s40590-026-00911-3, Section 3.2, still states the lemma for equal degrees only and answers
  neither question.
* Open Problem 1 of the source (a Białas-type criterion for equal degrees) does not look open: S. Białas,
  Opuscula Math. 25 (2005) 165, doi:10.7494/opmath.2005.25.2.165, quotes as its Theorem 2, from an earlier
  paper of Białas, exactly that criterion for two Hurwitz polynomials of the same degree. It is not claimed
  here.
* S. Białas and M. Góra, Linear Algebra Appl. 2011, doi:10.1016/j.laa.2011.07.042 (polytopes of complex
  polynomials) could not be obtained.
* OpenAlex lists ten papers citing the source; by title none concerns Open Problems 2 or 6. I searched the
  text of one of them, *Construction of Polynomial Polytopes by Using Segment Lemma* (2020), which uses equal
  degrees.
* Searches, 30 November 2026: OpenAlex ("segment lemma polynomials different degrees", "Bialas theorem same
  degree", "Rantzer growth condition coefficients", "boundary crossing theorem"), web searches ("Segment
  Lemma different degrees degree drop", "Rantzer conditions matrix inequality Aguirre Suárez"), and the
  working tree of `submissions/`.

## Scope

Answered: Open Problems 2 and 6. Not addressed: 1 (see above), 3, 4, 5, 7, 8, 9, 10.
