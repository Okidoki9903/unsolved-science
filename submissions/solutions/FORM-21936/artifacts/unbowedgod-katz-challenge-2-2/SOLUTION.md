# Katz's Challenge 2.2 fails in genus 16, 32, 64, ...

Problem ID: FORM-21936. Type: reduction (one of several open challenges of the paper is answered, for an
infinite set of genera). Lean file: `KatzChallenge.lean` (Lean 4.36.0, Mathlib).

## The question

N. M. Katz, *Some open questions about curves and abelian varieties over finite fields*, Vietnam J. Math.
51 (2023), 715-720, doi:10.1007/s10013-023-00612-8. Text used: the version on the author's page,
<https://web.math.princeton.edu/~nmk/k-curves_15.pdf> (6 pages, read in full; it thanks a referee, so
it is a post-review version). The journal version itself was not available to us.

Section 1: "Fix an integer g ≥ 2, a prime p, and a finite extension F_q/F_p. We denote by M_g(F_q) the set of
F_q-isomorphism classes of projective, smooth, geometrically connected curves of genus g over F_q [...]
We denote by SpW_g(F_q) the set of symplectic q-Weil polynomials [...] P_{C/F_q}(T) is the numerator of the
zeta function of C/F_q."

Section 2, p. 3:

> However, as a careful referee pointed out, when F_q is no longer the prime field, then curves over F_q which
> are Gal(F_q/F_p)-conjugate have the same zeta function, so the map M_g(F_q) → SpW_g(F_q) cannot be injective
> in general.
>
> **Challenge 2.2.** Fix g ≥ 10. Prove or disprove the existence of a constant D_g such that the map
> M_g(F_q) → SpW_g(F_q) is at most (#Gal(F_q/F_p))D_g to one.

## The answer proved here

**For g = 2^k with k ≥ 4 (g = 16, 32, 64, ...) no such constant D_g exists.** The counterexamples are in
characteristic 2. For n large, many curves of the form

    y² + y = a_0 x³ + a_1 x⁵ + a_2 x⁹ + ... + a_k x^(2^(k+1)+1),   a_k ≠ 0,

over the field with 2^n elements are pairwise non-isomorphic and have the same zeta function. Their number
exceeds n·D for every fixed D; the proof gives at least (2^n − 1)/(4k+7)^g of them.

```lean
theorem challenge_2_2_disproved (k : ℕ) (hk : 4 ≤ k) :
    ¬ ∃ D : ℕ, ∀ (n : ℕ) (F : Type) [Field F] [Fintype F], Fintype.card F = 2 ^ n →
      ∀ S : Finset (Fin (k + 1) → F), (∀ a ∈ S, a (Fin.last k) ≠ 0) →
        (∀ a ∈ S, ∀ b ∈ S, a ≠ b →
          IsEmpty (FunctionField (fam k a) ≃ₐ[F] FunctionField (fam k b))) →
        SamePoints F k (2 ^ k) S → S.card ≤ n * D
```

`challenge_2_2_fails` is the quantitative form: for all D and M and all large n, over every field with 2^n
elements there are more than D·n such curves with equal point counts over all extensions of degree at most M.
The curves are hyperelliptic, so the hyperelliptic variant (1) of Challenge 2.2 (p. 3) fails in the same genera.

## Proof

1. *Few point counts.* Let q = 2^n and let E be an extension of F_q. Let χ be the additive character of E with
   kernel {y² + y}. The curve has |E| + S affine points, where S = Σ_x χ(f(x)). Since
   f(x) = Σ a_i x^(2^(i+1)+1) is a quadratic form over F_2, S² is 0 or |E|·|R|, where R is the radical of its
   polar form. R lies in the zero set of a nonzero polynomial of degree at most 2^(2k+2), and |R| is a power of 2. So S takes
   at most 4k + 7 values, a bound that does not depend on q or E (`exists_valueSet`). Hence the vector
   (N_1, ..., N_M) of point counts takes at most (4k+7)^M values on the family.
2. *Isomorphisms.* Suppose the function fields of y² + y = f_1(x) and y² + y = f_2(x), with odd degrees at
   least 5, are isomorphic over F. Let t be the image of x. Gauss's lemma gives a relation
   c_2(x)t² + c_1(x)t + c_0(x) = 0 with deg c_i ≤ 2, because both fields have degree 2 over their rational
   subfields. If t is not in F(x), write t = a + by and z = a/b. Then c_1²(z² + z + f_2) = c_0c_2, and a parity
   argument on degrees gives deg f_2 ≤ 4, a contradiction. So t is in F(x), and by the same argument for the
   inverse map t = c_0/c_1 with deg c_i ≤ 1. Moreover f_1(t) = f_2 + α² + α for some α in F(x) (`iso_form`).
3. *Counting.* Given f_1 and (c_0, c_1), the last equation determines f_2 inside the family, because
   z² + z = g has no solution in F(x) when g has odd degree (`no_root`, `fam_inj`). So each isomorphism class
   meets the family in at most q⁴ members (`card_iso_le`). The family has (q−1)q^k members. Pigeonhole leaves at
   least (q−1)q^k / (q⁴(4k+7)^M) pairwise non-isomorphic members with equal (N_1, ..., N_M). For k ≥ 4 this is at
   least (q−1)/(4k+7)^M, which grows faster than any multiple of n = log_2 q.

## Lean statements against the paper

| Paper | Lean |
| --- | --- |
| F_q with q = 2^n; #Gal(F_q/F_p) = n | `[Field F] [Fintype F]`, `Fintype.card F = 2 ^ n`; the bound is `n * D` |
| curve over F_q | its function field `FunctionField f` = F(x)[y]/(y² + y + f(x)) |
| F_q-isomorphism of curves | isomorphism of F-algebras of function fields |
| family | `fam k a` = Σ_{i ≤ k} a_i X^(2^(i+1)+1), a_k ≠ 0 |
| geometrically connected | `curvePoly_map_irreducible`: irreducible over L(x) for every extension field L |
| same zeta function | `SamePoints F k (2 ^ k) S`: same number of affine points over every extension of degree at most g = 2^k |

Four standard facts connect the Lean theorem with the wording of the challenge. They are not formalized.

* Smooth projective geometrically connected curves over F_q are isomorphic over F_q exactly when their function
  fields are isomorphic over F_q.
* The smooth projective model of y² + y = f(x), char 2, deg f = m odd, has genus (m−1)/2 and exactly one point
  at infinity, which is rational (the standard genus formula for Artin-Schreier extensions). Here m = 2^(k+1) + 1
  (`fam_natDegree`), so g = 2^k. The affine model is smooth since the partial derivative in y is 1.
* Equal affine counts give equal counts on the projective models, because each has one more point.
* The numbers N_1, ..., N_g determine the zeta function of a genus g curve: they give a_1, ..., a_g by Newton's
  identities, and a_{g+i} = q^i a_{g−i} gives the rest.

Checks: all theorems use only the axioms `propext`, `Classical.choice`, `Quot.sound`. A Python check of random
members (n = 5, 6, 7, 8 and k = 1, 2, 3, 4) found S² = 0 or S² = 2^n·2^w with w ≤ 2k+2 in every case.

## Prior art and searches (1 December 2026)

* The curves are classical. According to arXiv:2112.02860 (whose references [12, 13] are two papers of van der Geer and van der
  Vlugt that we did not read), the curves y² + y = xR(x) were studied by them and are supersingular. The character sum
  computation in step 1 is the standard one. The new point is only that these curves settle Challenge 2.2 in these genera.
* Genus 2: D. Maisner and E. Nart, *Zeta functions of supersingular curves of genus 2*, arXiv:math/0408383, count the
  curves with a given zeta function. Katz's challenge concerns g ≥ 10.
* Semantic Scholar lists one paper that cites Katz's paper, arXiv:2406.09632. It cites it in the introduction
  only and treats Newton polygons. OpenAlex and Crossref list none. arXiv searches ("same zeta function" curves;
  "supersingular curves" "zeta function"; "doubly isogenous") and web searches for the challenge gave no answer. The texts of
  arXiv 1803.03509, 2112.02860, 2605.16729 and 2411.01832 were searched by keyword ("challenge",
  "non-isomorphic", "isomorphism classes", "same zeta") without a relevant hit.
* A remark of this kind may be known to experts. We found no place where it is written.

## Scope and what stays open

* Only g = 2^k with k ≥ 4, and only characteristic 2, are treated. Other genera g ≥ 10, and the version of the question
  with p odd, are not treated.
* Challenge 2.1, Challenge 2.2 in the other cases, the plane-curve variant, Question 4.1 and Challenge 5.2 are
  not touched. This is why the claim is a reduction and not a solution.
* Challenge 5.1 ("Prove or disprove that for every g ≥ 4, there exists no C/F of genus g whose Newton polygon has
  slopes {1/g repeated g times, (g−1)/g repeated g times}") has, as worded, a negative answer in earlier
  literature: J. Achter and R. Pries, *Generic Newton polygons for curves of given p-rank*, arXiv:1311.5846,
  Example 2.1, give the genus 4 curve y² = x⁹+x⁷+x⁶+2x⁵+x⁴+2x³+x²+x over F_3, and R. Pries, arXiv:1806.04654,
  after Question 7.2, reports genus 4 for all p, genus 5 for p ≡ 3, 4, 5, 9 mod 11 and genus 6 for p ≡ 2, 4 mod 7. We recomputed the
  point counts of the F_3 example: N_1, ..., N_4 = 4, 10, 28, 106, so P(T) = 1 + 6T⁴ + 81T⁸, with slopes 1/4
  and 3/4. The existence of such a curve in every genus is a different, open question.
