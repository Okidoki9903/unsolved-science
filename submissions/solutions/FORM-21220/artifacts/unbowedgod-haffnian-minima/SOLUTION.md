# FORM-21220: minima of the k-haffnian on the perfect matching polytope

Contribution type: `reduction`. Two of the questions on the slides are answered in part. The catalog ID
is a list of problems and stays open.

## The question

The catalog entry points to S. Friedland, *Some open problems in matchings in graphs*, slides for the AIM
workshop of 9 December 2011 (<http://homepages.math.uic.edu/~friedlan/AIM8Dec11verB.pdf>). Slide 24 reads:

> Denote by Ψ₂ₙ the subset of all symmetric doubly stochastic matrices of the above form
>
> Problem: Find μₙ,ₙ := min haf(A), A ∈ Ψ₂ₙ
>
> FALSE CONJECTURE: The minimum is achieved only for the matrix 1/(2n−1) A(K₂ₙ)

(The symbol for the polytope is lost in the text layer of the slides. It is written Ψ₂ₙ here, as in the
paper below. "The above form" is: convex combination of symmetric permutation matrices with zero diagonal.)

The BIRS version of the same talk (1 February 2011, slides 16 and 17,
<http://homepages.math.uic.edu/~friedlan/Friedland1fFeb11.pdf>) also states the "analog of the Tverberg
conjecture" for every k. The written source that both talks refer to is arXiv:1102.2542v2, pages 2 and 3:

> Our problem is to find or give a good lower bound for
> min_{B∈Ψ₂ₙ} haf_k(B) = μ_{k,n} for k = 2, …, n. (1.3)
>
> It is tempting to state, as in the case of the van der Waerden and Tverberg's conjectures that
> μ_{k,n} = haf_k(1/(2n−1) A(K₂ₙ)) for k = 2, …, n. (1.4)
> Equality holds if and only if B = 1/(2n−1) A(K₂ₙ). […] As we show in §3, this conjecture is true for
> k = 2. However for k = n and n big enough (1.4) is wrong as explained below.

## What is proved

All statements are in `HaffnianMinima.lean` (Lean 4.36.0, Mathlib).

1. **Linear range.** If 2 ≤ k ≤ n and 14k ≤ n + 30, then (1.4) holds with its equality clause: the uniform
   matrix is the unique minimizer of haf_k on Ψ₂ₙ. Hence
   μ_{k,n} = (2n)! / ((2n−1)^k · 2^k · k! · (2n−2k)!). (`haf_min`, `haf_U`, `mu_eq`)
2. The same holds on the larger set of all symmetric doubly stochastic matrices with zero diagonal.
   (`haf_min_stoch`)
3. **First case with a different minimizer.** μ_{3,3} = 29/243. The value is attained by the matrix with 1/3
   inside two triples and 1/9 across. (`mu_three_three`)

```lean
theorem mu_eq (k n : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) (h : 14 * k ≤ n + 30) :
    IsLeast (haf k '' Psi n) (((2 * n).factorial : ℝ)
      / ((2 * (n : ℝ) - 1) ^ k * (2 ^ k * k.factorial * (2 * n - 2 * k).factorial)))

theorem haf_min (k n : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) (h : 14 * k ≤ n + 30) :
    ∀ B ∈ Psi n, haf k (U n) ≤ haf k B ∧ (haf k B = haf k (U n) ↔ B = U n)

theorem mu_three_three : IsLeast (haf 3 '' Psi 3) (29 / 243)
```

## Definitions, line by line

| Paper | Lean |
| --- | --- |
| matching in K₂ₙ | `IsMatching M`: two edges of `M` with a common vertex are equal |
| M_k(K₂ₙ) | `matchings univ k`: sets of `k` non-diagonal elements of `Sym2 (Fin (2*n))` that are matchings |
| haf_k(B), "the sum of all weighted k-matches in K₂ₙ given by B" | `haf k B`: sum over `matchings univ k` of the product of the entries |
| entry b_ij of a symmetric matrix on the edge {i, j} | `weight B e`, equal to `B i j` for symmetric `B` (`weight_mk`) |
| symmetric permutation matrices with zero diagonal | `PermMat n`: matrices of involutions without fixed points |
| Ψ₂ₙ | `Psi n = convexHull ℝ (PermMat n)` (the definition by extreme points, not Edmonds' inequalities) |
| 1/(2n−1) A(K₂ₙ) | `U n` |
| μ_{k,n} | `IsLeast (haf k '' Psi n) _`, so attainment is part of the statement |

Non-vacuity: `U_mem` proves `U n ∈ Psi n` for n ≥ 1, `splitMat_mem` proves that the minimizer of part 3
lies in `Psi 3`, `unif_isStoch` gives an instance of the structure `IsStoch`.

## Proof of the linear range

Put N = 2n, u = 1/(N−1), X = B − U, and let Φ_l(S) be the weight of the l-matchings that avoid the vertex
set S. Row sums of X vanish. Deleting vertices gives

2k · haf_k(B) = E_{k−1} + u(N−2k+2)(N−2k+1) · haf_{k−1}(B), E_l = Σ_{v≠w} x_vw Φ_l({v,w}),

and the same identity with E = 0 holds for U. So E_l ≥ 0 for all l < k gives haf_k(B) ≥ haf_k(U) by
induction. With L_l(S, v) = Σ_{z∉S} x_vz Φ_l(S ∪ {z}) one has, for v in S,

L_{l+1}(S, v) = −(Σ_{s∈S} x_vs) Φ_{l+1}(S) − u(N−|S|−1−2l) L_l(S, v) − Σ_{z∉S} x_vz L_l(S ∪ {z}, z).

Two steps of it, starting from S = {v}, give

E_{l+2} = S_{l+1} + u²(N−4−2l)(N−2−2l) E_l + u(2N−7−4l) Q_l + C_l,

where S_{l+1} = Σ x_vw² Φ_{l+1}({v,w}), Q_l = Σ x_vz L_l({v,z}, z) and C_l = Σ x_vz x_zq L_l({v,z,q}, q).
Let Y = |X| entrywise (row sums at most 2) and τ = Σ x_vw². The recursion bounds |L_l(S, v)| by
haf_l(B)·(Σ_{s∈S} 𝔹_vs + 𝔻_v), where 𝔹 and 𝔻 are nonnegative and defined by the matching recursion in Y, as
long as haf_l ≤ haf_{l+1}/12. The inequality
Σ Y_vz Y_zs 𝔹_sv ≤ β τ (β a bound for row and column sums of 𝔹) then gives |Q_l| ≤ (484/297) τ haf_l and
|C_l| ≤ (1760/297) τ haf_l. The condition haf_l ≤ haf_{l+1}/12 follows from
(N − 4l) haf_l ≤ 2(l+1) haf_{l+1} in the stated range, and S_{l+1} ≥ (5/6) τ haf_{l+1}. Since
(2·484 + 1760)/297/12 < 5/6, E_{l+2} is positive unless τ = 0.

## Proof of μ_{3,3} = 29/243

Along a ray from U the haffnian is 3/25 + t²(q + t·s) with q ≥ 0, so on a segment it is at least the smaller
of its end values (`ray`). It is enough to bound it on the facets.

* Facet b_ab = 0 (`facet_zero`): after a linear change of variables 4·haf − 1/2 becomes the polynomial
  `facetF`, and `facet_all` shows it is at least −11/486. So the haffnian is at least 29/243 there.
* Facet b_ab + b_bc + b_ac = 1 (`facet_tri`): the haffnian becomes Σ r_i c_ij s_j + perm(c) for a nonnegative
  3×3 matrix c of total 1 with row sums r and column sums s. `cert3` is an exact identity that writes
  (Σ c)(Σ r_i c_ij s_j + perm(c) − (29/243)(Σ c)³) as a sum of products c_a c_b · (positive semidefinite form).
  The forms were found by semidefinite programming, rounded to rationals with denominator 864 or less, and
  are checked by `ring` and explicit squares.

Edmonds' inequalities for triples are used and needed: two disjoint triangles with weight 1/2 have haffnian 0
but lie outside Ψ₆.

## Prior art

* Friedland, arXiv:1102.2542 and arXiv:1112.5632 (§6): (1.4) for k = 2, local minimality of the uniform matrix
  for every k, failure for k = n large (credited there to S. Norin and the Klee graphs of Cygan, Pilipczuk,
  Škrekovski).
* This repository, ARXM-30123 (the survey arXiv:1112.5632 is a separate catalog ID):
  * `jakeybakeypants-six-vertex-haffnian`: the split matrix with haffnian 29/243 < 3/25. The upper bound for
    μ_{3,3} is due to that submission.
  * `noeloo6-sharp-matching-counts-and-haffnian-minima` (PR #2912, merged 30 November 2026): states that it proves
    (1.4) with uniqueness for k = 3 and every n ≥ 4, and for general k when 2n > 8(k−2)² + 8(k−2) − 4, by strict
    convexity. The arguments are in prose. Its Lean file checks scalar estimates. It says "The precise minimum on
    the six-vertex polytope is not determined here."

  New here relative to these: the range is linear in n instead of of order √n (it is larger from k = 5 on,
  and smaller for k = 3 and 4, where the earlier result is stronger), the whole argument is checked in Lean, and
  the exact value μ_{3,3} is determined.
* Borbényi and Csikvári, arXiv:2006.16815: an unweighted, K_{d+1}-normalized inequality for the matching
  partition function of d-regular graphs with small activity. It is a different comparison.

Searches (30 November 2026): OpenAlex and Semantic Scholar citations of arXiv:1102.2542 (3 works) and of
arXiv:1112.5632 (5 works, titles read); web and arXiv searches for hafnian / haffnian with van der Waerden,
Tverberg, perfect matching polytope, doubly stochastic, 29/243, minimum number of k-matchings in regular graphs.
No earlier proof of (1.4) for k ≥ 3 outside this repository, and no determination of μ_{3,3}, was found.

## Scope and what stays open

* μ_{k,n} for k above (n+30)/14, apart from the cases covered by PR #2912 and μ_{3,3}.
* μ_{n,n} for n ≥ 4 and the conjecture μ = lim (log μ_{n,n})/n > −∞.
* The constant 14 is an artifact of the estimates. No attempt was made to optimize it.
* Uniqueness of the minimizer of μ_{3,3} up to relabeling is not claimed.
* The other problems on the slides (upper matching conjecture, minimum size of a largest matching) are not
  addressed.
