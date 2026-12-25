# FORM-20350: the titled problem is a theorem, and its companion is answered by the tetracode

## What the entry points to

H. Li, *An open problem of k-Galois hulls and its application*, Discrete Math. 346 (2023) 113361. The full text is not
openly available. Its abstract says that it settles one of two problems posed by M. Cao (*MDS codes with Galois hulls
of arbitrary dimensions and the related entanglement-assisted quantum error correction*, arXiv:2002.12892). In Cao's
paper (q = p^e, [a,b]_l = Σ a_i b_i^{p^l}, Hull_l(C) = C ∩ C^{⊥_l}) these are

> **Question 1.** Can we construct MDS codes with a larger dimension k such that ⌊(p^l+n)/(p^l+1)⌋ < k ≤ ⌊n/2⌋ and
> determine the corresponding dimensions of their Galois hulls?
>
> **Question 2.** How to determine the relationship between Hull_l(C) and Hull_l(C^{⊥_l})? Further, is there an equality
> that represents the relationship between dim(Hull_l(C)) and dim(Hull_l(C^{⊥_l}))?

## Loophole 1: the problem in the title is not open

Question 2 was settled by the source itself, and independently by Y. Li and S. Zhu (arXiv:2207.02535, Corollary 8) and
by Verma et al. A proof of the known equality would pass for a solution of this entry. `GaloisHull.lean` proves it, for
every linear code over every finite field:

* dim Hull_l(C^{⊥_l}) = dim Hull_l(C) (`finrank_galoisHull_dual`);
* dim Hull_l(C) = dim Hull_{e−l}(C) (`finrank_galoisHull_symm`);
* x ∈ Hull_l(C^{⊥_l}) ⇔ x^{p^{2l}} ∈ Hull_{e−l}(C), coordinatewise (`galoisHull_dual_eq`). This answers the first half of
  Question 2 as well, for the codes and not only for their dimensions.

*Proof.* For a field automorphism σ put C^{⊥σ} = {x : Σ c_i σ(x_i) = 0 for c ∈ C} = σ^{-1}(C^⊥). Then (C^{⊥σ})^{⊥σ^{-1}} = C, so
Hull_{σ^{-1}}(C^{⊥σ}) = Hull_σ(C). The identity dim(C ∩ D^⊥) + dim D = dim(D ∩ C^⊥) + dim C with D = σ^{-1}(C) gives
dim Hull_σ(C) = dim Hull_{σ^{-1}}(C). Combine. ∎

## Loophole 2: the companion question is met by one classical code

Question 1 asks whether "we can construct MDS codes" with k in the stated range and known hull. One example answers it.
The ternary tetracode, spanned by (1,1,1,0) and (0,1,2,1) over any field with 3^e elements, has n = 4 and k = 2, is MDS,
satisfies ⌊(3^l+4)/(3^l+1)⌋ = 1 < 2 ≤ 4/2 for every l ≥ 1, and equals its own l-Galois hull
(`tetracode_answers_question_one`). More generally a code with a generator matrix over the fixed field of x ↦ x^{p^l} has
the same Euclidean and l-Galois hull. The question has also been answered in this existential form by Islam and Horlemann
(Gabidulin codes, arXiv:2211.05068, "Solution to Problem 3.1") and by Wan and Zhu (arXiv:2412.05011).

## Proposed fix

Mark Question 2 as settled. Replace the entry by the following machine-checkable version of Question 1. Let q = p^e,
1 ≤ l ≤ e−1, l ≠ e/2 and r = p^{gcd(l,e)}. For n > r + 1, ⌊(p^l+n)/(p^l+1)⌋ < k ≤ ⌊n/2⌋ and 0 ≤ h ≤ k, decide whether there is an
[n,k]_q MDS code with dim Hull_l = h. The condition n > r + 1 excludes codes extended from the fixed field. A submission is
(i) a generator matrix G for parameters outside Table 1 of arXiv:2412.05011, checked by the nonvanishing of all k × k minors
and by rank(G σ^l(G)^T) = k − h, or (ii) a proof of nonexistence, or (iii) a theorem for an infinite family.

## Status

No open problem is claimed as solved. Check:
`python tools/lean_check.py submissions/solutions/FORM-20350/artifacts/unbowedgod-spec-audit-galois-hulls-lean4/GaloisHull.lean`
(Lean 4.36.0, Mathlib v4.36.0; axioms propext, Classical.choice, Quot.sound only).
