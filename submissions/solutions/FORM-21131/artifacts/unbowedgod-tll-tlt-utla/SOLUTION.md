# FORM-21131: Questions 1, 2 and 3 of Huang (2017), Section 4

Claimed type: **reduction**. The catalog entry is a title only. The two problems of Day and Wong named in
the title are answered by the source itself. The source then lists five new open problems. This file
answers items 1, 2 and 3 completely, in Lean. Item 4 is open-ended and is not touched, and item 5 is not
claimed, so the list as a whole is not settled.

## Source and verbatim questions

Qianhong Huang, "Two open problems of Day and Wong on left thick subsets and left amenability",
J. Math. Anal. Appl. 452 (2017) 1291-1297, https://doi.org/10.1016/j.jmaa.2017.03.070 (open archive).
Section 4, "Some open problems" ("The following problems are open:"):

> 1. Is there an example to distinguish TLL and TLT subsets?
> 2. If S has property (α), is TLA equivalent as U-TLA?
> 3. If there exists nonzero μ ∈ M(S) such that s → δ_s*μ is continuous, is L_n(S) nontrivial?
> 4. In [11], Lau gives a complete characterizations of extremely left amenable subalgebras of bounded
>    functions on a discrete semigroup S using left thick subsets. Can we use TLL subsets to characterize
>    all topological left amenable subspaces of M(S)*?
> 5. Wong [18] shows that a Borel subset T is topological left lumpy if and only if 𝔐_T(S) := {M ∈ 𝔐(S) |
>    M_L(χ_T) = M(χ_T) = 1} contains a left ideal of 𝔐(S). If 𝔐_T(S) is minimal, is T a minimal TLL subset?

Question 1 is older: M. M. Day, "Left thick to left lumpy, a guided tour", Pacific J. Math. 101 (1982) 71-92,
Section 8: "Examples are still needed to show when (TLL) is not (TLT)". It is listed again as open in
Huang's PhD thesis (University of Alberta, 2019, https://doi.org/10.7939/r3-07rt-ev93), Chapter 5, item 1:
"Are the two definitions equivalent in general?"

## Answers (theorems `question1`, `question2`, `question3` in `Amenability.lean`)

1. **Yes, they can be distinguished.** There is a Hausdorff, second countable, locally compact, commutative
   topological monoid S, topologically left amenable (TLA), and a closed T ⊂ S that is TLL and not TLT.
2. **No.** There is a Hausdorff, second countable, locally compact, commutative, cancellative topological
   semigroup S with property (α) that is TLA and not U-TLA (in either form b1 or b2). Moreover L_n(S) = {0}.
3. **No.** There is a Hausdorff, second countable, locally compact, commutative topological monoid S with
   L_n(S) = {0} and a nonzero σ ∈ M(S) with s ↦ δ_s*σ norm continuous.

In all three examples the multiplication is jointly continuous, which is more than the separate continuity
of the paper's setting.

### Constructions

**Q1.** S = {(F, n) : F ⊂ ℕ, |F| ≤ n}, (F, n)(G, m) = (F ∪ G, n + m), a closed subset of 2^ℕ × ℕ.
T = {(F, n) : F ⊂ {0, …, n}}. *TLL*: every F is finite, so ν{F ⊂ {0..R}} → 1, and translating by (∅, R) puts
all those points in T. *Not TLT*: K = {(F, 1)} is compact. Given μ, take N with μ{n ≤ N} > 1/2. The point
s = ({N+2}, 1) ∈ K sends every (F, n) with n ≤ N outside T.

**Q2.** Let C = ∏ A_i in a compact group ∏ Q_i, with Q_i finite abelian, A_i − A_i = Q_i, and
|A_i ∪ 2A_i ∪ … ∪ iA_i| ≤ |Q_i|/8. Let S = {(n, x) : n ≥ 1, x ∈ nC} with coordinatewise addition.
*(α)*: for x near s in the same grade, x − s vanishes on a given finite set of coordinates. Since A_i − A_i = Q_i,
it is a difference of two points of any given basic open V ⊂ nC, so xV ∩ sV ≠ ∅. *TLA*: commutativity
(averages of ν, ν², …). *Not U-TLA*: if μ is 1/8-invariant under C, then its i-th marginal is 1/4-invariant under
C − C, hence under all of Q_i. Averaging over Q_i contradicts that, for i large, at least 7/8 of μ sits
over a set of density at most 1/8.

The finite sets A_i exist by an induction on the number of distinct differences (`pair_core`). Over ZMod p with
p > k, take pairs x_g = −λ(g)g and x_g + g, with one new coordinate for every function
λ : (old coordinates of g) → ZMod p. Any sum of at most k of them vanishes at some coordinate, so (1, …, 1) is
missed; a power of the group gives density 1/8 (`exists_diff_cover`).

**Q3.** S = {(0, 0)} ∪ ([0, ∞) × {1, 2}) with (x, a)(y, b) = (max(x, y), min(a+b, 2)), and
σ = δ_(0,1) − δ_(0,2). Then δ_s*σ = 0 for every s other than the isolated identity.
L_n(S) = {0}: for finite positive ρ, the mass of δ_(x,2)*ρ at (x, 2) is ρ{t : t₁ ≤ x}, while for y > x the measure
δ_(y,2)*ρ has no mass there, so continuity at (x, 2) forces ρ{t : t₁ ≤ x} = 0 for all x.

## Definition-by-definition correspondence

| Paper | Lean |
|---|---|
| S locally compact (Hausdorff) semitopological semigroup | `LocallyCompactSpace`, `T2Space`, `ContinuousMul` (stronger), also `SecondCountableTopology` |
| P(S), regular Borel probability measures | `PS S` (probability and `Regular`) |
| ν*μ, ∬f dν*μ = ∬f(st)dν(s)dμ(t) | `conv ν μ` = image of ν×μ under multiplication |
| total variation norm | `tvNorm σ` = `(σ.totalVariation univ).toReal`, `normDiff` |
| TLL: ∀ε ∀ν ∃μ, ν*μ(T) > 1−ε | `IsTLL` |
| TLT: ∀ε ∀K compact ∃μ ∀ν supported on K, ν*μ(T) > 1−ε | `IsTLT` (supported on K: ν(Kᶜ) = 0) |
| TLA: an (LSP) net exists (the paper's stated equivalent) | `IsTLA` (a net is a family along a proper filter) |
| U-TLA: an (LSU) net exists, b2 / b1 | `IsUTLA` / `IsUTLA₁`, with `isUTLA_of_b₁` |
| (α): (sV)V⁻¹ is a neighbourhood of s, V open | `PropAlpha`, V nonempty |
| L_n(S) = {μ : s ↦ δ_s*\|μ\| continuous} = {0} | `LnTrivial`: no nonzero finite positive ρ has s ↦ δ_s*ρ norm continuous (applies to ρ = \|μ\| for complex μ) |
| δ_s*σ for σ ∈ M(S) (Q3) | `transl s σ`, σ(s⁻¹·), real signed measures suffice for the example |

Reading of (α): the paper writes (sVV⁻¹), with the example c(a,b)(a,b)⁻¹ = c. The thesis writes (sO)O⁻¹, for O
with nonempty interior, and states that every foundation semigroup has this property. That is the reading used.
Because (sO)O⁻¹ grows with O, open V suffices.

Sanity lemmas: `isTLT_univ`, `not_isTLL_empty`, `isUTLA_of_zero`, `propAlpha_of_group`,
`not_lnTrivial_of_discrete`. The definitions are neither vacuous nor always false.

## Consistency with known theorems

* Day (1982), Theorem 5.6 and (7.5): TLL = TLT if some μ ∈ P(S) has norm continuous translates, or if S is U-TLA.
  By these theorems, the monoid of Q1 is not U-TLA and has no such μ.
* Huang's thesis, Chapter 5, item 3, asks whether (♦), which is (α), implies that L(S) = {μ : s ↦ δ_s*|μ| weakly
  continuous} is nontrivial. The thesis states (Section 4.1) that L(S) is nontrivial if and only if some
  μ ∈ P(S) has norm continuous translates. Given that statement (not checked here), the semigroup of Q2
  answers that question negatively as well.
* Q3 is a collapse phenomenon. If all left translations of S are injective Borel embeddings, then
  |δ_s*μ| = δ_s*|μ| and ‖|α| − |β|‖ ≤ ‖α − β‖, so the answer is "yes" there (remark, not formalized).

## Remark on item 5 (not claimed)

In the discrete semigroup (ℤ/3, ·) with T = {0, 1}, a mean with M(χ_T) = M_L(χ_T) = 1 must be δ_0, so 𝔐_T = {δ_0}
is a single point, while {0} ⊊ T is TLL. Read literally, the answer to item 5 is therefore "no", for the
uninteresting reason that T can be enlarged by a point no mean sees. We do not know the intended formulation
and claim nothing about it.

## Prior art and searches (2026-11-30)

* Read: Huang 2017 (full text); Huang's thesis 2019 (Sections 2.3 to 2.5, 4.1, 4.2 and Chapter 5); Day 1982 (the
  relevant passages of Sections 3 to 8); Wong, Pacific J. Math. 62 (1976) 295-303 and 83 (1979) 571-585 (searched
  for examples and open questions). Wong's Proc. AMS 86 (1982) paper could not be downloaded.
* Works citing Huang 2017: OpenAlex 0, Crossref 0, Semantic Scholar 1 (the author's thesis, which still lists Q1
  as open). The OpenAlex lists of works citing Day 1982, Day 1976, Wong 1979, Wong 1982 and Sleijpen 1981 were
  read by title; none names these questions.
* arXiv queries "topological lumpiness", "topological left lumpy", "uniformly topological left amenable": no
  hits. Web searches for TLL/TLT examples and for TLA versus U-TLA under (α): no answer found.
* Catalog: no other ID or submission in the working tree of `submissions/` mentions left thick, lumpy or
  left amenable. While this was being written, another contributor (Jakeybakeypants) opened a spec audit of this
  ID in PR #3142 (https://github.com/Okidoki9903/unsolved-science/pull/3142). It concerns the acceptance
  criteria (finite thickness tests in ℤ do not decide thickness). It is independent of this file: it treats
  none of the Section 4 questions, and the results here are proofs, not finite tests.
* The combinatorial input of Q2 is **not** new. Ruzsa, "More differences than multiple sums", arXiv:1601.04146,
  states that Haight (Mathematika 20 (1973) 109-118) proved the existence, for given k and l, of q and
  A ⊂ ℤ_q with A − A = ℤ_q and kA avoiding l consecutive residues, and used it to obtain B ⊂ ℝ with B − B = ℝ and
  kB of measure 0 for all k. Haight's paper was not read. The finite-group version used here is proved from
  scratch in Lean. What we believe to be new is its use for Question 2, and the examples for Questions 1 and 3.

## Scope and what stays open

Items 1, 2 and 3 are answered as stated. Item 4 is open. Whether TLL and TLT coincide under property (α), and
the equivalence in Q2 for semigroups with an identity, are not decided here: the semigroup of Q2 has no
identity, and adding an isolated identity destroys (α).
