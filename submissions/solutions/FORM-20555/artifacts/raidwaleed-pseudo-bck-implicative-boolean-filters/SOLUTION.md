# FORM-20555: Lean 4 formalization of the published answers on implicative pseudo-filters and Boolean filters of pseudo-BCK algebras

**This is a formalization of published results, not new results.** The answers are due to
Wang Wei, Wan Hui, Du Kai and Xu Yang [WWDX]. The Lean proofs are not theirs: see "Proof route"
below.

## Problems

We state the problems as [WWDX] restates them (Introduction, p. 2388). Their sources were not
read: [22] Zhang-Gong, IEEE GrC 2010, and [8] Gong-Zhang, J. Ningbo Univ. 2011.

- **Problem 1** [22]: in pseudo-BCK algebras, or in bounded ones, do implicative pseudo-filters and
  Boolean filters coincide? In the paper's words: "Is the notion of implicative pseudo-filter
  equivalent to the notion of Boolean filter?"
- **Problem 2** [8]: prove or disprove that a pseudo-BCK algebra is an implicative BCK-algebra if
  and only if every pseudo-filter of it is an implicative pseudo-filter (or a Boolean filter).

Definitions, from [WWDX] pp. 2388-2390:

- A **pseudo-BCK algebra** `(A, ≥, ⇀, ⇝, 1)` (Def. 2.3) satisfies, for all x, y, z:
  - (1) `(z⇀x)⇝(y⇀x) ≥ y⇀z` and `(z⇝x)⇀(y⇝x) ≥ y⇝z`;
  - (2) `(y⇀x)⇝x ≥ y` and `(y⇝x)⇀x ≥ y`;
  - (3) `x ≥ x`;
  - (4) `1 ≥ x`;
  - (5) antisymmetry;
  - (6) `x ≥ y ⇔ y⇀x = 1 ⇔ y⇝x = 1`.
- **Bounded** (Def. 2.5): there is a least element 0.
- **(pP)** (Def. 2.7): `min{z | x ≤ y⇀z} = min{z | y ≤ x⇝z}` exists for all x, y.
- A **pseudo-filter** F (Def. 3.1) is nonempty, with
  - (F1) `x ∈ F`, `x ≤ y` imply `y ∈ F`;
  - (F2) `x ∈ F` and (`x⇀y ∈ F` or `x⇝y ∈ F`) imply `y ∈ F`.
- F is **implicative** (Def. 3.5) if `(x⇀y)⇀x ∈ F` implies `x ∈ F`, and `(x⇝y)⇝x ∈ F` implies
  `x ∈ F`.
- F is **Boolean** (Def. 3.6) if `(x⇀y)⇝x ∈ F` implies `x ∈ F`, and `(x⇝y)⇀x ∈ F` implies `x ∈ F`.
- An **implicative BCK-algebra** is a BCK-algebra `(A, ⇀, 1)` (Def. 2.2) with `(x⇀y)⇀x = x`
  (Def. 2.12).

## Answer (published)

[WWDX] Wang Wei, Wan Hui, Du Kai and Xu Yang, *On open problems based on fuzzy filters of pseudo
BCK-algebras*, Journal of Intelligent & Fuzzy Systems 29(6) (2015) 2387-2395,
https://doi.org/10.3233/IFS-151938. Open access (CC BY-NC 4.0).

The abstract says both problems are solved in part. The answers are on p. 2394:

- **Theorem 4.6** (Problem 1). In a bounded pseudo-BCK algebra, every implicative pseudo-filter is
  a Boolean filter. In a pseudo-BCK algebra (pP), every Boolean filter is an implicative
  pseudo-filter.
- **Theorem 4.10, Corollary 4.11 and Theorem 4.12** (Problem 2). A pseudo-BCK algebra (pP) is an
  implicative BCK-algebra if and only if every pseudo-filter of it is a Boolean filter. The
  pseudo-filters are then also implicative pseudo-filters.

## What `PseudoBCKFilters.lean` proves (namespace `FORM20555`)

**Headline theorems, stated as published, with the paper's hypotheses:**

- `theorem_4_6`: Theorem 4.6, both parts.
- `theorem_4_10`: Theorem 4.10.
- `corollary_4_11`: Corollary 4.11.
- `theorem_4_12`: Theorem 4.12. Here A is an implicative BCK-algebra if and only if every
  pseudo-filter is both Boolean and implicative.
- `problem_2_answer`: for (pP) algebras, the conjunction of four equivalences.
  - Implicative BCK ⇔ every pseudo-filter is Boolean.
  - Implicative BCK ⇔ every pseudo-filter is implicative.
  - 1-type ⇔ implicative BCK (Theorem 2.14).
  - 2-type ⇔ implicative BCK (Theorem 2.16).

  The last two cover the abstract's wording of Problem 2, "implicative pseudo-BCK algebra".

**Supporting lemmas, which state more than the paper does** (namespace `FORM20555.PseudoBCK`):

- `isImplicativePseudoFilter_iff_isBooleanFilter`: in every pseudo-BCK algebra, the implicative
  pseudo-filters are exactly the Boolean filters.
- `isImplicativeBCK_iff_forall_isBooleanFilter` and
  `isImplicativeBCK_iff_forall_isImplicativePseudoFilter`: Problem 2's equivalences, for every
  pseudo-BCK algebra.
- `isOneTypeImplicative_iff` and `isTwoTypeImplicative_iff`: Theorems 2.14 and 2.16, which the
  paper cites from [22]. They are proved here, not assumed.
- `isBCKAlgebra_of_eq`: if `⇀ = ⇝`, then `(A, ⇀, 1)` satisfies Def. 2.2.

**Sanity model.** `exAlg` is a 5-element pseudo-BCK algebra, with tables found by computer search
(`src/psbck_search*.py.txt`). Lean checks the following by `decide`:

- `exAlg_isBounded` and `exAlg_hasPP`: it is bounded and satisfies (pP);
- `exAlg_harp_ne_squig`: `0⇀2 = 1` but `0⇝2 = 2`;
- `exAlg_not_isImplicativeBCK`: it is not a BCK-algebra.

So the encoded axioms do not force the two arrows to coincide.

**Axioms.** Every listed theorem depends on at most `propext` and `Quot.sound`; several depend on
none (`src/axcheck_final.out`).

## Proof route (not the paper's)

The paper argues through fuzzy filters. For the (pP) half of Theorem 4.6 it relies on Cor. 4.2,
which says that in (pP) algebras fuzzy Boolean filters are fuzzy normal filters. The paper states
Cor. 4.2 without proof. The Lean file argues directly.

For a pseudo-filter F, let `condH F` say: `t⇀y ≤ t` implies `t ∈ F`.

- Implicative (1) implies `condH F`, because `(t⇀y)⇀t = 1 ∈ F`. Boolean (1) implies it too, because
  `(t⇀y)⇝t = 1 ∈ F`.
- Conversely, assume `condH F` and `s = (x⇀y)⇀x ∈ F`. Put `t = s⇝x`. Axiom (2) and monotonicity
  give `t⇀y ≤ x⇀y ≤ t`, so `t ∈ F`, and (F2) gives `x ∈ F`. Boolean (1) follows the same way, with
  `t = s⇀x`.
- `condS` handles the conditions (2) with the arrows swapped.
- For Problem 2, apply this to `F = {1}`. It gives `(x⇀y)⇀x = x`, and then `x ≤ (x⇀y)⇀y`, that is
  `x⇀y ≤ x⇝y`. By symmetry `⇀ = ⇝`.

**Neither boundedness nor (pP) is used.** In the headline theorems those hypotheses are present
but unused: they are bound as `_` or `_hpP`. So the file also proves the general statements listed
above. They go beyond what [WWDX] states, since the paper says the problems are only partly solved.
They are a by-product of the Lean proof. We do not claim they are new. The general form of
Theorem 4.6 (implicative pseudo-filters and Boolean filters coincide in every pseudo-BCK algebra)
was later published by Wang Wei, Filomat 32:5 (2018) 1679-1686, Theorem 4.5
(doi:10.2298/FIL1805679W). We have not checked whether the general forms of Theorems 4.10-4.12
appear in the later literature.

## Not formalized

- The fuzzy notions and results: Def. 3.11 onwards, Thms 3.12-3.38, 4.1 and 4.5, Cor. 4.2-4.4.
  They are the paper's route, not its answer.
- The cited Theorems 3.7, 3.8 and 4.7-4.9.
- Prop. 2.6 and Thm 2.8, beyond the order lemmas the proofs need.
- The operation `⊙`. Only the (pP) existence condition appears, as a hypothesis.

## Reading choices

1. Def. 2.3 (1) is printed with an unbalanced parenthesis, `(z⇀x)⇝(y⇀x)) ≥ y⇀z`. We read it as the
   Georgescu-Iorgulescu axiom `(z⇀x)⇝(y⇀x) ≥ y⇀z`. Def. 2.2 (1) is read the same way.
2. `≥` is a primitive relation (field `ge`), as in Def. 2.3, and `le x y` means `ge y x`. The
   arrows `⇀` and `⇝` are the fields `harp` and `squig`.
3. (F2) is read as: `x ∈ F` and (`x⇀y ∈ F` or `x⇝y ∈ F`) imply `y ∈ F`.
4. Bounded is read as: there is a unique z such that, for every x, `z⇀x = 1` or `z⇝x = 1`. By (6)
   this is the same as "z is the least element", whichever way the "or" is read.
5. (pP) is read as: there is an element that is the least element of both sets.
6. "A is an implicative BCK-algebra" is read as three conditions together: `⇀ = ⇝`, `(A, ⇀, 1)`
   satisfies Def. 2.2, and `(x⇀y)⇀x = x`. The paper's proof of Thm 4.10 uses the identification
   via `⇀ = ⇝`. The abstract's "implicative pseudo-BCK algebra" is covered by 1-type and 2-type.
7. In Thm 4.12, "(meanwhile they are implicative pseudo-filters)" is read as: every pseudo-filter
   is then also implicative.

## Limits

- Checked with Lean 4.33.1 and Mathlib v4.33.1, not the site's 4.36.0.
- The proofs use only basic tactics (`intro`, `apply`, `exact`, `refine`, `have`, `show`, `rw`,
  `rcases`, `rintro`, `obtain`, `constructor`, `unfold`) and `decide` on `Fin 5`. They use no `simp`.
- Besides core logic (`Eq`, `Iff`, `Or`), the library names used are `Set`, `Set.Nonempty`,
  `ExistsUnique.intro`, `Fin`, `DecidableRel`, `inferInstanceAs` and the `![...]` notation.
  `Set.mem_setOf_eq` is deprecated in v4.33.1, so set membership is unfolded by definition instead.
- We read the paper in full as HTML. The statements used were checked against the PDF (pp. 2387-2390
  and 2393-2394). The PDF is not stored in this package.
