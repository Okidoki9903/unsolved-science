# FORM-20547: Lean 4 formalization of the published answer: in pseudo BCK algebras, implicative pseudo-filters and Boolean filters coincide

**This is a formalization of a published result, not a new one.** All mathematical credit belongs
to Wang Wei (College of Sciences, Xi'an Shiyou University), the paper's author.

## Problem

Wang [W, p. 1682] attributes the problem to X. H. Zhang and H. J. Gong (2010 IEEE International
Conference on Granular Computing, 615-619). It is posed for pseudo BCK algebras and for bounded
pseudo BCK algebras, and asks: "is the notion of implicative pseudo-filter equivalent to the notion
of Boolean filter?"

Definitions, from [W, pp. 1680-1681]. Here `→` and `↪` are the algebra's two implications.

- **Pseudo BCK algebra** (Definition 2.4): `(A, ≥, →, ↪, 1)` such that for all `x, y, z`:
  - `(z → x) ↪ (y → x) ≥ y → z` and `(z ↪ x) → (y ↪ x) ≥ y ↪ z`;
  - `(y → x) ↪ x ≥ y` and `(y ↪ x) → x ≥ y`;
  - `x ≥ x` and `1 ≥ x`;
  - `x ≥ y` and `y ≥ x` imply `x = y`;
  - `x ≥ y` iff `y → x = 1` iff `y ↪ x = 1`.

  It is **bounded** if there is `0` with `0 → x = 1` or `0 ↪ x = 1`.
- **Pseudo-filter** (Definition 3.1): a nonempty `F ⊆ A` with
  - (F1) `x ∈ F, x ≤ y ⇒ y ∈ F`;
  - (F2) `x ∈ F` and (`x → y ∈ F` or `x ↪ y ∈ F`) `⇒ y ∈ F`.
- **Boolean filter** (Definition 3.3 (1)): a pseudo-filter in which `(x → y) ↪ x ∈ F` implies
  `x ∈ F`, and `(x ↪ y) → x ∈ F` implies `x ∈ F`.
- **Implicative pseudo-filter** (Definition 3.3 (2)): a pseudo-filter in which `(x → y) → x ∈ F`
  implies `x ∈ F`, and `(x ↪ y) ↪ x ∈ F` implies `x ∈ F`.
- **Fuzzy pseudo-filter** (Definition 3.5): a map `f : A → [0, 1]` each of whose level subsets
  `f_t = {x | f(x) ≥ t}`, `t ∈ [0, 1]`, is empty or a pseudo-filter.
- **Fuzzy implicative** (Definition 3.7 (1)): a fuzzy pseudo-filter with
  `f((x → y) → x) = f((x ↪ y) ↪ x) = f(x)`.
- **Fuzzy Boolean** (Definition 3.7 (2)): a fuzzy pseudo-filter with
  `f((x → y) ↪ x) = f((x ↪ y) → x) = f(x)`.

## Answer: yes (published)

[W] Wang Wei, *Solution to Open Problems on Fuzzy Filters in Logical algebras and Secure
Communication Encoding Scheme on Filters*, Filomat 32:5 (2018), 1679-1686,
https://doi.org/10.2298/FIL1805679W.

The answer is in Section 4:

- **Theorem 4.3** (p. 1682): every fuzzy implicative pseudo-filter is a fuzzy Boolean filter.
- **Theorem 4.4** (p. 1682): every fuzzy Boolean filter is a fuzzy implicative pseudo-filter.
- **Theorem 4.5** (p. 1683): in a pseudo BCK algebra, and in a bounded one, the two notions are
  equivalent.

All three rest on one step. For example, if `a = (x → y) ↪ x` and `u = a → x`, then
`(u → y) → u = 1`. So `u` is in every implicative filter, and then so is `x`, by (F2) applied to `a`
and `a → x`.

## What `WangPseudoBCKFilters.lean` proves (namespace `FORM20547`)

- **`PseudoBCK A`**: a class with exactly the nine axioms of Definition 2.4, written with `≥` as in
  the paper. The two implications are written `x ⇀ y` (the paper's `x → y`) and `x ⇝ y` (the paper's
  `x ↪ y`); the paper itself uses `⇀` and `⇝` for them in places. `IsBounded`, `IsPseudoFilter`,
  `IsBooleanFilter`, `IsImplicativeFilter`, `IsFuzzySubset`, `levelSet`, `IsFuzzyPseudoFilter`,
  `IsFuzzyImplicative` and `IsFuzzyBoolean` are the definitions above.
- **Derived from the axioms** (the paper cites these from Iorgulescu or uses them silently):
  - `le_trans_ax`: transitivity;
  - `arr_anti`, `arr'_anti`: Proposition 2.5 (1), first part;
  - `le_arr`, `le_arr'`: `x ≤ c → x` and `x ≤ c ↪ x`.
- **`key_4_3_a`, `key_4_3_b`, `key_4_4_a`, `key_4_4_b`**: the four identities the proofs of
  Theorems 4.3 and 4.4 establish. For instance, `key_4_3_a` is
  `((((x → y) ↪ x) → x) → y) → (((x → y) ↪ x) → x) = 1`.
- **`isPseudoFilter_iff`**: Theorem 3.2, `F` is a pseudo-filter iff `1 ∈ F` and (F2) holds.
- **`theorem_4_3`** and **`theorem_4_4`**: Theorems 4.3 and 4.4.
- **`theorem_4_5 A : ImplicativeIffBoolean A`**: for every pseudo BCK algebra `A` and every
  `F : Set A`, `IsImplicativeFilter F ↔ IsBooleanFilter F`. **`theorem_4_5_bounded`** states the
  bounded case separately.
- **`answer`**: Theorems 4.3-4.5 together, for every pseudo BCK algebra.
- **Sanity checks** (not from the paper), showing the statements are not vacuous:
  - `isFuzzyImplicative_const_one`: in every pseudo BCK algebra, the constant fuzzy subset `1` is a
    fuzzy implicative pseudo-filter.
  - `L3.sanity`: the three-element Łukasiewicz chain is a bounded pseudo BCK algebra. Its
    pseudo-filter `{1}` is neither implicative nor Boolean, and the whole algebra is both. Each part
    is checked directly, without using Theorem 4.5.

The main proofs use only rewriting with the axioms, `Set.nonempty_iff_ne_empty`, and basic order
lemmas on `ℝ`: `le_refl`, `le_trans`, `le_min`, `min_le_left`, `min_le_right`, `min_eq_left` and
`le_antisymm`. The sanity section also uses `decide` and `rfl` on a three-element type. The only axioms used are `propext`, `Classical.choice`
and `Quot.sound`.

## Not formalized

- The other results Section 3 cites from earlier papers: Proposition 3.6 (only its forward half is
  proved, as helper lemmas), Theorems 3.8, 3.9, 3.11, 3.13, Corollaries 3.10, 3.12, 3.14, and
  Theorems 4.1 and 4.2.
- Remark 4.6. It says a second open problem (from H. J. Gong and X. H. Zhang) can be solved with
  these results, but gives no statement or proof. A later paper by the same author treats it
  (Wang, Yang, Xu, Int. J. Comput. Intell. Syst. 12 (2019), Proposition 13).
- Section 5: congruences, a Chinese remainder theorem for filters of distributive lattices, and an
  encoding scheme with an informal security discussion. None of it is part of the open problem.

## Reading choices

1. **Definition 3.3 is read as two implications each.** Its wording, "if ... ∈ F and ... ∈ F, then
   x ∈ F", could also mean one implication with both memberships as hypotheses. Three things in the
   paper point to separate implications:
   - Definition 3.7 has separate equations.
   - Theorem 3.9 and Corollary 3.10 tie each crisp notion to its fuzzy one.
   - The proofs of Theorems 4.3 and 4.4 derive `x ∈ f_t` from one membership at a time.

   The joint-hypothesis reading is neither proved nor claimed here.
2. **Pseudo-filters are nonempty.** Definition 3.1 omits the word. Theorem 3.2 (`1 ∈ F`), the
   "either empty or" of Definition 3.5, and the same author's IJCIS 2019 restatement (its
   Definition 12) include it. It does not affect the answer: the empty set would be both kinds of
   filter, vacuously.
3. **(F2)** is read as: `x ∈ F` and (`x → y ∈ F` or `x ↪ y ∈ F`) imply `y ∈ F`.
4. **Notation.** The paper's `⇀` and `⇝` (Definitions 2.9 and 3.7) are its `→` and `↪`. Its own
   proofs restate Definition 3.7 with `→` and `↪`.
5. **"Fuzzy subset" and `f_t`** are not defined in the paper. The standard meanings are used: a
   real function with values in `[0, 1]`, and `f_t = {x | f(x) ≥ t}`. The proof of Theorem 4.3
   needs `≥` here.
6. **`≥` is a primitive relation**, as in Definition 2.4. Mathlib's `LE` gives only the notation,
   and transitivity is derived.
7. **Bounded algebras.** Boundedness is encoded literally. Theorem 4.5 for bounded algebras is a
   special case of the general theorem.

## Limits

- Checked with Lean 4.33.1 and Mathlib v4.33.1, not the site's 4.36.0.
- The problem's source (Zhang-Gong 2010) and the paper's reference [29] (Wang, Wan, Du, Xu 2015)
  were not read. The problem and the definitions are as Wang restates them.
- Catalogue entry FORM-20485 (Wang, Yang, Xu, IJCIS 2019) contains the same theorem for ordinary
  filters (its Theorem 12), with the same proof.
