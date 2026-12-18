# A counting lemma for circular words avoiding patterns

**Catalog problem:** ARXC-30036 — *Ten Conferences WORDS: Open Problems and Conjectures*
(Jean Néraud, arXiv:1705.04055v1), Conjecture 1.1.03.8 (J. D. Currie):

> If a pattern `p` is k-avoidable, then a k-letter circular word of length `|p|` avoiding `p` exists.

**Type of contribution: `reduction`.** This is a companion to pull request #2086 (same
problem), which proves the conjecture for every alphabet with at least three letters. This
contribution adds

1. a **general counting lemma** for the binary and other alphabets, and
2. the **machine-checked search machinery** (a decidable search for encounters, with
   soundness *and* completeness proofs) that turns "every binary word of length N meets the
   pattern" into a finite, kernel-checked computation.

It does **not** settle the binary case in general; see *What is not proved here*.

## 1. The counting lemma

A cyclic word of length `n` is a class of words under conjugation (`uv ~ vu`; Currie and
Johnson, arXiv:2005.06235, §2). A cyclic word *avoids* a pattern if every conjugate avoids it.

**Theorem (`counting_corollary`).** Let `p` be a pattern over `m` variables of length `n`, and
let `k` be an alphabet size. If

```
n * k ^ m < k ^ n,
```

then `p` has a `k`-letter cyclic word of length `n` that avoids it. **No avoidability hypothesis
is needed**: the conclusion holds for every pattern satisfying the inequality.

**Corollary (`binary_large`).** Every pattern over three variables of length `n ≥ 6` has a binary
cyclic word of length `n` avoiding it (`6 * 2 ^ 3 = 48 < 64 = 2 ^ 6`).

### Proof

Recall (proved in #2086, `not_good_iff`) that a conjugate of a word of length `|p|` meets `p`
only if it *is* the image of `p` under a letter-to-letter map: an image that is a factor of a
word of the same length must use that whole word, so every variable is sent to a single
letter.

* There are at most `k ^ m` letter-to-letter images of `p` (one per map from the variables of
  `p` to the `k` letters).
* The `k ^ n` words of length `n` split into orbits of size at most `n` under rotation
  (`orbit_card_le`), so there are at least `k ^ n / n` cyclic words.
* Hence, if `k ^ n / n > k ^ m`, some cyclic word is not the image of `p` under any
  letter-to-letter map, and none of its conjugates meets `p`.

In Lean this is `exists_good_of_count` (rotations, orbits, a canonical representative per
orbit, and the pigeonhole step), together with `count_bound` (`n * 2 ^ m < 2 ^ n` for
`n ≥ 6`, `m ≤ 3`).

## 2. Machine-checked search machinery

To settle small cases by computation one needs a *trustworthy* finite search. The file
provides one, with both directions proved:

* `search?` — a budgeted depth-first search for a non-erasing morphism whose image of `p` is a
  given word, together with `search?_sound` (a successful search yields a genuine non-erasing
  image) and `search?_complete` (with a sufficient budget, a genuine image is found).
  The budget `(len + 2) ^ |p|` is proved sufficient by `sum_candidates_le`.
* `enc?` / `anyImage?` — "does `w` contain a factor that is a non-erasing image of `p`?", with
  `enc?_iff` identifying it with the formal `Encounters` relation.
* `avoidSet p n` — the binary words of length `n` avoiding `p`, computed by extending the
  avoiding words one letter at a time, with `mem_avoidSet` (every member has length `n` and
  avoids `p`) and `mem_avoidSet_of` (every word of length `n` avoiding `p` is a member).

Consequently, a statement such as

```lean
theorem unavoids : ∀ p ∈ allPatterns 5, existsGoodL? p = true ∨ avoidSet p 16 = []
```

is a *finite* proposition that the Lean kernel checks by evaluation, and it means exactly
"every pattern of length at most five either has a good cyclic word or is unavoidable".

## What is *not* proved here

* **The binary case of Conjecture 1.1.03.8 is not settled.** The counting lemma covers patterns
  over at most three variables of length at least six; the remaining small patterns (length at
  most five, with up to five distinct variables) are settled by finite computation, but the
  exhaustive check over all 363 patterns of length ≤ 5 takes more than 25 minutes inside the
  Lean kernel and is therefore *not* included here. (Independent Python search indicates that
  every pattern of length ≤ 5 without a good cyclic word is unavoidable, i.e. that the
  conjecture does hold in those cases, but this is not machine-checked in this submission.)
* **No statement about avoidability of patterns is claimed** beyond the counting lemma.
* Conjecture 1.1.03.7 (arbitrarily long circular words) is not addressed.

## How to check

```
python tools/lean_check.py CircularWordsCounting.lean
```

Lean 4 (toolchain `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`): exit code 0, no unfinished
proofs and no custom postulates; the kernel check confirms that every declaration depends
only on `propext`, `Classical.choice` and `Quot.sound` (187 declarations).

## References

* J. Néraud, *Ten Conferences WORDS: Open Problems and Conjectures*, arXiv:1705.04055v1
  (Conjecture 1.1.03.8).
* J. D. Currie, *Pattern avoidance: themes and variations*, Theoret. Comput. Sci. 339 (2005) 7–18.
* J. D. Currie, D. S. Fitzpatrick, *Circular words avoiding patterns*, DLT 2002, LNCS 2450, 319–325.
* J. D. Currie, J. T. Johnson, *There are level ternary circular square-free words of length n
  for n ≠ 5, 7, 9, 10, 14, 17*, arXiv:2005.06235 (definitions of circular words and factors).
