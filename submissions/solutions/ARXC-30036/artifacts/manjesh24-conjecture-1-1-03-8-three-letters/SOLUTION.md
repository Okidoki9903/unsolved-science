# Conjecture 1.1.03.8 (Currie, WORDS 2003) over alphabets with at least three letters

**Catalog problem:** ARXC-30036 — *Ten Conferences WORDS: Open Problems and Conjectures*
(Jean Néraud, arXiv:1705.04055v1), Conjecture 1.1.03.8 (J. D. Currie):

> If a pattern `p` is `k`-avoidable, then a `k`-letter circular word of length `|p|` avoiding `p` exists.

**Type of contribution: `reduction`.** This note proves the conjecture, in Lean 4, for every
alphabet with at least three letters, for every pattern. The open part of the conjecture is
thereby reduced to the binary alphabet (`k = 2`). The binary case is **not** proved here.

## Definitions used

* A *pattern* is a word over a set of variables (no constant letters).
* A word `w` *encounters* `p` if some non-erasing image of `p` is a factor of `w`; otherwise `w`
  *avoids* `p`.
* A *circular word* is a class of words under conjugation (`uv ~ vu`; see Currie & Johnson,
  arXiv:2005.06235, §2). It avoids `p` if every conjugate avoids `p`. A circular word of length
  `n` is represented here by a function `v : Fin n → A`; its conjugates are the words
  `fun t => v (r + t)` for `r : Fin n`, with indices modulo `n`.
* `p` is *k-avoidable* if some infinite word over `k` letters avoids `p` (no finite factor
  encounters `p`).

## What is proved (file `CircularWordsThreeLetters.lean`)

```lean
theorem conjecture_k_avoidable {n k : ℕ} (hk : 3 ≤ k) (p : Fin n → σ)
    (hav : ∃ w : ℕ → Fin k, AvoidsInf p w) : ∃ v : Fin n → Fin k, Good p v
```

`Good p v` means: no conjugate of `v` encounters `p`. This is exactly Conjecture 1.1.03.8 for
`k ≥ 3`.

A stronger statement is proved along the way:

```lean
theorem exists_good_of_repeat {n k : ℕ} (p : Fin n → σ)
    (hp : ∃ a b : Fin n, a ≠ b ∧ p a = p b) (hk : 3 ≤ k) : ∃ v : Fin n → Fin k, Good p v
```

For `k ≥ 3` a good circular word exists for *every* pattern in which some variable occurs
twice, whether or not the pattern is avoidable. Avoidability is used only to discard patterns
whose variables are pairwise distinct: those are unavoidable, since any word of length `|p|`
is their image under a letter-to-letter map (`encounters_of_injective`).

## Proof

**Step 1 (`not_good_iff`).** For `|v| = |p| = n`:

    ¬ Good p v  ↔  ∃ r : Fin n, ∃ g : σ → A, ∀ t, v (r + t) = g (p t).

(⇒) If a conjugate `fun t => v (r + t)` encounters `p`, there is a non-erasing `h` with
`image h p` a factor of that conjugate. The image has length `Σ_{x ∈ p} |h x| ≥ n` and the
conjugate has length `n`, so the image is the whole conjugate and `|h x| = 1` for every
`x` occurring in `p`: the conjugate is the image of `p` under a letter-to-letter map.
(⇐) Such an image is itself a non-erasing image, so the conjugate encounters `p`.

**Step 2 (`col_ne`).** For `0 < δ < n` there is a 3-colouring `col n δ : ℕ → Fin 3` of the
positions with `col t ≠ col (t + δ)` for all `t < n`. Construction: colour the positions in
increasing order, always taking the least colour not used by an already-coloured neighbour
(a position has at most two neighbours, `t ± δ`, so a colour is always free).

**Step 3 (`exists_good_of_repeat`).** Pick `a ≠ b` with `p a = p b` and let `δ` be the cyclic
distance from `a` to `b`. Put `v t := col t`. If a conjugate encountered `p`, Step 1 would
give a letter-to-letter map `g` with `v (r + a) = g (p a) = g (p b) = v (r + b)` for some `r`;
but `r + b` is `δ` steps after `r + a`, so these two letters differ by Step 2 — a contradiction.

## How to check

```
python tools/lean_check.py CircularWordsThreeLetters.lean
```

Lean 4 (toolchain `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`): exit code 0, no unfinished
proofs and no custom postulates; the kernel check confirms that every declaration depends
only on `propext`, `Classical.choice` and `Quot.sound` (67 declarations).

## What is *not* proved here

* **The binary case `k = 2`.** Step 2 needs three colours. With two colours the "step `δ`"
  constraint graph (a union of cycles) is 2-colourable only when each cycle has even length,
  so this argument stops working; the conjecture over the binary alphabet remains open as far
  as this note is concerned.
* **Patterns with constant letters.** The file treats every symbol of the pattern as a variable.
* Conjecture 1.1.03.7 (arbitrarily long circular words) is not addressed.

## Unverified remarks on the binary case (not part of the proved result)

These observations came from small exhaustive searches during this work; they are **not**
machine-checked and should be read as hints only.

* By Step 1, for `|v| = |p|` the question is whether some cyclic word of length `|p|` is not, up
  to rotation, an image of `p` under a letter-to-letter map. If `m` is the number of variables
  of `p`, there are at most `2^m` such images and at least `2^{|p|}/|p|` binary cyclic words, so
  for `|p| · 2^m < 2^{|p|}` a good circular word exists with no assumption at all. For `m ≤ 3`
  this covers `|p| ≥ 6`.
* Over the binary alphabet, exhaustive searches (all patterns of length 5; the two-repeat
  patterns of length 7) found that every pattern with no good circular word is itself
  unavoidable: only finitely many binary words avoid it. This is what the conjecture predicts.
  Larger lengths were only sampled.

## References

* J. Néraud, *Ten Conferences WORDS: Open Problems and Conjectures*, arXiv:1705.04055v1
  (Conjecture 1.1.03.8).
* J. D. Currie, *Pattern avoidance: themes and variations*, Theoret. Comput. Sci. 339 (2005) 7–18.
* J. D. Currie, D. S. Fitzpatrick, *Circular words avoiding patterns*, DLT 2002, LNCS 2450, 319–325.
* J. D. Currie, J. T. Johnson, *There are level ternary circular square-free words of length n
  for n ≠ 5, 7, 9, 10, 14, 17*, arXiv:2005.06235 (definition of circular words and their factors).
