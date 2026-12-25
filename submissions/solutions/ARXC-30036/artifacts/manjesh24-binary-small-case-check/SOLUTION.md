# Conjecture 1.1.03.8 for the binary alphabet: counting lemma plus an exhaustive small-case check

**Catalog problem:** ARXC-30036 — *Ten Conferences WORDS: Open Problems and Conjectures*
(Jean Néraud, arXiv:1705.04055v1), Conjecture 1.1.03.8 (J. D. Currie):

> If a pattern `p` is k-avoidable, then a k-letter circular word of length `|p|` avoiding `p` exists.

**Type of contribution: `reduction`.** Third part of a series on this problem:

| PR | Content |
|---|---|
| #2086 | The conjecture for **every alphabet with at least three letters** (greedy 3-colouring of the "step δ" graph). |
| #3900 | A **general counting lemma** (`n · k^m < k^n` ⇒ a good cyclic word exists for every pattern), and the machine-checked search machinery (budgeted decidable search, with soundness *and* completeness proofs). |
| this PR | The **binary alphabet for short patterns**, by exhaustive computation inside Lean: patterns of length ≤ 5 over three variables that admit no good binary cyclic word are all **unavoidable**. |

## What is proved here

**Theorem (`binary_small`).** Let `p` be a pattern over three variables of length at most five.
If `p` can be avoided — that is, `avoidSet p N` is non-empty for every `N`, where `avoidSet p N`
computes the binary words of length `N` that avoid `p` — then there is a binary cyclic word of
length `|p|` that avoids `p`.

Combined with the counting corollary of #3900 (`binary_large`: every pattern over three
variables of length `n ≥ 6` has a good binary cyclic word, with no avoidability assumption),
this settles Conjecture 1.1.03.8 **over the binary alphabet for every pattern with at most
three variables**.

### The finite check

Everything reduces to three kernel-checked computations over finite data:

* `check_small` — of the 363 patterns of length ≤ 5 over three variables, each either has a
  good binary cyclic word of that length or is one of the 63 *covering* patterns (those with no
  such word).
* `check_renaming_distinct`, `check_renaming_map`, `check_canon_in` — each covering pattern is
  carried to its canonical form by a bijection of the variables (the triple `a, b, c` sends
  `0 ↦ a`, `1 ↦ b`, `2 ↦ c`; the inverse is proved to be the inverse), so that the 63 patterns
  reduce to 11 canonical ones.
* `check_canonical_unavoidable` — each of the 11 canonical covering patterns is met by every
  binary word of the length recorded for it (the smallest such length: 1, 2, 3, 5, 9, 9, 11, 12
  or 12 depending on the pattern), i.e. it is unavoidable over the binary alphabet.

The reduction to 11 patterns is what makes the check feasible: without it the exhaustive
evaluation takes more than 25 minutes inside the Lean kernel, with it the file compiles in a few
minutes.

The renaming step is not a heuristic: `encounters_map_equiv` proves that renaming the variables
of a pattern does not change which words meet it (the images of `p` and of `p.map π` are the
same set, since a bijection of the variables permutes the morphisms), and `avoidSet_rename`
lifts this to the avoiding-word recursion, so the unavoidability of a canonical pattern is
inherited by all 63 of its renamings.

## Honest scope

* **The binary case of Conjecture 1.1.03.8 is not settled in general.** What is proved is the
  case of patterns with at most three variables. A pattern with four or five distinct variables
  of length ≤ 5 is not covered: the counting bound `n · 2^m < 2^n` fails there (`6 · 2^4 > 2^6`),
  and the exhaustive check above only covers patterns over three variables.
* **The small-case statement is given at the list level** (`p : List (Fin 3)`, a cyclic word
  `v : List Bool`). The function-level formulation of the same notions is in #2086
  (`Good p v` with `p : Fin n → Fin 3`, `v : Fin n → Bool`); the two agree because a word of
  length `n` and a function `Fin n → Bool` are the same data, and the correspondence
  `List.ofFn` is left unformalised here.
* The counting lemma of #3900 is stated at the function level, like #2086.
* Conjecture 1.1.03.7 (arbitrarily long circular words) is not addressed.

## How to check

```
python tools/lean_check.py CircularWordsBinarySmall.lean
```

Lean 4 (toolchain `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`): exit code 0, no unfinished
proofs and no custom postulates; the kernel check confirms that every declaration depends
only on `propext`, `Classical.choice` and `Quot.sound`.

## References

* J. Néraud, *Ten Conferences WORDS: Open Problems and Conjectures*, arXiv:1705.04055v1
  (Conjecture 1.1.03.8).
* J. D. Currie, *Pattern avoidance: themes and variations*, Theoret. Comput. Sci. 339 (2005) 7–18.
* J. D. Currie, D. S. Fitzpatrick, *Circular words avoiding patterns*, DLT 2002, LNCS 2450, 319–325.
* J. D. Currie, J. T. Johnson, *There are level ternary circular square-free words of length n
  for n ≠ 5, 7, 9, 10, 14, 17*, arXiv:2005.06235 (definitions of circular words and factors).
