# FORM-20423: Lean 4 formalization of the published answer (PARTIAL)

**Scope: PARTIAL.** Fully formalized: Lemma 3.1 (p = 7: unique solution x = 1, z = 3), Lemma 3.2 (p = 13, 29, 37: no
solution), Remark 3.1 (p = 257, x = 0: none), and Lemma 3.3 restricted to **even x** (p = 257: 2^(2t) + 257 = z^2 iff
t = 7, z = 129) together with the two solutions (x, z) = (14, 129), (5, 17). **Not formalized:** that (5, 17) is the only
solution of 2^x + 257 = z^2 with *odd* x, i.e. the uniqueness half of Lemma 3.3. The paper's argument for that case
is unjustified (see `STATEMENT.md`); it needs a Ramanujan-Nagell type argument. This is a formalization of a
published result; no novelty is claimed.

## The problem and the answer
Chotchaisthit asked for all non-negative solutions of 2^x + p = z^2 for p = 7, 13, 29, 37, 257. N. Burshtein, Ann. Pure
Appl. Math. 16(1) (2018) 31-35 (doi 10.22457/apam.v16n1a4), answers: p = 7: only 2 + 7 = 3^2; p = 13, 29, 37: none;
p = 257: exactly 2^14 + 257 = 129^2 and 2^5 + 257 = 17^2. Credit to Burshtein (and to Chotchaisthit for the question).

## What `Form20423.lean` proves (`import Mathlib` only, no `sorry`; `#print axioms` on `seven`, `thirteen`,
`twentynine`, `thirtyseven`, `even_case` gave `propext`, `Classical.choice`, `Quot.sound`; 9 lemmas/theorems, 0 examples)
- `seven (x z : ℕ) : 2 ^ x + 7 = z ^ 2 ↔ x = 1 ∧ z = 3` (all x ≥ 0).
- `thirteen`, `twentynine`, `thirtyseven`: `2 ^ x + p ≠ z ^ 2` for all `x z : ℕ`.
- `even_case (t z : ℕ) : 2 ^ (2 * t) + 257 = z ^ 2 ↔ t = 7 ∧ z = 129`.
- `two_solutions_257 : 2 ^ 14 + 257 = 129 ^ 2 ∧ 2 ^ 5 + 257 = 17 ^ 2` (the hypotheses are satisfiable: both solutions exist).
- `x_zero`: no solution for p = 257 with x = 0. Helpers `sq_mod_eight`, `two_pow_mod_eight`.

## Differences from the paper
Proofs differ: for p = 7, 13, 29, 37 the Lean proofs use squares mod 8 (x ≥ 3) plus a direct check of x ≤ 2 (the paper uses
case analysis on z mod 4); the even case uses (z − 2^t)(z + 2^t) = 257 with 257 prime. All variables range over ℕ
(non-negative integers, z ≥ 0; solutions with negative z are the same up to sign).

## Limits
Compiled with Lean 4.33.1 / Mathlib (not 4.36); `omega`, `nlinarith` and `interval_cases` are used.
