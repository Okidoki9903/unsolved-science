# Replication of ARXC-30003 / noeloo6-greedy-extension-dimensions (merged PR #3101)

## Claim replicated

Merged **solution** `ARXC-30003/noeloo6-greedy-extension-dimensions` (NOELOO6,
PR #3101, merged 2026-12-01): for k proper preimage sets on a greedy Eulerian
extension trajectory (Szykuła's survey §2.8), every normalized dimension in
[ceil(log2(k+2))−1, k] occurs and no other; the logarithmic extreme is realized
along a globally shortest reset word using only rank-defect-one letters and
permutations, with O(log n) letters; a matching alphabet-order obstruction holds
at n = 2^b−1; a binary Eulerian construction attains the largest dimension.
No other PR replicates #3101 (checked: no duplicate in origin/main or open PRs).

## Leg 1 — verbatim re-run (author's check.py)

Byte copy of the merged `check.py` (`author_check.py`,
SHA-256 6c9ad53a…b88) run as-is:

```
2016 unit extensions across 63 Eulerian automata and 226 feasible dimension triples passed
```

## Leg 2 — independent verification (own code, from the statements)

`verify_arxc30003.py` was written only from README.md and CONSTRUCTION.md —
no author code used or imported. Rank is computed with a fraction-free Bareiss
elimination written here, deliberately different from the author's RREF routine.

- **C1 — dimension spectrum.** For n = 2..12, every k, every d_norm in
  [ceil(log2(k+2))−1, k]: the README's block-weight recipe (weights
  1, 2, …, 2^{d0−2}, rest; split blocks to d; prefix unions plus further unions
  with new weights) yields exactly k proper sets whose normalized dimension is
  exactly d_norm. **226 triples, all exact** — the count matches the author's
  226.
- **C2 — unit-growth chain.** For n = 2..64, the CONSTRUCTION.md binary-block
  chain (blocks 1, 2, …, 2^{b−1} + overflow; defect letters, companions,
  n-cycle): each step letter has rank exactly n−1; each preimage grows by
  exactly one state; indegrees are uniform over the alphabet (Eulerian);
  alphabet size ≤ 4b+3; the trajectory's normalized dimension is exactly
  ceil(log2(n+1))−1. **2016 unit extensions, matching the author's 2016.**
- **C3 — max dimension.** The two shift letters (i ↦ max(0,i−1),
  i ↦ min(n−1,i+1)) are Eulerian together; nested preimages of {0} have
  normalized dimension n−1; dropping the singleton gives n−2 on sizes 2..n−1
  (n = 2..12).
- **C4 — cube lemma (spot check).** A d-dimensional subspace of R^n meets the
  0-1 cube in at most 2^d points: 1,363 random subspaces (n = 2..8, brute-force
  cube counts), all within bound. Note: an early draft of my own Bareiss rank
  undercounted rank in 3/5000 random matrices (it skipped the update when the
  pivot-column entry was zero, but Bareiss requires the entry to still be scaled
  by the pivot); fixed, and the rank routine now agrees with a Fraction-based
  rank on 0/20000 random matrices.
- **C5 — alphabet necessity at n = 2^b−1.** For b = 2, 3: the increments out of
  sizes 2^r−1 have pairwise disjoint successor sets (individual blocks); no
  single alphabet letter performs two of them (preimages preserve inclusion);
  exactly b−1 distinct letters are used for those increments.

**ALL INDEPENDENT CHECKS PASS. Zero discrepancies.**

## Leg 3 — Lean

- The repo's own `lean-verify` **passed** on PR #3101 (run 46554210088, 2m12s).
- Local `tools/lean_check.py --static-only`: **[PASS]** — no `sorry`/`admit`/`axiom`
  in the file. A full local compile was attempted (900 s timeout) but did not
  finish under VM contention (Mathlib environment load); it is NOT claimed as
  complete. The Lean leg stands on the repo's own verification of the exact
  merged artifact, as in the LP24 replication (PR #3187).
- (The file's theorems are the incompatibility lemma, the alphabet bound, the
  defect accounting, and the cube-count bound — the proof skeleton behind C4/C5.)

## What is NOT replicated

The inequality bounds ("no other integer") are proof arguments; the
computational legs verify the constructive/existence content (every dimension
realized, the chain, the max) plus a brute-force spot check of the cube lemma
and a finite verification of the alphabet-necessity mechanism. The Lean leg
covers the formalized versions of the incompatibility, alphabet-bound, defect,
and cube-count lemmas.

## Files

- `verify_arxc30003.py` — independent checker (C1–C5)
- `author_check.py` — byte copy of the merged check.py (leg 1)
- `ExtensionRanks.lean` — byte copy of the merged Lean file (leg 3)
- `replication_results.json` — machine-readable results
