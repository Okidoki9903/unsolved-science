# The first half of the Mennink–Preneel sum-capture conjecture is false

## Target

Andreeva, Mennink and Preneel, *Open problems in hash function security* (the source of FORM-20162),
Sect. 5, subsection "Sum-Capture Problem", asks to analyze further the conjecture on which Mennink and
Preneel's CRYPTO 2012 result relies. The survey states it informally. The exact statement is
Conjecture 5.3.2 of Mennink's thesis (KU Leuven, 2013):

> Let q ≤ 2^n, and let Z be a set of q elements taken uniformly at random from Z_2^n. Let β denote the
> maximum number of tuples (x1, x2, z) ∈ X1 × X2 × Z such that x1 ⊕ x2 = z, where X1, X2 are any two
> subsets of Z_2^n of size q. There exists a constant d1 such that Pr(β > d1 q log q) → 0 for n → ∞ and
> q < 2^{n/2}. Similarly, there exists a constant d2 such that Pr(β > d2 q^{3/2}) → 0 for n → ∞ and
> q < 2^{2n/3}.

The thesis leaves a full proof open. Steinberger (arXiv:1309.5582) proves the second half up to a
logarithmic factor and records that the first half (α ≤ 1/2) remains open.

## Result

The first half is false, deterministically. Let q(n) = 2^⌊(n−1)/2⌋ < 2^{n/2}. For every constant d and
all large n, **every** set Z of q(n) vectors has β > d·q·log2 q. So the probability equals 1 for a random
q-subset, and is at least 1/2 for q independent uniform draws (repeats counted once). The Lean file also
proves the analogous statement at Steinberger's endpoint α = 1/2 in Z_2^{2k}.

## Proof

It suffices to show: for constants C, m, all large k, and any 2^k vectors Z in a space of dimension
2k+m, some k-dimensional subspace W has |Z ∩ W| ≥ Ck. With X1 = X2 = W and q = 2^k, each z ∈ Z ∩ W is
captured 2^k times, so β ≥ C·q·log2 q.

1. *Popular difference.* If A ⊆ Q has |A| ≥ 2^{-b}|Q| and 0 ∉ A, some c ≠ 0 has at least
   |A|(|A|−1)/|Q| elements a ∈ A with a+c ∈ A. Their images in Q/⟨c⟩ have density at least 2^{-(2b+1)},
   avoid 0, and each image has both lifts in A.
2. *Cube lemma.* Iterating s times and then spanning g elements gives a subspace of dimension ≤ g+s
   containing ≥ 2^s·g elements of A, provided g·2^{2^s(b+1)+s} ≤ |Q|.
3. *Stage.* Let dim W = r. Either some space of dimension r+1 already contains 2^p ≥ Ck points of Z, or
   the image of Z in the quotient by W has at least 2^{k−p} elements, hence density ≥ 2^{-b} with
   b = m+p+1+(k−r). Applying the cube lemma in the quotient extends W by ≤ g+s dimensions and gains
   2^s·g points outside W.
4. *Scales.* Take k−r = 2^{N−i}u with u = ⌊k/2^{N+1}⌋ and s = i for i = 0, …, N−1. Each scale halves the
   number of unused dimensions while doubling the gain per dimension, so each scale gains about
   2^{N-1}u ≈ k/4 points. With N = 8(C+1) the total exceeds Ck for large k.

## Scope

- Only the first half is refuted, through its range up to 2^{n/2} with the bound linear in log q.
  Bounds of the form q·polylog(q), and the range q ≤ 2^{αn} for fixed α < 1/2, are not addressed.
- The second half (q^{3/2}) is not addressed.
- This does not attack the three-permutation compression functions of Mennink and Preneel. Their
  asymptotic theorem is stated at q = 2^{(n/2)(1−ε)}, which is outside the sequence used here.
- The survey lists several other open problems (for example 4-permutation double-length hashing and the
  JH-512 preimage bound). None is claimed here.
- The thesis's heuristic (Appendix B.4) bounds its bad events for q = 2^{(n/2)(1−ε)}; the refutation
  lives at q = Θ(2^{n/2}), where the conjecture is also asserted.
- Novelty was checked by literature search (November 2026): no earlier refutation was found. The CRYPTO
  2012 text itself was not read; the statement is taken from the thesis chapter and from Steinberger.

## Lean

`SumCapture.lean`: `dense_subspace`, `every_set`, `every_set_badQ`, `probSubset_eq_one`,
`probIID_ge_half`, `not_conjectureSubset`, `not_conjectureIID`, `steinberger_endpoint`.
Check with `python tools/lean_check.py <path>/SumCapture.lean`.
