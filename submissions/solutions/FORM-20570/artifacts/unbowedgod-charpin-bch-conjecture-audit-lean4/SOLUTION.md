# Audit of FORM-20570: the BCH conjecture of Sect. 3.3 is already decided

Source: P. Charpin, *Open problems on cyclic codes* (Handbook of Coding Theory, 1998, Ch. 11; author version
HB-coding.pdf), Sect. 3.3:

> "Taking into account several numerical results, we conjecture that any BCH code of length 2^m − 1 and designed
> distance δ = 2^(m−2) − r, r = 3 or 5 has true minimum distance greater than δ."

## What Lean checks

`CharpinAudit.not_conjecture`: the statement is false at m = 10, r = 3, and remains false if one requires m ≥ m₀ for
any m₀ ≤ 10. `bch_1023_253`: the binary narrow-sense BCH code of length 1023 and designed distance 253 has minimum
distance exactly 253.

The reason is short. 1023 = 11 · 93 and 253 = 11 · 23. The length-93 BCH code of designed distance 23 is a [93, 23]
code with 93 words of weight 23. Repeating such a word 11 times gives a word of weight 253. The BCH bound gives the
other inequality.

## This is prior art

D. Augot, P. Charpin, N. Sendrier, *The minimum distance of some binary codes via the Newton's identities*
(EUROCODE '90, LNCS 514, 1991, pp. 65–73) states that this code has minimum distance 253. So the sentence quoted above
was already contradicted by the author's own earlier paper. No novelty is claimed.

Standard tables also give equality for small m. At m = 7 and r = 5, the [127, 50] code of designed distance 27 has
minimum distance 27.

The other conjecture of the same section (d ≤ δ + 4 for binary primitive BCH codes) is refuted by Zheng, Yang, Zhang,
Yan and Xiong, arXiv:2607.28741 (2026). They note that a length-8191 code with d − δ ≥ 8 is already in Kasami and
Tokura (1969).

## Not settled here

- r = 5 for m ≥ 8, and r = 3 for even m ≥ 12 (for odd m ≥ 7 and r = 3, 4-divisibility forces d > δ).
- "The case m = 12": whether some binary primitive BCH code of length 4095 has d > δ.

Exhaustive searches, not formalized, found no word of weight 251 or 252 invariant under x ↦ x⁴ in the m = 10, δ = 251
code (2^33 words), and no idempotent of weight 1021 or 1022 in the m = 12, δ = 1021 code (2^33 words). These are
partial negative data only.
