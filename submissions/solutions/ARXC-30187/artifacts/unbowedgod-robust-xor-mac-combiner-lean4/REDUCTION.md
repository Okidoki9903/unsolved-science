# Reduction: XOR-type PQC+QKD combiners under a corrupted KMS ↔ robust one-time MACs, which exist

## Target

The source survey (Alotaibi, Fetais, Al-Kuwari, arXiv:2610.19039) lists eight groups of open problems.
This submission is a reduction for part of O3:

> Define corruption models for KMS and trusted-node compromise that fall between "QKD ideal" and "QKD
> fully broken", and relate per-key corruption to the compromise of a relay or KMS that serves many
> sessions; determine which combiners keep the PQC guarantee in that setting.

For XOR-type combiners the question reduces to one-shot forgery of a two-key MAC. Whether an
unconditional MAC of the needed kind exists is a precise open problem stated in the survey's main combiner reference [69]
(Hövelmanns, Planken, Schaffner, Verschoor, *QKD Oracles for Authenticated Key Exchange*,
arXiv:2509.12478), Sect. 3.1 and Sect. 6:

> We identified an open problem in Section 3.1 about the construction of robust one-time strong
> unforgeable MACs for the XtM KEM combiner. Future work could explore the existence of such a MAC, or
> it might be possible to fix the proof for the XtM combiner.

Bindel et al. (PQCrypto 2019) had claimed three unconditional instantiations. [69] shows all three fail,
which leaves only a computational one (HMAC) and concludes "so far, we lack the tools to enable an
information-theoretic security proof" for the XOR-then-MAC route.

## Answer

**1. The MAC exists, unconditionally.** Let `F` be a finite field, messages `m ∈ F^l`, keys
`k1, k2 ∈ F²`, with `l + 2 ≠ 0` in `F` (over `GF(2^n)`: `l` odd, so pad by one block if needed). Put
`(x, y) = k1 + k2` (an XOR over `GF(2^n)`) and

    τ = x·y + x^(l+3) + Σ m_i x^(i+2),   i = 0, …, l−1.

For every unbounded attacker in the robust game, with either key corrupted and `Q` adaptive
verification queries, the success probability is at most `(Q+1)(l+5)/|F|`. One tag element, two key
elements per party.

**2. Which combiners keep the guarantee.** Model: one component is honest and the attacker controls the
other completely. It picks the delivered share and MAC key afresh for every delivery, so the two
endpoints may receive different keys for the same identifier, as in QKD-LEAK and QKD-OVERRIDE of [69] or
a compromised KMS or relay. An endpoint that accepts outputs `K = share1 + share2`, which the attacker may
reveal if it belongs to another session. For any combiner whose tag hides `K`, let `p` be its best
one-shot forgery probability. Then some single-attempt attacker has real-or-random advantage
`(1 − 1/|S|)·p`, and every attacker with `Q` attempts has advantage at most `2Qp`.

**3. A combiner that qualifies.** `XtK`: XOR the shares, XOR the MAC keys, and apply the tag above to the
transcript *and the session key*. Its advantage is at most `2Q(l+r+5)/|F|` (transcript `F^l`, session key
`F^r`), whichever component is honest. If a compromised KMS serves `n` sessions and the attacker moves
adaptively among them with `M` moves in total, the joint advantage is at most `n·2M(l+r+5)/|F|`. If the
honest key is only `δ`-close to uniform given classical side information, add `2δ`.

**4. Combiners that fail with one attempt** (advantage `1 − 1/|S|`): plain XOR; XOR-then-MAC with
concatenated MACs, XOR-aggregated MACs, or Carter–Wegman under added keys (all already when equal
transcript and tag are excluded). If only the exact delivery is excluded, every tag that does not depend
on the session key fails.

## Proof idea

Corrupting one key and changing it later is the same as shifting the unknown sum `(x, y)` by a chosen
`(d, e)`. A forgery `(m', τ')` under the shifted key gives, after multiplying by `x` and eliminating
`y = (τ − P_m(x))/x`, a polynomial equation in `x` of degree at most `l+4`. Its coefficient at `x^(l+3)`
is `(l+2)·d`. If `d = 0` it equals `x·(P_m' − P_m + (τ − τ') + e·x)`, which vanishes only for the trivial
replay. So each tag value allows at most `l+4` values `x ≠ 0`, and the line `x = 0` adds a `1/|F|` term.
The product `x·y` is what the linear Carter–Wegman pad lacks: a pad entering additively can be shifted.
For the combiner, `y` masks the tag for every `x ≠ 0` and the tag is constant at `x = 0`, so the tag is
independent of `K`. An identical-until-bad argument gives part 3, and a hybrid over sessions, in which
the single-session attacker simulates all other sessions, gives the KMS statement.

## Scope and limits

- **Filed as a reduction, not a solution.** The existence question of [69] (with classical verification
  queries) is settled in full, but it is stated in [69], not in the survey. The survey's O3 is answered
  only for XOR-type combiners in the model above, and O1, O2, O4–O8 are not addressed.
- The honest component is idealized: a uniform key, or `δ`-close with classical side information. Replacing
  a real IND-CCA KEM by this is the usual game hop, which is not formalized. Quantum side information is
  not formalized.
- Verification and decapsulation queries are classical (`Q^cQ`). A quantum attacker whose state is
  independent of the honest key is then a randomized adaptive strategy, covered by `randomized_le`.
  That step is an argument in this note, not a Lean theorem. Superposition queries (`Q^qQ`) are not covered.
- The combiner attacks of part 4 need different deliveries to the two endpoints. In a pure KEM combiner,
  equal ciphertexts give equal keys, so they do **not** break XtM as a KEM combiner. They show that its MAC
  candidates fail the game its proof relies on, and that those combiners fail when a KMS can override keys.
- `tag_must_bind_key` uses a stronger notion than the CK+ model of [69], which treats sessions with equal
  transcripts as matching. It does not contradict their theorem.
- Full CK+ statements, ETSI 004/020 interfaces and relays that also see the PQC key are not modelled.
- The tag is a small variation on algebraic-manipulation-detection codes and key-manipulation-secure MACs
  (Cramer, Dodis, Fehr, Padró, Wichs, EUROCRYPT 2008), which ask for a forgery on a *different* message.
  What is needed here, and proved, also covers the same message under a shifted key.
- Novelty was checked by literature search in November 2026, and no earlier answer was found. The ePrint
  PDFs of 2025/1671 (possible later revisions), 2026/1231, 2026/036 and 2026/1754 could not be opened. The
  arXiv version 1 of [69] and the author-hosted full version of Bindel et al. were read.

## Lean

`RobustXtM.lean` (Lean 4.36.0, Mathlib v4.36.0): `tag_count`, `xtag_robust`, `exists_robust`,
`concat_broken`, `xorAggregate_broken`, `carterWegman_broken`, `adv_le`, `adv_of_forgery`, `xtk_secure`,
`plainXor_broken`, `concat_combiner_broken`, `xorAggregate_combiner_broken`,
`carterWegman_combiner_broken`, `tag_must_bind_key`, `advK_le`, `xtk_kms_secure`, `randomized_le`,
`xtk_imperfect_secure`. Check with `python tools/lean_check.py <path>/RobustXtM.lean`.

Independent numeric check: exhaustive search of the optimal one-shot forgery over `F_3, F_5, F_7, F_11,
F_13` with `l ≤ 2` stays below the bound in every admissible case (for example 62 of 169 keys for
`F_13, l = 1`, bound 78).
