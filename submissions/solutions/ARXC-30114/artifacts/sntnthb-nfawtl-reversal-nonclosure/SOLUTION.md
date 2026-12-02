# Resolution of ARXC-30114: $`\mathcal{L}(\mathrm{NFA}_{\mathrm{wtl}})`$ Is Not Closed under Reversal

## Problem Statement

Returning nondeterministic finite automata with translucent input letters ($`\mathrm{NFA}_{\mathrm{wtl}}`$) were introduced by Nagy and Otto (2011, 2012). For a state $`q \in Q`$, letters in $`\tau(q) \subseteq \Sigma`$ are invisible (*translucent*), so in each step the automaton reads and deletes the leftmost visible letter $`a \notin \tau(q)`$ (jumping across any prefix in $`\tau(q)^*`$) and returns its head to the left end of the remaining tape.

In Table 1 ("A summary of closure properties for the language families...") of Kutrib, Malcher, and Wendlandt (*On some Open Problems for Finite Automata with Translucent Input Letters*, NCMA 2026, EPTCS 446, arXiv:2606.26683v1, tracked as `ARXC-30114`), all closure questions for returning/non-returning $`\mathrm{DFA}_{\mathrm{wtl}}`$ and $`\mathrm{NFA}_{\mathrm{wtl}}`$ were settled **except one remaining open question** (`?`), originally raised in Nagy and Otto (2012, J. Comput. Syst. Sci. 78(3), pp. 780-806) and surveyed in Otto (2023):

> **Open Problem:** Is the language family $`\mathcal{L}(\mathrm{NFA}_{\mathrm{wtl}})`$ closed under reversal?

*(Note: A previous specification audit on `ARXC-30114` focused on the non-returning and inverse-homomorphism results resolved in arXiv:2606.26683v1; Section 3 and Table 1 of arXiv:2606.26683v1 explicitly leave the reversal closure of returning $`\mathcal{L}(\mathrm{NFA}_{\mathrm{wtl}})`$ open.)*

## Answer

**No.** The family $`\mathcal{L}(\mathrm{NFA}_{\mathrm{wtl}})`$ is **not closed under reversal**.

In fact, we establish a strictly stronger separation: there exists a 6-state, 6-symbol deterministic non-repetitive returning automaton $`M_{\mathrm{witness}} \in \mathrm{DFA}_{\mathrm{wtl}} \subseteq \mathrm{NFA}_{\mathrm{wtl}}`$ whose reversed language $`L(M_{\mathrm{witness}})^R`$ is not accepted by any $`\mathrm{NFA}_{\mathrm{wtl}}`$ — and not even by any repetitive returning $`\mathrm{RNFA}_{\mathrm{wtl}}`$ (allowing arbitrary endmarker state transitions $`\delta(q, \triangleleft) \subseteq Q`$ and non-empty-tape acceptance whenever the remaining tape is translucent).

## Witness Automaton $`M_{\mathrm{witness}}`$

Let $`\Sigma = \{0, 1, \bar{0}, \bar{1}, c, \#\}`$ and $`Q = \{q_0, q_1, q_{10}, q_{11}, q_2, q_f\}`$, with non-repetitive endmarker rule ($`\delta(q, \triangleleft) = \emptyset`$ for $`q \neq q_f`$, and $`\delta(q_f, \triangleleft) = \mathrm{accept}`$) and:

| State $`q`$ | Translucent letters $`\tau(q)`$ | Transitions $`\delta(q, a)`$ on visible letters |
|---|---|---|
| $`q_0`$ | $`\{\bar{0}, \bar{1}\}`$ | $`\delta(q_0, 0) = q_1`$ |
| $`q_1`$ | $`\{\bar{0}, \bar{1}, c\}`$ | $`\delta(q_1, 0) = q_{10}`$, $`\delta(q_1, 1) = q_{11}`$, $`\delta(q_1, \#) = q_2`$ |
| $`q_{10}`$ | $`\{0, 1\}`$ | $`\delta(q_{10}, \bar{0}) = q_1`$ |
| $`q_{11}`$ | $`\{0, 1\}`$ | $`\delta(q_{11}, \bar{1}) = q_1`$ |
| $`q_2`$ | $`\emptyset`$ | $`\delta(q_2, c) = q_f`$ |
| $`q_f`$ | $`\emptyset`$ | $`\delta(q_f, \triangleleft) = \mathrm{accept}`$ |

For any bitstring $`s \in \{0, 1\}^*`$, let $`\bar{s} \in \{\bar{0}, \bar{1}\}^*`$ denote its barred copy ($`0 \mapsto \bar{0}`$, $`1 \mapsto \bar{1}`$). Let:

- $`z_{\mathrm{good}}(s) = \# \cdot s^R \cdot c \cdot 0 \cdot \bar{s}^R`$,
- $`z_{\mathrm{bad}}(s) = \# \cdot s^R \cdot 0 \cdot c \cdot \bar{s}^R`$,
- $`z_{\mathrm{mix}}(s, s') = \# \cdot s^R \cdot c \cdot 0 \cdot (\bar{s}')^R`$.

Direct simulation and two structural invariants of $`M_{\mathrm{witness}}`$ yield:

1. **Acceptance of $`z_{\mathrm{good}}(s)`$ (`zGood_mem`):** On $`z_{\mathrm{good}}(s)^R = \bar{s} \cdot 0 \cdot c \cdot s \cdot \#`$, state $`q_0`$ skips $`\bar{s}`$ and consumes the separator $`0`$, entering $`q_1`$. In $`q_1`$, since $`\tau(q_1) = \{\bar{0}, \bar{1}, c\}`$, the machine repeatedly reads the leftmost symbol of $`s`$, records it in $`\{q_{10}, q_{11}\}`$, and immediately consumes the matching leftmost barred symbol of $`\bar{s}`$ (returning to $`q_1`$), until `#` is read into $`q_2`$, followed by `c` into $`q_f`$, accepting on empty tape. Thus $`z_{\mathrm{good}}(s) \in L(M_{\mathrm{witness}})^R`$ for every $`s \in \{0, 1\}^*`$.
2. **Rejection of $`z_{\mathrm{bad}}(s)`$ (`zBad_not_mem`):** On $`z_{\mathrm{bad}}(s)^R = \bar{s} \cdot c \cdot 0 \cdot s \cdot \#`$, $`q_0`$ hits $`c`$ first (since $`c \notin \tau(q_0)`$) and stalls immediately.
3. **No bar after $`c`$ (`noBarAfterC_stepN` / `zPrime_not_mem`):** Every accepting run of $`M_{\mathrm{witness}}`$ satisfies the invariant that neither $`\bar{0}`$ nor $`\bar{1}`$ ever occurs strictly to the right of $`c`$. In reversed words, any word of the form $`\# \cdot s^R \cdot \bar{x} \cdot c \cdot 0 \cdot \mathrm{rest}`$ with $`\bar{x} \in \{\bar{0}, \bar{1}\}`$ is rejected.
4. **Bit-bar equality (`stateProjInv_stepN` / `zMix_not_mem`):** Projecting the $`\{0, 1\}`$ symbols and $`\{\bar{0}, \bar{1}\}`$ symbols across every transition of $`M_{\mathrm{witness}}`$ preserves exact list equality after consuming the initial $`0`$. Hence $`z_{\mathrm{mix}}(s, s') \notin L(M_{\mathrm{witness}})^R`$ whenever $`s \neq s'`$.

## Proof That $`L(M_{\mathrm{witness}})^R \notin \mathcal{L}(\mathrm{NFA}_{\mathrm{wtl}})`$

Suppose for contradiction that some finite-state returning automaton $`M`$ with $`|Q| = N`$ states accepts $`L(M_{\mathrm{witness}})^R`$ (allowing even arbitrary repetitive endmarker transitions and non-empty-tape acceptance).

For any bitstring $`s \in \{0, 1\}^*`$ containing at least one $`0`$ and at least one $`1`$ (so that both $`\bar{0}`$ and $`\bar{1}`$ appear in $`\bar{s}^R`$), trace an accepting computation of $`M`$ on $`z_{\mathrm{good}}(s) = \# \cdot s^R \cdot c \cdot 0 \cdot \bar{s}^R`$. Wait until either no $`0`$ remains in the $`\{0, 1\}`$-prefix $`u`$ before $`c 0`$, or a step attempts to jump past $`u`$:

- Because $`0 \in u`$ during any pre-exhaustion step, **no step can make $`0`$ invisible and still fail to skip $`u`$** when jumping onto $`c 0 \bar{s}^R`$:
  1. **Jumping onto the $`0`$ immediately after $`c`$** is impossible ($`0`$ is translucent in that state, contradicting visibility of the target $`0`$).
  2. **Jumping onto $`c`$** implies $`0`$ is translucent in that state, so the machine can equally read $`c`$ on $`z_{\mathrm{bad}}(s)`$ (with $`0c`$ swapped to $`c0`$), yielding an accepting run on $`z_{\mathrm{bad}}(s)`$ — impossible (`zBad_not_mem`).
  3. **Jumping onto some bar $`\bar{x} \in \bar{s}^R`$** implies both $`c`$ and $`0`$ are translucent in that state, so moving $`\bar{x}`$ left of $`c 0`$ preserves the visibility and step semantics, yielding an accepting run on $`\# \cdot s^R \cdot \bar{x} \cdot c \cdot 0 \cdot \mathrm{rest}`$ — impossible (`zPrime_not_mem`).
  4. **An accepting endmarker jump** preserves acceptability of $`z_{\mathrm{bad}}(s)`$, impossible; **an endmarker state transition** sees both $`\bar{0}, \bar{1} \in \bar{s}^R`$ as translucent, so replacing $`\bar{s}^R`$ by any $`(\bar{s}')^R`$ (for any $`s'`$ containing $`0`$ and $`1`$) remains valid.
  5. **Reading a letter inside the prefix** preserves translucency of everything consumed so far, independently of $`\bar{s}^R`$.

Therefore (`master_split`), for every $`s`$ containing $`0`$ and $`1`$, the accepting run on $`z_{\mathrm{good}}(s)`$ MUST first exhaust all $`0`$s in the prefix (consuming `#` or not, and some $`0`$s, and possibly some $`1`$s) to reach a configuration $`(q', b' \cdot 1^m \cdot c \cdot 0 \cdot \bar{s}^R)`$ where $`b' \in \{\varepsilon, \#\}`$ and $`m \le |s|`$, via a prefix run that is valid **uniformly** for every $`\bar{s}'`$ containing $`0`$ and $`1`$.

Taking $`2^{N+5}`$ distinct bitstrings $`s_i = 01 \cdot \mathrm{bits}(i)`$ of length $`N + 7`$ (each containing both $`0`$ and $`1`$), the number of possible intermediate signatures $`(q', b', m)`$ is at most:
$$N \cdot 2 \cdot (N + 8) < 2^{N+5} \qquad \text{for all } N \ge 0.$$
By the pigeonhole principle (`pigeonhole_fin`), two distinct strings $`s_i \neq s_j`$ produce the same signature $`(q', b', m)`$. Splicing the prefix computation of $`s_i`$ (run with suffix $`(\bar{s}_j)^R`$) with the accepting suffix computation of $`s_j`$ yields an accepting computation of $`M`$ on $`z_{\mathrm{mix}}(s_i, s_j)`$, contradicting `zMix_not_mem`. $`\square`$

## Lean 4 Formalization Reference (`NFAwtlReversal.lean`)

Zero external imports (pure Lean 4.36.0 core), zero `sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

| Claim | Lean Declaration |
|---|---|
| Returning $`\mathrm{NFA}_{\mathrm{wtl}}`$ / $`\mathrm{RNFA}_{\mathrm{wtl}}`$ / $`\mathrm{DFA}_{\mathrm{wtl}}`$ model | `NFAwtl`, `Step`, `Steps`, `Lang`, `LangRev`, `IsNFAwtlLang`, `IsDFAwtlLang` |
| 6-state witness belongs to $`\mathcal{L}(\mathrm{DFA}_{\mathrm{wtl}}) \subseteq \mathcal{L}(\mathrm{NFA}_{\mathrm{wtl}})`$ | `M_witness`, `M_witness_det`, `M_witness_nonrep`, `witness_in_DFAwtl`, `witness_in_NFAwtl` |
| $`z_{\mathrm{good}}(s) \in L(M_{\mathrm{witness}})^R`$ | `zGood_mem` |
| $`z_{\mathrm{bad}}(s) \notin L(M_{\mathrm{witness}})^R`$ | `zBad_not_mem` |
| No bar after $`c`$ invariant & $`z' \notin L(M_{\mathrm{witness}})^R`$ | `noBarAfterC_stepN`, `zPrime_not_mem` |
| Bit-bar projection invariant & $`z_{\mathrm{mix}}(s, s') \notin L(M_{\mathrm{witness}})^R`$ | `stateProjInv_stepN`, `zMix_not_mem` |
| Uniform prefix-exhaustion / jump dichotomy | `master_split` |
| Pigeonhole & cardinality bound $`2N(N+8) < 2^{N+5}`$ | `pigeonhole_fin`, `card_bound` |
| Main theorem: $`\mathcal{L}(\mathrm{NFA}_{\mathrm{wtl}})`$ not closed under reversal | `nfawtl_not_closed_under_reversal_explicit`, `nfawtl_not_closed_under_reversal` |
