# The classical polynomial-time factoring decision question

For natural numbers $n,k$, ask whether $n$ has a divisor $d$ with $2\le d<n$ and $d\le k$. The threshold $k$ is part of the input. It lets a decider reveal the smallest factor, which a compositeness test alone cannot do. This formalizes Unsolved Science milestone CS-10004.M1. [Catalog entry](https://unsolvedscience.org/problems/#CS-10004) · [Lean statement](FactoringLanguage.lean)

## Inputs and machine

The input alphabet has two letters. The pair $(n,k)$ is converted to a natural number by Mathlib's square pairing function, then to its canonical least-significant-bit-first binary representation. Zero is the empty word. The verifier predicate rejects noncanonical bit strings. Writing $m=\max(n,k)$, the paired value lies between $m^2$ and $(m+1)^2-1$. Pairing and unpairing use ordinary binary arithmetic and integer square root, so this encoding is polynomially interconvertible with two delimited binary integers. [Pairing definition](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Data/Nat/Pairing.lean) · [Binary encoding](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Computability/Encoding.lean)

`FactoringLanguage.FactoringDecisionInP` asks whether one finite deterministic transition table and constants $K,e$ work on every bit string $w$. The table takes a state and one tape symbol and returns a single ordinary move/write instruction or a halt. The machine has $q+1$ states, a doubly infinite initially blank tape, two distinct bit symbols, and one blank symbol. The input is written on the tape at initialization. The machine must halt after at most $K(1+|w|)^e$ transitions. A one under the head at halt means accept. The divisibility test occurs only in the specification of correctness. Neither the machine nor a transition receives the factors, advice depending on input length, or an oracle answer. [Mathlib's Post–Turing machine semantics](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Computability/TuringMachine/PostTuringMachine.lean)

## Connection to factorization

The Lean theorem `member_encode` recovers the intended arithmetic predicate on every canonical query. The theorem `threshold` proves that, for $n\ge2$, a query is affirmative exactly when the least prime factor of $n$ is a proper divisor and is at most $k$.

Consequently a decider gives the following deterministic polynomial-time reduction to complete factorization. For $n\ge2$, first query $(n,n-1)$. A negative answer certifies primality. After an affirmative answer, binary search on $[2,n-1]$ finds the first affirmative threshold and hence the least prime factor. Divide by it, append it to the output and continue on the quotient until reaching 1 or a prime. There are at most $\lfloor\log_2 n\rfloor$ divisions and $O((1+\log n)^2)$ decider calls, all on inputs of $O(1+\log n)$ bits. In the opposite direction a factoring algorithm answers the threshold query by inspecting the smallest factor and requiring it to be proper. Both directions use polynomially many elementary bit operations in addition to the hypothesized algorithm.

This submission specifies the open complexity question and proves its arithmetic semantics. The polynomial-time decider itself is the existential question.

## Statement, Method, Limitations, and Reproduction

- **Problem statement:** Addresses `CS-10004` (`milestone`, milestone `CS-10004.M1`) as formulated in the sections above.
- **Method:** Formal Lean 4 verification in `FactoringLanguage.lean` covering `hasSmallFactor`, `encode`, `member`, `member_encode`, `threshold`, `run`, and 1 additional declarations (no `sorry`, no custom axioms).
- **Limitations and scope:** This milestone (`CS-10004.M1`) formalizes the specific target described above and does not claim a full resolution of the parent problem `CS-10004`.
- **Reproduction:**
```bash
python3 tools/lean_check.py --require-compile submissions/solutions/CS-10004/artifacts/noeloo6-factoring-threshold-language/FactoringLanguage.lean
```
