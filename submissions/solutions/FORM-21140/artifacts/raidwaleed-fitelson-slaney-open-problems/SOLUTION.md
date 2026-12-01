# FORM-21140: Lean 4 formalization of the published answers (Theorems 1-4 of Fitelson 2016)

**Scope: PARTIAL with respect to the six open questions; WHOLE with respect to the paper's four theorems.**
The Lean file re-checks all four theorems of the paper (every line of the four Otter appendix derivations).
NOT formalized: (a) Slaney's remark that (IO) implies (Dist) and (RTO), so the passage from Theorem 1 to the
answers of Questions 1 and 2 (the derivations of (Dist) and (RTO) from (IO) are not in the paper and not in
the file); (b) the part of the answer to Question 3 saying that TW+[AxŁ,AxTO] does NOT prove AxK/AxC, i.e.
that adding fusion is a non-conservative extension (this needs a countermodel, which the paper does not give).
Theorem 2 only shows that AxK and AxC become provable with fusion. No claim of novelty: the result is published.

## The problem and the answer

Slaney asked six questions about distributivity and fusion in positive substructural logics (statements
verbatim in `STATEMENT.md`). B. Fitelson, "Solutions to Some Open Problems from Slaney", Australasian Journal of
Logic 13(4) (2016), Article no. 1, DOI 10.26686/ajl.v13i4.3923 (open access), answers all six with four
theorems, proved with Otter/Prover9/E/Vampire; all credit for the results and for the derivations belongs to
Fitelson (the derivations are his Otter output).

## What `Form21140.lean` proves (all inside `namespace Form21140`)

`import Mathlib` only; no `sorry`; `#print axioms` showed no axioms at all for the five main theorems and
`propext, Classical.choice, Quot.sound` for the three consistency theorems. 215 theorems (204 derivation
steps, 5 main, 3 soundness, 3 consistency) and 3 examples.

- Definitions: `Fm` (formulas: `atom`, `imp`, `conj`, `disj`, `fus`); `TWplus R` (= TW⁺[AxŁ,AxTO]), `BCKL R`
  (= BCK→[AxŁ]), `TWimp R` (= TW→[AxŁ]) as inductive predicates; the parameter `R : Prop` switches the two
  residuation rules `resid1`, `resid2` on (`R := True`) or off (`R := False`).
- `theorem1_IO : TWplus False (((A→B)→B) → (A∨B))`  (Theorem 1; no residuation used).
- `theorem2_AxK : TWplus True (A→(B→A))` and `theorem2_AxC : TWplus True ((A→(B→C))→(B→(A→C)))` (Theorem 2).
- `theorem3_AxTO : BCKL True (((A→B)→(B→A))→(B→A))` (Theorem 3).
- `theorem4_AxK : TWimp True (A→(B→A))` (Theorem 4).
- Namespaces `T1`..`T4` contain the appendix derivations: lemma `lN` is Otter line N (an axiom instance, or
  one detachment/residuation step from earlier lines, e.g. Otter `hyper,38,40,40` is `det l40 l40`).
- Sanity checks: classical soundness `TWplus_sound`, `BCKL_sound`, `TWimp_sound` (fusion read as ∧) and
  `TWplus_consistent`, `BCKL_consistent`, `TWimp_consistent` (the atom is not provable even with residuation),
  so the logics as defined are non-trivial and the axiom schemata are classically valid. Examples instantiate
  the theorems at atoms.

## Reading choices and deviations (please check)

1. **AxŁ**: the paper's printed AxŁ differs from the one used in its Otter proofs; the file uses the Otter
   one, ((A→B)→B)→((B→A)→A) (see `STATEMENT.md`). I take the printed formula to be a misprint.
2. Theorem 3's derivation starts from AxB' as an Otter axiom, but BCK→[AxŁ] has AxK, AxB, AxC, AxŁ; the file
   derives AxB' from AxB and AxC by one detachment (line 33 is `det axC axB`).
3. Theorem 1 is formalized in `TWplus False` (no fusion rules), which is the weaker hypothesis; the Otter
   proof does not use fusion.
4. Hilbert-system theoremhood is formalized as an inductive predicate on schematic formulas, with axioms as
   schemata; this is the standard reading of the paper's "axiom and rule schemata".
5. In four lines (T3 53 and 57, T4 131 and 173) formula variables not occurring in the conclusion had to be
   instantiated explicitly (any instance works; Otter leaves them free).

## Limits

Compiled with Lean 4.33.1 / Mathlib (not 4.36); the file uses only core tactics (`intro`, `exact`,
`by_cases`, `rcases`), no `simp`/`norm_num`. The 204 derivation lemmas were generated from the paper's appendix
text by a script (not included), then compiled; the file is self-contained.
