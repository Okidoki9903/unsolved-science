# Proofs without nominals: the two questions still open in Section 8.8

## Target

C. Benzmüller, *Proofs Without Nominals: Gödel's Ontological Argument, its Shallow Embedding, and the Open
Questions of the Monatshefte Notes*, arXiv:2609.36279v5 (1 November 2026), the source of FORM-21864. The three
questions of the Notes named in the title are settled in the paper itself and are **not** claimed here. What the
paper leaves open is collected in Section 8.8 ("What stays open"), which ends:

> What stays open of the first question is the side condition (†) and the two readings this article does not
> recommend; of the third, whether a separating model exists for variant 3.

These are four items:

| item | status |
|---|---|
| (†) in variant 3 with Th4 postulated | already settled by B. Lindheim, Zenodo 23795772 (30 October 2026), claim K8; **not claimed** |
| variant 3 under the one-conjunct reading Ax1GenOne (Section 6.4.1) | already settled there, claim K5; **not claimed** |
| G_ex in variant 3′ under the combination Ax1GenBoxTwo (Section 6.4.4) | **settled here: yes** |
| does a separating model exist for variant 3 (Section 8.8, third question) | **settled here: yes**, and what can and cannot separate is determined |

## Prior art

Lindheim's deposits (Zenodo 23795768, 23795772, 23795777, 23795779) contain hybrid-free proofs for variant 3 and
variant 3′ under several readings, including a hybrid-free lemma that every proposition is constant (`const` in
his variant 3 files). Neither Ax1GenBoxTwo nor a separating model for variant 3 occurs in their claims; his
separating model is for variant 2. Searches on 2026-11-30 found no later version of the paper and no other answer.

## Setting

The file embeds the object language L deeply: simple types over e and σ, typed de Bruijn terms with λ, the
lifted connectives, □, the possibilist quantifier at every type, the actualist quantifier, primitive equality at
every type and P. `LModel` is Definition 2 of the paper: a Kripke frame with domains at every type of L, extensional,
in which every term of L with parameters denotes. The axioms, `G`, `Ess`, `NE`, the inclusions and the sentences are
transcribed as terms of L. By Proposition 20 of the paper and Lindheim's completeness theorem, validity in all
L-general models (with a nonempty domain of individuals, as in `LModel`) is what hybrid-free provability under
the whole-term condition amounts to.

## Result 1: variant 3′ under the combination

`LModel.variant3plain_boxTwo`: in every L-general model of Ax2a, Ax2b, Ax3, Ax4 (plain inclusion) and
Ax1GenBoxTwo, G_ex holds, and with it Th3, Th4, Th5, the modal collapse and AllExist. No frame condition, no nominal.
`FM_variant3plain_boxTwo` shows that the axioms are satisfiable.

*Proof.* Th4 is the paper's Theorem 18(a) (`th4_boxTwo`). The rest is one new step (`core`) whose only witness is the
constant property χ = λx. ¬∃ᴱy. G y, a term of L. Let x be actual and God-like at v. G is an essence of x at v and x
has necessary existence, so an actual God-like being exists at every successor of v. Suppose some world w has none.
Then χ is not empty (it holds at w), and it is vacuously an essence of x at v, since no successor of v has an instance
of it. By necessary existence some successor of v (Lemma 9 supplies one) has an instance of χ, a contradiction. No
conjunction axiom is used. This is why the argument is open to every reading of the conjunction axiom.

By-products for variant 3 as the Notes state it: `variant3_Th3` (Th3 from Ax2a, Ax2b, Ax3 and Ax4 alone, where
Theorem 8(a) needs a nominal and reflexivity) and `variant3_Th4_GEx` ((†) is not needed; Lindheim's K8 has priority).

## Result 2: separating models for variant 3

A separating model for a set of axioms is an L-general model of them in which a sentence of L fails that the embedding
proves.

* **Such a model exists for variant 3** (`variant3_separating_model`). Let
  `Choice` := ∃R : (e→σ)→e→σ. ∀X. (∃x. X x) ⊃ ∃x. X x ∧ R X x ∧ ∀y. R X y ⊃ y = x. The embedding proves it from no axiom
  of the argument, using the choice operator of its host logic (Isabelle/HOL and Lean both have one) with witness
  λX x u. x = (ε y. X y u); in Lean: `standard_choice`, for every standard model. It fails in `FM`, the
  Fraenkel-Mostowski model with one world, individuals ℕ, the hereditarily finitely supported objects at every type
  and "positive" = "had by 0". `FM_variant3` verifies all six axioms (Ax1, Ax2a, Ax2b, Ax3, Ax4, Ax1Gen). A choice
  relation with support S would have to choose from a pair {a, b} outside S, and the transposition (a b) fixes
  everything in sight except the chosen element (`FM_not_choice`).
* **Nominals and worlds are never the reason.** In every L-general model of variant 3 each proposition of the model
  holds at every world or at none (`variant3_two_valued`). Hence the separating sentence of Example 21, "every world lies
  in an atom", which separates for variant 2, holds in every L-general model of variant 3 (`variant3_everyWorldInAtom`),
  and every such model satisfies exactly the same sentences as a one-world L-general model with the same carriers
  and denotations (`variant3_oneWorld`).

So for variant 3 the two notions come apart, through choice, and only through principles that already separate
general models with a single world.

## What is and is not formalised

Formalised: everything in the two results above. Not formalised: the paper's Proposition 20 and Lindheim's completeness
theorem, which link L-general validity to provability in the embedding (they are cited, not reproved), and the
paper's detector, which was not run. "The embedding proves Choice" is formalised as truth in every standard model
with Lean's choice, which is what a proof in the shallow Lean embedding is. `LModel` lives in `Type`.

## Check

    python tools/lean_check.py submissions/solutions/FORM-21864/artifacts/unbowedgod-nominal-free-variant3/ProofsWithoutNominals.lean
