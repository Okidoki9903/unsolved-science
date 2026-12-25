# The three derivation rules are inconsistent, and the cardinal equation is GCH

**FORM-21298.** K. K. Nambiar, *Two Open Problems and a Conjecture in Mathematical Logic* (21 January 2002), text read at <https://e-atheneum.net/science/open_problem_print.pdf> (also Cogprints 2044). Type claimed: `reduction`.

## The questions, verbatim

Section 2, page 3:

> **Open Problem 1:** If we use the three derivation rules given above, in a significant theory, will they introduce contradictions in the theory?

Section 3, page 3:

> F is a profundity, if a derivation exists for neither F nor F̄, and it is not an introversion. [...] We will call a theory profound, if it contains a profundity. [...] **Conjecture:** Every significant theory is profound.

Section 4, page 3:

> If k is an ordinal, we will write (ℵ_α choose k) for the cardinality of the set of all subsets of ℵ_α with the same cardinality as k. **Open Problem 2:** If we accept the equation ℵ_{α+1} = (ℵ_α choose ℵ_α), as part of Zermelo-Fraenkel set theory, will it introduce contradictions in the theory?

The rules (Section 2, page 2; the page image was checked because text extraction drops the overlines): **Validity**, from `D(u)` infer `F(u)`. **Introspection**, from a derivation of `F(u)` infer `D(u)`. **Contradiction**, if the starting assumption `F(u)` leads to `C̄`, infer `C ⇒ D̄(u)`. Here `D(x)` says that `F(x)` can be derived, `C` is `∼∃x D(x)D(x̄)`, and "It is legitimate to use both the validity rule and the introspection rule under the assumption of the contradiction rule." A theory is significant "if it contains Zermelo-Fraenkel set theory".

## Results

1. **Open Problem 1: yes.** With the three rules every formula of a significant theory is derivable (`Theory.derives_everything`, `Theory.contradiction_derivable`). Already without the Validity rule the theory derives `C̄`, its own inconsistency (`Theory.derives_neg_C`).
2. **Conjecture, with derivations that use the rules: false.** No significant theory contains a profundity (`Theory.no_profundity`).
3. **Open Problem 2 is GCH.** For infinite `κ`, a set of size `κ` has exactly `2^κ` subsets of size `κ` (`fullSubsets_eq`), so the equation for all `α` is equivalent to the generalized continuum hypothesis (`equation_iff_gch`). By Gödel (1938), which is cited and not formalized here, adding it to ZF introduces no contradiction if ZF is consistent.

```lean
theorem Theory.derives_everything (h : T.Significant) (Γ : Set T.Form) (φ : T.Form) :
    Der T True Γ φ
theorem Theory.derives_neg_C (h : T.Significant) (V : Prop) : Der T V ∅ (T.neg T.C)
theorem Theory.no_profundity (h : T.Significant) : ¬ ∃ φ : T.Form, Profundity True φ
theorem equation_iff_gch :
    (∀ o : Ordinal.{u}, ℵ_ (Order.succ o) = fullSubsets (ℵ_ o)) ↔
      ∀ o : Ordinal.{u}, (2 : Cardinal.{u}) ^ ℵ_ o = ℵ_ (Order.succ o)
```

## The derivation

By the diagonal lemma take `L` with `L ⇔ (C ⇒ D̄(L))`. Assume `L`. Introspection gives `D(L)`, and with `L` this gives `C̄`. So the Contradiction rule yields `C ⇒ D̄(L)`, which is `L`, now from no assumption. Introspection gives `D(L)`, hence `C̄`. An inconsistent theory derives everything, and ZF proves this formally, so `D(u)` for every `u`. Validity gives `F(u)` for every `u`.

## Definitions, compared with the paper

| Paper | Lean |
|---|---|
| formulas, theorems of the theory, `D`, `C` | `Theory`: `Form`, `Ax`, `D`, `C`, with `⊥` and `→`; `F̄` is `neg φ = φ → ⊥` |
| the three rules | constructors `validity`, `introspection`, `contradiction` of `Der`; `contradiction` starts from the single assumption `{φ}` and allows the other rules under it, as the paper states |
| ordinary logic | axioms K, S, ex falso (in `Significant`) and modus ponens. No implication introduction, so assumptions are discharged only by the paper's own rule. This is the weakest reading; a richer calculus derives at least as much |
| "contains Zermelo-Fraenkel set theory" | `Significant` lists only what is used: those logical axioms, one instance of the diagonal lemma, and formalized explosion `C̄ ⇒ D(u)`. All are theorems of ZF for any provability predicate closed under modus ponens, whether `P(x,y)` is read as proof in the original or in the extended theory |
| profundity, introversion | `Profundity`, `Introversion`, with `Der` for derivations |
| `(ℵ_α choose ℵ_α)` | `fullSubsets κ = #{s : Set κ.out // #s = κ}` |

Non-vacuity: `model` is the two-world provability frame. It satisfies `Significant` (`model_significant`), it is consistent, it neither proves nor refutes its `C` (`model_consistent`), and its `C` is literally `∀ φ, ¬(D φ ∧ D ¬φ)`.

## Prior art

Löb (1955) and Montague (*Syntactical treatments of modality*, 1963) are the classical ancestors: a theory with a truth-like rule and necessitation for a syntactic predicate is inconsistent. The argument above is a Löb-type argument adapted to these exact rules. `|[κ]^κ| = 2^κ` is standard, the paper itself (and Nambiar's later Cogprints 2169) derives GCH from the equation, and the relative consistency of GCH is Gödel's. Searches: OpenAlex lists no work citing the paper; web searches for the rule names with Nambiar, and for Nambiar's "Intuitive set theory" and "Real set theory" with "inconsistent", "critique" and "review", found no earlier answer to Open Problem 1.

## Scope and weak points

- `Significant` is an abstract interface. The file does not arithmetize ZF inside Lean. The three listed facts are textbook theorems of ZF, but they are hypotheses here. That is why this is filed as a reduction.
- Section 5 of the paper also allows classifying formulas by ordinary metamathematical proofs instead of the rules. Under that reading the Conjecture says that every significant theory has an undecided sentence. For consistent, recursively axiomatized theories this is the Gödel-Rosser theorem. It is not formalized here.
