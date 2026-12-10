# FORM-21195: for which exponents does the tail condition suffice, and what must be added

**Claim type: reduction.** Open Problem 1.1 of the source was answered (negatively) by the source itself, and the question of
Section 3 is open-ended, so nothing here is claimed as a solution of the catalog entry.

## The questions, verbatim

Source: L. Matejíčka, *Note to an Open Problem*, Mathematica Aeterna 3 (2013), no. 3, 215–220
(OpenAlex W2963448978; archived PDF in the references).

Open Problem 1.1 (p. 215), quoted there from Q. Huang, Mathematica Aeterna 2 (2012), no. 4, 321–324, p. 323:

> Assume constant γ > 0. Let f(x) ≥ 0 be a continuous function on [0, 1] satisfying the inequality
> (1) ∫_t^1 f^γ(x)dx ≥ ∫_t^1 x^γ dx ∀t ∈ [0, 1].
> Does the inequality (2) ∫_0^1 f^{α+β}(x)dx ≥ ∫_0^1 x^α f^β(x)dx hold for α ≥ 0, β ≥ 0 and α + β < γ.

Section 3, "Open Problem" (p. 219):

> What conditions have to be added to the condition (1), so that the inequality
> ∫_0^1 f^{α+β}(x)dx ≥ ∫_0^1 x^α f^β(x)dx was fulfilled for α ≥ 0, β ≥ 0 and α + β < γ.

## What is proved (Lean, `ExactRegion.lean`)

1. `exact_region`. For every γ > 0 and α, β ≥ 0: (1) implies (2) for every continuous f ≥ 0 **if and only if** α = 0 or
   α + β ≥ γ. The counterexample is explicit (`pw_tail`, `pw_fails`): f(x) = c x^s with c^γ = (γs+1)/(γ+1), for any s > 1
   with α + sβ < γ. Reading γ as a free exponent, this also says which tail conditions suffice for a fixed pair
   α > 0, β ≥ 0: exactly those with exponent γ ≤ α + β.
2. `added_condition_iff`, `added_condition_full`, `ineq_segment_iff`. For a continuous f ≥ 0, inequality (2) holds for all
   α, β ≥ 0 with α + β < γ **if and only if** ∫_0^1 f^σ ≥ 1/(σ+1) for every 0 < σ < γ. If f also satisfies (1), the same
   condition is equivalent to (2) for all α, β ≥ 0. On one segment α + β = σ, the single inequality at σ is necessary
   and sufficient.
3. `regularity_insufficient`. Throughout α > 0, α + β < γ, and for every ε > 0, there is a counterexample that is C¹,
   strictly increasing and convex on [0,1], vanishes at 0, has equality in (1) at t = 0, and satisfies |f(x) − x| ≤ ε on
   [0,1]. So none of these properties, alone or together, can be the added condition.
4. `ineq_of_log_tail`. One condition without α, β, γ: if f > 0 on (0,1), log f is integrable and
   ∫_t^1 log f ≥ ∫_t^1 log x for all t ∈ [0,1], then (2) holds for all α, β ≥ 0. Sufficient; necessity is not claimed.
5. `beyond_pointwise` (non-vacuity). f(x) = e x² satisfies (1) for all γ > 0 and (2) for all α, β ≥ 0 although f(x) < x on
   (0, 1/3).

## Correspondence of definitions

| Lean | source |
|---|---|
| `Adm f` | f ≥ 0 is continuous on [0,1] (only values on [0,1] matter) |
| `Tail γ f` | (1), for every t ∈ [0,1], interval integrals, real powers |
| `Ineq α β f` | (2) |
| `pw γ s` | the function c x^s above |

Every integrand in `Tail` and `Ineq` is continuous on the interval when `Adm f` holds and the exponents are ≥ 0, so no
integral takes a default value. Convention: f^0 = 1 also where f = 0 (Lean's `0^0 = 1`). The sources use the same
convention: Matejíčka's h(0) = ∫(f^α − t^α) on p. 219 and Huang's Theorem 3.1, which includes β = 0. The necessity half of
item 2 uses the case β = 0. The truth of items 1 and 3 does not depend on the convention: the witness is positive on (0,1].

## Proof idea

Young: x^α f^β ≤ (α x^σ + β f^σ)/σ with σ = α + β, so (2) follows from ∫f^σ ≥ ∫x^σ; conversely β = 0 is that inequality.
For σ ≥ γ, (1) gives ∫f^σ ≥ ∫x^σ (Huang's argument, using ∫x^p h ≥ 0 when all tail integrals of h are ≥ 0).
For the witness, ∫_t^1 f^γ = (1 − t^{γs+1})/(γ+1), and (2) reads c^α(α+sβ+1) ≥ s(α+β)+1. Bernoulli gives
c^α ≤ 1 + α(s−1)/(γ+1), and with that bound (2) fails as soon as α + sβ < γ.

## Prior art

* Huang 2012, Theorem 3.1: the direction α + β ≥ γ of item 1. Re-proved here, not claimed.
* Matejíčka 2013 states that for each 0 < α < γ some f satisfying (1) violates (2) for all 0 ≤ β < β₀(α). Pairs with larger
  β and α + β < γ are not covered there. This already answers the yes/no question of Open Problem 1.1 negatively.
* Hu Jian-jun, *Some Remarks on an Integral Inequality*, 2008, vol. 23 no. 4 (sxjk.magtechjournal.com/CN/Y2008/V23/I4/554):
  the abstract states the **γ = 1, α, β > 0** case of item 1 (if and only if α + β ≥ 1). Only a search-engine excerpt of the
  abstract could be read; the journal site closed direct connections. Item 1 is therefore new here at most for γ ≠ 1 and for
  the boundary cases. A change of variable does not reduce general γ to γ = 1: it puts a weight in (1) and (2).
* Zabandan, JIPAM 9(2) (2008), Art. 37: the proof of Theorem 2.2 uses that ∫f^{α+β} ≥ 1/(α+β+1) suffices for (2), the
  sufficiency half of item 2. Remark 2 there gives an f satisfying (1) with γ = 1 and ∫f^{1/2} < 2/3.
* Bougoffa, JIPAM 8(2) (2007), Art. 58, claimed (2) for γ = 1 and all positive α, β; the corrigendum, 8(4) (2007), Art. 121,
  adds a bound on f′ that forces f(x) ≥ x. Liu–Li–Dong, JIPAM 8(3) (2007), Art. 74: exponent γ = β suffices.
  Liu–Ngô–Huy, J. Math. Inequal. 3 (2009), 201–212, quote the exponent γ = min{1, β} (Theorem F).
  Miao–Li, JIPAM 9(4) (2008), Art. 108: a random-variable form.

Searches (2026-12-01): OpenAlex works citing W2963448978 (0 results; later OpenAlex queries were refused because the shared
daily budget was used up); Crossref bibliographic queries for both titles and for "open problem concerning an integral
inequality"; web searches for the two titles, for the authors, for the hypothesis and conclusion in formula form with
"counterexample", and for follow-ups to Ngô–Thang–Dat–Tuan. No statement of item 1 for general γ, or of items 3 and 4, was
found. The search is not exhaustive: some papers in this line could not be opened.

## Scope and what stays open

Item 2 is an exact characterization, but its condition is the β = 0 part of (2), one inequality per value of α + β. It
reduces a two-parameter family to a one-parameter family; a condition of a different kind may still be what the author
wanted. Item 4 is sufficient only.
