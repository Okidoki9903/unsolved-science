# The profit property of binomial replicating portfolios: answer to Problem 4 of Halidias

## Target

SOC-20086 is N. Halidias, *Option pricing: Examples and open problems*, Monte Carlo Methods Appl. 30 (2024),
1–17 (doi:10.1515/mcma-2023-2014), open-access version doi:10.20944/preprints202211.0210.v4. Problem 4 there
(Problem 3 in version 1), verbatim:

> Does the (realistic) binomial model can produce a replicating portfolio with the profit property for any known
> contract? Let a replicating portfolio (a₁\*, …, a_d\*, b\*) such that V₀ = a₁\*S₁ + … + a_d\*S_d + b\* =
> min (a₁S₁ + … + a_dS_d + b) and the minimum is taken over all the replicating portfolios. The question is: does
> this portfolio has the profit property for a specific contract? If yes, what is the probability of profit for the
> writer?

Setting (as in the paper): one period, zero interest rate. The writer picks rates `0 < d < u`. A portfolio replicates
(Definition 3) if it covers the payoff at all `2^d` binomial price vectors. It has the profit property (Definition 2)
if the profit `V_T − P_T` is an increasing function of `u − u*` and of `d* − d`, where `u*`, `d*` are the realized rates.
The purpose is the conclusion of Theorem 1 and Proposition 2: a profit on the event `d < S_T/S₀ < u`. The paper shows
this for calls, puts and `max{S₁, S₂, K}`.

## Answers (all in `BinomialHedge.lean`)

**1. First question: no.** For a butterfly spread *no* portfolio has the profit property, whatever the rates are: not
the cheapest replicating one, not a dearer one, not even one that fails to replicate (`butterfly_no_portfolio`).
*Proof.* The profit must increase on `(0, κ]` and decrease on `[κ, ∞)` for some `κ ∈ [dS₀, uS₀]`. The payoff vanishes near 0
and far out, so the number of shares is both `≥ 0` and `≤ 0`. With zero shares the profit falls from `K−w` to `K` and rises
from `K` to `K+w`, which no `κ` allows.
For the cash-or-nothing call the cheapest replicating portfolio loses money at the strike, inside the interval on
which the writer bets (`digital_loss`).

**2. Second question, one asset: a complete answer.** The binomial portfolio is the cheapest replicating portfolio
(`hedge_minimal`) and the only cheapest one if `dS₀ < S₀ < uS₀` (`hedge_unique`). If the payoff is convex it has the
profit property for all rates (`convex_profitProperty`): the profit is concave and vanishes at the two binomial
prices. It is free of losses between the binomial prices for all rates **iff** the payoff is convex
(`safe_iff_convex`).

**3. Second question, several assets.** Every replicating portfolio, for all rates, is free of losses on the box
`{d_i ≤ S_i(T)/S_i(0) ≤ u_i for all i}` **iff** the payoff is convex in each price separately
(`safe_iff_separatelyConvex`; the direction used in practice, `no_loss_on_box`, covers the cheapest portfolio).
This contains the two contracts of the paper (`max_option`, `spread_option`) and also the product `S₁S₂`, which is not
convex (`product_option`). *Proof.* Value minus payoff is concave in each price, so it is non-negative on the box once
it is at the corners. Conversely, if convexity fails along an edge, take a thin box with that edge and a portfolio
that interpolates the payoff on the edge and is very expensive at the other corners.

**4. Third question.** For a convex payoff on one asset that is not a straight line between `dS₀` and `uS₀`, the writer
makes a profit exactly on the event `d < S_T/S₀ < u` (`profit_pos_iff`), so under every law of `S_T` the probability of
profit is the probability of that event (`probability_of_profit`), the number `p` that the realistic binomial model
fixes in advance. For several assets and a separately convex payoff the probability of no loss is at least that
of the box (point 3).

## Scope

- "Increasing" is read in the weak sense and the point `κ` that separates up moves from down moves may be any point
  of `[dS₀, uS₀]`; both choices make the negative answer stronger. For several assets the paper's Definition 2 does
  not say what separates up from down moves, so points 3 and 4 use the conclusion the paper proves there
  (Proposition 2): no loss on the box.
- A replicating portfolio that is expensive enough never loses on the box, for every locally bounded payoff; this is
  why point 2 concerns the cheapest one and point 3 all of them.
- Problems 1, 2, 3 and 5 of the paper (choice of assets, multi-period probability of profit, adaptive hedging, path
  dependence) are not addressed.
- The journal article is behind a paywall; the problem is quoted from version 4 of the preprint, which the publisher's
  record links as the open-access version. The proofs are elementary. No published answer was found (November 2026).

## Reproduce

`python tools/lean_check.py <path>/BinomialHedge.lean`
