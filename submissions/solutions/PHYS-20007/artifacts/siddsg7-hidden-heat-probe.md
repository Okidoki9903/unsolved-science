# An equilibrium-looking thermometer can hide steady heat flow

The catalogue source reviews operational definitions of temperature away from equilibrium. This benchmark uses a two-state Markov probe with two unobserved thermal transition channels. It distinguishes observation of the probe state from observation of reservoir-specific heat, using local detailed balance. Hidden entropy production under coarse graining is established in stochastic thermodynamics. The specific control here matches the entire observed trajectory law under every positive energy-gap protocol when the kinetic prefactors may respond to the gap. [Temperature review](https://doi.org/10.1088/0034-4885/66/11/R03), [local detailed balance](https://arxiv.org/abs/1205.4176), [thermodynamics under coarse graining](https://doi.org/10.1103/PhysRevE.85.041125).

## Exact construction

Let the states have energies `0,g` with `g>0`, and set Boltzmann’s constant to one. A one-bath reference at inverse temperature `β_0=2 ln 2` has downward rate 1 and upward rate `r_0=exp(−β_0 g)`. A two-bath model has `β_h=ln 2` and `β_c=N ln 2`, where `N≥3`. Define `r_h=exp(−β_h g)` and `r_c=exp(−β_c g)`. Set the downward rates to `w` and `1−w`, where

```text
w = (r_0 − r_c) / (r_h − r_c).
```

Set the respective upward rates to `wr_h` and `(1−w)r_c`. Both channels are positive because `r_c<r_0<r_h`. Each independently satisfies local detailed balance. Summing them gives the reference upward and downward rates at every positive `g`.

For any prescribed time-dependent positive gap, the two models therefore have the same time-dependent generator on the two observable states. With the same initial law, they have the same distribution of state histories and of every state-based response to a gap protocol. The stationary probe has Gibbs occupation at `β_0`. Response measurements confined to this perturbation family also agree identically. This comparison allows the model’s reservoir couplings to vary with the gap as specified by `w`.

## Stationary heat and entropy

At unit gap and `N=3`, the two-bath transition rates are `(up,down)=(1/6,1/3)` for the hot bath and `(1/12,2/3)` for the cold bath. The upper state has probability `1/5`, and the relaxation rate is `5/4`. The hot bath transfers mean energy `1/15` per unit time into the system. The cold bath removes the same amount. The steady entropy production is `(β_c−β_h)/15 = 2 ln(2)/15` per unit time. The one-bath reference has zero stationary heat current and zero stationary entropy production.

At unit gap, raising `N` decreases `r_c`, increases `w` toward `1/2`, and increases the hot current toward `1/10`. The heat current is at least `1/15` for `N≥3`. The entropy production is therefore at least `(N−1) ln(2)/15` and is unbounded within this family, while the observable generator and every gap-probe response remain identical. The comparison permits arbitrarily cold reservoirs. A fixed positive lower bound on their temperature would constrain this construction.

## A kinetic restriction restores a response test

Hold the two downward prefactors fixed at their unit-gap baseline values. The two-bath model still agrees with the one-bath reference at unperturbed gap 1. For a small static field lowering the upper energy, the derivative of the total upward rate at baseline is `(1/6+3/12) ln 2`. Dividing by the baseline upward rate `1/4` gives inverse response temperature `(5/3) ln 2`. Equivalently, divide the derivative of upper-state occupation by its equilibrium-form variance `4/25`. In the adaptive model and the one-bath reference that susceptibility-to-variance ratio is `2 ln 2`.

For fixed positive prefactors and distinct bath temperatures, the logarithm of the total upward rate has strictly positive second derivative with respect to the gap. That derivative equals the variance of the inverse temperatures under their upward-rate weights. The single-bath logarithm is affine. Interventions on the gap are therefore informative for fixed kinetics, while a model family that lets kinetics co-vary with the perturbation can give the exact ambiguity above. A benchmark that uses probe response to diagnose heat flow should state what the perturbation does to kinetic prefactors or include a reservoir-resolved heat measurement. The earlier catalogue contribution gives a separate example of operational temperature differences in an active-particle model. [Earlier catalogue contribution](https://github.com/Okidoki9903/unsolved-science/pull/695).

## Reproduction

Run `python3.10 siddsg7-hidden-heat-probe.py` or use a newer Python interpreter. The script checks local detailed balance, visible rates and stationary currents with exact rationals for 56 gap and reservoir cases. At a unit-rate uniformization clock it compares 3,584 exact unmarked history probabilities for an eight-step gap schedule and both starting states. The generator identity is the proof for arbitrary prescribed positive-gap protocols. The finite clock calculation supplies an independent check of the aggregated history probabilities.
