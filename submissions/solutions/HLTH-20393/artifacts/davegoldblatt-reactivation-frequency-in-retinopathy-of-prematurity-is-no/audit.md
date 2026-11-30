# Reactivation frequency in retinopathy of prematurity is not comparable across agents without a fixed time origin and observation horizon

Horizon counterexample (constructed cohorts, not source data): agents X and Y each treat 100 eyes, and 20 eyes eventually reactivate in each group. With X, all 20 occur within 10 weeks of injection. With Y, 5 occur within 10 weeks and 15 between weeks 10 and 20. A study that observes for 10 weeks reports 20/100 against 5/100, a four-fold difference, although the eventual frequency is identical. A longer-acting agent can look better purely because its events fall after the observation window.

Time-origin counterexample (constructed): an eye is re-injected at week 9 and reactivates at week 17 after the first injection, which is week 8 after the second. Under a 16-week window measured from the first injection the event is missed and the eye counts as stable. Measured from the last injection it is captured. The same eye is also one reactivated eye but two treated episodes, so per-eye and per-injection frequencies diverge.

Source locator: abstract, the sentence on the time course lacking clear differentiating criteria and the final sentence on re-injection and follow-up length. Scope: the numbers are illustrative and say nothing about real rates or about any agent. The contribution is a reporting rule, not a follow-up schedule or treatment recommendation.

## Proposed acceptance rule

Accept a comparative reactivation claim only if it (a) states the time origin, and re-starts the clock at each injection when re-injection occurs; (b) reports time-to-event with censoring, or frequencies at a common prespecified horizon, with the number still under observation at that horizon; (c) states the counting unit and reports per-eye and per-injection figures separately; (d) names the comparator explicitly; (e) classifies late tractional-exudative changes at avascular borders under a rule written before counting, and reports results with and without them.

## Exact checks

- `20/100 = 1/5`
- `5/100 = 1/20`
- `(20/100)/(5/100) = 4`
- `17-9 = 8`

[Publication](https://doi.org/10.17816/medjrf702716)
