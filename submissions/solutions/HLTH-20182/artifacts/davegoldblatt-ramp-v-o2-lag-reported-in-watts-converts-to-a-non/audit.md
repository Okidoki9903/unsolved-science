# Ramp V̇O2 lag reported in watts converts to a non-constant time lag (12, 12, 20, 24, 30 s), so a single transferable time shift fails at fast ramps

Source locator: abstract results, the sentence listing the five lag values and the sentence giving the ramp slopes, paired in listed order (slowest to fastest). Converting each mean lag to time as watts divided by slope times 60 gives 12 s, 12 s, 20 s, 24 s and 30 s. Integer rounding of the 1 W value allows 0.5 to 1.5 W, at most 18 s. Rounding of the 15 W value allows no less than 14.5 W, at least 29 s. The mean time lag at the fastest ramp therefore exceeds that at the slowest on any rounding.

Counterexample 1 (constructed use of source means): a pipeline calibrates a 12 s lag on the 5 or 10 W/min ramp and applies it to the 30 W/min ramp. It shifts by 6 W where the reported lag is 15 W, leaving a 9 W residual. That is 1.5 times the 6 W error the abstract reports for the comparison of the respiratory compensation point with the maximal metabolic steady state. Counterexample 2: the reverse transfer, 30 s applied at 5 W/min, shifts 2.5 W instead of 1 W, a 1.5 W error that would pass unnoticed. A validation run only on slow ramps therefore cannot detect the failure of a fixed-time correction.

Scope limit: these are group means from eleven participants with large between-subject spread (for example 15 plus or minus 6 W), so no claim is made about significance or about any individual. The calculation does not contradict the paper's own slope-specific correction. It only shows that the card must not admit a slope-independent lag.

## Proposed acceptance rule

Accept a ramp-to-constant-work-rate mapping only if the lag is estimated per ramp slope (or per participant and slope) and reported in both seconds and watts. A single time constant carried across slopes is admissible only with slope-by-slope evidence that the residual lag stays within a pre-stated tolerance in watts; otherwise reject it. Require agreement with the constant-work-rate criterion to be reported separately for each slope as bias and absolute error in watts, not pooled or shown only for the slowest ramp.

## Exact checks

- `1/5*60 = 12`
- `2/10*60 = 12`
- `5/15*60 = 20`
- `10/25*60 = 24`
- `15/30*60 = 30`
- `(3/2)/5*60 = 18`
- `(29/2)/30*60 = 29`
- `12/60*30 = 6`
- `15-6 = 9`
- `30/60*5 = 5/2`

[Publication](https://doi.org/10.1152/japplphysiol.00508.2019) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC6962604/)
