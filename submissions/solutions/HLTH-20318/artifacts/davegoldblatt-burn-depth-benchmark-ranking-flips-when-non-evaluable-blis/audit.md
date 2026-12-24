# Burn-depth benchmark ranking flips when non-evaluable (blistered) wounds are counted: break-even exclusion fraction 2/19 in a constructed comparison

Source locator: Results paragraph of the abstract (the laser Doppler applicability sentence and the biopsy limitation sentence) and the Conclusion. Constructed example: 100 wounds, of which 30 have blisters and cannot be read by a Doppler-type method A. A is correct on 95% of the 70 it can read. Method B reads all 100 and is correct on 85%. Evaluable-only accuracy ranks A above B, 95% to 85%. Counting unreadable wounds as failures gives A 66.5 expected correct out of 100, against 85 for B, and the ranking reverses. In general the flip occurs once the non-evaluable fraction exceeds 1 - 85/95 = 2/19, about 10.5%, for these constructed accuracies.

Second constructed example, on the reference: a wound is deep at one site and superficial at another. Device X labels the whole wound deep, and device Y outputs the correct mixed map. With one biopsy taken at the deep site, both score full agreement. With a second referenced site, X scores one of two and Y two of two. Because the source says the reference cannot be applied multi-focally, the single-point design is the realistic default, and it cannot distinguish the two devices.

Scope limit: all counts and accuracies above are constructed for illustration. The abstract reports no accuracy figures, and nothing here estimates how often blisters occur or how any real device performs. The contribution is the scoring rule, not a performance claim.

## Proposed acceptance rule

Accept a benchmark result only if it reports the number of wounds or sites where the method produced no usable reading. The primary score must count those as failures (all-wounds, intention-to-diagnose accuracy), alongside the evaluable-only score. Each reference label must be registered to a specific site and time after injury. Scores are valid only at referenced sites. Because the source describes biopsy as unsuitable for multi-focal use, a wound may be scored as mixed depth only in datasets that already contain at least two referenced sites for it. Elsewhere, map-level output beyond the referenced site is reported as unvalidated, not as agreement.

## Exact checks

- `95*70/100 = 133/2`
- `1-85/95 = 2/19`

[Publication](https://doi.org/10.18499/2070-478x-2021-14-1-75-84)
