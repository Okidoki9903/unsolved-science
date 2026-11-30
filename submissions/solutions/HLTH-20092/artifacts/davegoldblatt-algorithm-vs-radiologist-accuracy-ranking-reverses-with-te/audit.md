# Algorithm-vs-radiologist accuracy ranking reverses with test-set positive fraction when operating points cross

Constructed operating points (not from the paper): algorithm sensitivity 90% and specificity 80%; radiologist sensitivity 80% and specificity 90%. Neither dominates. At a constructed 7% positive fraction, algorithm accuracy is 0.07*90 + 0.93*80 = 80.7% and radiologist accuracy is 0.07*80 + 0.93*90 = 89.3%, so the radiologist wins by 8.6 points. At a constructed 55% positive fraction the figures are 85.5% and 84.5%, so the algorithm wins by 1 point. The ranking crosses at exactly 50% prevalence for this pair.

Both positive fractions are constructed. The paper's 7% and 'more than half' figures are shares of deaths by cause group and are not used as prevalences of any radiographic finding; the paper is cited only for the qualitative statements that most reader studies come from high-income settings and that causes of critical illness differ by setting. The structural point holds for any pair of crossing operating points: accuracy-based superiority is a joint property of classifier and case mix, and a study from one setting does not license the same ranking in another.

Source locator: the 'Enhanced diagnosis' paragraph (reader comparisons, the Indian-hospital study, the note that most studies are from high-income settings) and the Discussion paragraph on contextual differences in the causes of critical illness. Scope limit: no claim is made about the actual operating points or the metric of any cited system; the numbers are constructed to show the reversal. Sensitivity and specificity are held fixed across settings here; the paper's remark about sub-optimal images suggests they may shift as well, which this demonstration does not model.

## Proposed acceptance rule

Accept a 'beats reader baseline' claim only if (1) sensitivity and specificity for algorithm and readers are reported on the same images, and (2) either the algorithm is at least as good on both, or a pre-declared prevalence and error-cost weighting for the target setting is stated and the claim is evaluated at that prevalence. Reject claims based on accuracy from a test set whose positive fraction differs from the declared deployment prevalence without re-weighting.

## Exact checks

- `7*90+93*80 = 8070`
- `7*80+93*90 = 8930`
- `55*90+45*80 = 8550`
- `55*80+45*90 = 8450`

[Publication](https://doi.org/10.12688/wellcomeopenres.16008.2)
