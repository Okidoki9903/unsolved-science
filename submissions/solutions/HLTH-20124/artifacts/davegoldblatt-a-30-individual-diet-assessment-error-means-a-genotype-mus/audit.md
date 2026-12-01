# A 30% individual diet-assessment error means a genotype must shift a requirement by at least 13/7 before one intake measurement can certify genotype-specific advice

Derivation: if a measured intake m can differ from true intake T by up to 30% of T, then T lies between m/1.3 and m/0.7. To certify from m that a person meets a non-carrier requirement R, m/1.3 must be at least R, so m >= 1.3R. To certify that the same person falls short of a carrier requirement kR, m/0.7 must be at most kR, so m <= 0.7kR. Both hold for some m only if 1.3 <= 0.7k, i.e. k >= 13/7. Because the paper says the error may be 30% or more, 13/7 is a floor on the resolvable ratio; in general the threshold is (1+e)/(1-e).

Constructed example: non-carrier requirement 100 units and carrier requirement 150 units (k = 3/2). Certification would need m >= 130 and m <= 105, which is impossible. A measured intake of 120 is compatible with true intakes from 1200/13 (about 92) to 1200/7 (about 171), which straddles both requirements, so the person cannot be classified under either genotype.

Source locator: the paragraph on the imprecision of dietary-intake methods relative to genetic and biochemical measurements, and the paragraph listing the MTHFR and PEMT requirement-altering SNPs. Scope limit: the paper gives the 30% figure as an approximate characterisation, not a formal error bound, and does not say whether it is random or systematic. The derivation treats it as a symmetric relative bound on a single assessment. Group-level contrasts and averaged repeated measures are not constrained by this bound in the same way.

## Proposed acceptance rule

Any individual-level nutrient-gene benchmark must declare the relative intake error e used in simulation (no smaller than 0.3 unless an intake-validation dataset is supplied) and the requirement ratio k between genotype classes. It must report the fraction of simulated individuals whose adequacy classification is certifiable under that error. Claims of genotype-specific recommendation accuracy are accepted only for k at or above (1+e)/(1-e), or with repeated-measure or biomarker designs whose effective error is stated and justified.

## Exact checks

- `(13/10)/(7/10) = 13/7`
- `(13/10)*100 = 130`
- `(7/10)*150 = 105`
- `120/(13/10) = 1200/13`
- `120/(7/10) = 1200/7`

[Publication](https://doi.org/10.3389/fgene.2010.00002) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC3268351/)
