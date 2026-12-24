# Power of the proposed sixty-participant design for main effects and interactions

The authors state that a minimum sample of 60 'subjects' (30 per cell) is used as a rule of thumb, citing Cohen (1988). They add that they do not often work with samples significantly larger than this, for ethical reasons. Experimentation is the pillar of their process, which iterates to 'generate and reconcile surprising findings' (abstract). Table 1, Stage 3, states that actors should be able to detect the intervention's effect or risk losing substantive significance.

Normal approximation, two arms of n=30, equal variance: minimum detectable effect d = (z.975 + z.80)·√(2/30) = 2.8016·√(1/15) ≈ 0.723. With a t correction at 58 degrees of freedom, d ≈ 0.74. The sample needed for d = 0.5 is n per arm = 2·(2.8016/0.5)² ≈ 62.8, about 63–64, which matches Cohen's tabled 64. The rule therefore supplies about half the sample a medium effect requires. Moderators, case 1: a binary moderator splits each arm evenly within the same 60 subjects, giving 15 per cell. The difference-in-differences then has variance 4σ²/15, versus 2σ²/30 = σ²/15 for the two-arm main effect. The ratio is 4, so the standard error doubles and the detectable interaction is ≈1.45 SD on the difference-in-differences scale. Case 2: four cells of 30 each (120 subjects, which exceeds the stated minimum). The ratio is (4/30)/(1/15) = 2 and the detectable interaction is ≈0.723·√2 ≈ 1.02 SD. A baseline covariate with correlation 0.5 leaves 1 − 1/4 = 3/4 of the residual variance, lowering the main-effect threshold to ≈0.723·√0.75 ≈ 0.63. Implication: within a 60-subject experiment, a non-significant main effect below about 0.7 SD, or a non-significant moderator below about 1.4 SD, is consistent with a real moderate effect. Treating such a null as a 'surprising finding' to build theory on risks reading low power as substance.

This is an analytical power calculation under standard assumptions: continuous outcome, equal variances, independent observations, α=.05 two-sided, 80% power. Clustering or uneven moderator splits would raise these thresholds. The interaction effect is expressed as the difference-in-differences in outcome SD units. No reanalysis of the authors' projects was done. The supplied extracts do not show how the authors handled specific nulls or moderators, so no claim is made about them.

### Arithmetic replay

Each row compares two exact rational expressions.

| Calculation | Comparison | Common value |
|---|---|---|
| `2/30` | `1/15` | `1/15` |
| `(4/15)/(1/15)` | `4` | `4` |
| `(4/30)/(1/15)` | `2` | `2` |
| `1-(1/2)*(1/2)` | `3/4` | `3/4` |

### Evidence locations

- Article search phrase “is used as a rule of thumb”.
- Article search phrase “we do not often work with samples”.

[Catalog source](https://doi.org/10.1177/01708406211044886) · [Full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC9420888/)
