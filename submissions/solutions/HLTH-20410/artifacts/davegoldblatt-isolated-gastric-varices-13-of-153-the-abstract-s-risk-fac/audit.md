# Isolated gastric varices (13 of 153): the abstract's risk-factor statements name no coding or reference category, and with 13 patients the null has low power to separate equal risk from a 1.75-fold risk

Constructed counterexamples (illustrative risks, not source data). World X: bleeding risk is 20% in esophageal-only patients, 20% in isolated gastric and 45% in gastroesophageal. World Y: 20%, 35% and 45%. Among the 13 isolated patients the expected bleeders are 13 x 0.20 = 2.6 in X and 13 x 0.35 = 4.55 in Y, a difference of 1.95 patients. By a rough two-proportion normal approximation with the 112 esophageal-only patients as reference, the isolated contrast in World Y (35% against 20%, 13 patients) reaches two-sided 5% significance with probability only about 0.2. A non-significant isolated result therefore has probability about 0.95 in World X and about 0.8 in World Y, a ratio of about 1.2. The reported 'not isolated gastric varices' finding is close to equally expected with no excess risk and with a 75% relative excess, so it barely discriminates between them.

Precision bound. Under the usual large-sample approximation for a binary covariate, the variance of the log hazard ratio is at least 1 over the number of events in the smaller group. Even if all 13 isolated patients bled, the standard error would be at least 1/sqrt(13), about 0.28, so the 95% interval would span a factor of at least about 1.7 either side of the estimate, and realistically far more. For comparison, the reported gastroesophageal interval (1.26-4.99, 28 patients) implies a standard error of about 0.35 and is internally consistent with its P value. Each reported hazard ratio sits at the geometric centre of its interval, so there is no transcription problem in those figures.

Source locator: the Results sentences giving the three variceal-pattern counts and the bivariate and multivariate hazard ratios, and the Conclusion sentence. Scope: event counts by group are not reported, so the bound is a best case under an approximation, the scenario risks are constructed, and the power figure treats bleeding as a binary outcome and ignores follow-up time. Nothing here estimates the true risk of isolated gastric varices.

## Proposed acceptance rule

Accept a statement about isolated gastric varices only if it (a) names the reference category and the coding of variceal pattern, (b) reports the bleeding and death counts in each of the three groups, (c) gives the hazard ratio for the isolated group with its confidence interval rather than a significance verdict, and (d) reads an interval that includes both 1 and the gastroesophageal estimate (2.5-3.0) as inconclusive. Require the exclusion breakdown for the 175 patients and a defined time zero and follow-up.

## Exact checks

- `13+112+28 = 153`
- `74+53+26 = 153`
- `13+28 = 41`
- `112+28 = 140`
- `328-153 = 175`
- `13*20/100 = 13/5`
- `13*35/100 = 91/20`
- `91/20-13/5 = 39/20`

[Publication](https://doi.org/10.14309/01.ajg.0000593972.33267.08)
