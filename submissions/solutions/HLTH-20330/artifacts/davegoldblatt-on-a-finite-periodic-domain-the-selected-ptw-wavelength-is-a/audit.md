# On a finite periodic domain the selected PTW wavelength is a mode number L/m, so tolerance-on-wavelength scoring from one seeded run is ill-posed

Derivation: with n waves on a periodic domain of length L the wavelength is L/n, and the nearest shorter alternative is L/(n+1). The relative gap is (L/n - L/(n+1))/(L/n) = 1/(n+1). Constructed case 1 (L = 1000, illustrative): modes 20 and 21 have wavelengths 50 and 1000/21, a relative gap of 1/21, about 4.8%. A 5% tolerance marks both physically distinct outcomes as matching a prediction of 50, so the score cannot tell which wavelength was selected.

Safe tolerance: a prediction p with relative tolerance t matches both modes when p(1-t) <= L/(n+1) and p(1+t) >= L/n. Such a p exists exactly when (1+t)/(1-t) >= (n+1)/n, that is t >= 1/(2n+1). For n = 20 the bound is 1/41, about 2.4%. Example below the adjacent-mode gap but above this bound: a prediction of 48.8 with a 3% tolerance accepts 47.336 to 50.264, which contains both 1000/21 and 50. At the boundary, p = 50*(41/42) with t = 1/41 has upper limit 50 and lower limit 50*(41/42)*(40/41) = 1000/21.

Constructed case 2 (illustrative stable band 20 to 50 at the post-transition parameter value): for L = 100 the admissible stable wavelengths are 50, 100/3, 25 and 20. For L = 120 they are 40, 30, 24 and 20. A predicted wavelength of 40 is realizable at L = 120 (m = 3) and impossible at L = 100, where it would need 5/2 waves. The same prediction passes or fails on a choice the card never fixes. Likewise, one seeded run that returns mode 4 cannot show whether 'mode 4 with probability 0.6' or 'mode 4 with certainty' is the better-calibrated forecast, although they are different claims about the frequency pattern the source reports.

Locator: the abstract and the final introduction paragraph (new numerical trends in selection during PTW-to-PTW transitions; the Busse balloon predicts thresholds, not selection). Scope: the quantization argument applies to finite periodic-domain simulations of the reaction-advection-diffusion class the paper considers. It does not predict which mode is selected and makes no claim about the paper's actual domain sizes, ensembles or results.

## Proposed acceptance rule

Require each submission to declare the model, domain length L, boundary conditions, parameter-change protocol and the ensemble over which selection frequencies are computed (seeds or perturbations, initial wavelengths, rates of parameter change). Record the outcome as the post-transition mode number m (wavelength L/m), with extinction as an additional category. Score a predicted probability distribution over the admissible modes against the empirical frequencies from the pre-registered ensemble using a proper scoring rule. Do not score by continuous wavelength tolerance. If a tolerance is kept for any reason, it must be below 1/(2n+1) relative to the predicted wavelength, where n is the smaller of the two neighbouring mode numbers; below that bound no prediction can match two adjacent modes, whereas the adjacent-mode gap 1/(n+1) is not a safe bound. Reclassify the card under mathematical biology / pattern formation.

## Exact checks

- `(1000/20-1000/21)/(1000/20) = 1/21`
- `1/(2*20+1) = 1/41`
- `(1000/20)*(41/42)*(40/41) = 1000/21`
- `(244/5)*(103/100) = 6283/125`
- `(244/5)*(97/100) = 5917/125`
- `100/5 = 20`
- `120/6 = 20`
- `120/3 = 40`
- `100/40 = 5/2`

[Publication](https://doi.org/10.1007/s11538-025-01576-1) · [Article record](https://pmc.ncbi.nlm.nih.gov/articles/PMC12804330/)
