# ECON-0001 — asymptotic sketch for `soft_exposure_gps_aipw`

**Not a Lean-checked proof.** Structured identification / breakdown sketch only.
**Not a repeat of** degree-imputed 1-hop LIM (`josephabickel-lim-imputed-1hop-mc`, PR #2080).

## Estimator class

Soft-exposure generalized propensity (GPS) outcome regression with soft-IPW AIPW
residual correction:

1. Soft exposure \(G_i = |N_i^{\mathrm{obs}}|^{-1}\sum_{j\in N_i^{\mathrm{obs}}} Z_j\)
   (or \(G_i=p\) if \(d_i^{\mathrm{obs}}=0\)).
2. Outcome model \(\mu(z,g,x)=\alpha+\beta_x x+\tau z+\tau_x zx+\gamma g+\gamma_x gx\).
3. Corner plug-in \(\widehat{\mathrm{TTE}}_{\mathrm{OR}}=n^{-1}\sum_i\bigl(\mu(1,1,X_i)-\mu(0,0,X_i)\bigr)\).
4. Design GPS \(\pi(Z_i,k_i,d_i)\) under Bernoulli(\(p\)) on the *observed* neighborhood;
   soft exclusive membership via triangular kernel on \(G\) near \(0/1\); Hájek residual
   correction → AIPW.

Heterogeneous TTE is the \(X\)-averaged corner contrast (interactions in \(\mu\)).

## When it is consistent (sketch)

Under (i) Bernoulli(\(p\)) treatment, (ii) **full** edge observation so
\(G_i=G_i^{\mathrm{true}}\), (iii) exactly **1-hop** linear-in-means interference with
covariate-linear HTE, and (iv) standard regularity for network-dependent OLS / Hájek:

- \(\mu\) is correctly specified for the true conditional mean;
- corner contrast equals \(\mathbb{E}[\tau+\tau_x X]+\gamma\) = TTE (all-treated vs all-control);
- soft-IPW residual correction is mean-zero under correct \(\mu\) (double robustness in the
  observed-exposure world);
- network-robust sandwich SE → asymptotic normality at the usual \(\sqrt{n}\) rate under
  bounded degree / weak dependence.

This is **design-based GPS / AIPW on soft exposures**, not degree-\(k\) imputation into LIM OLS.

## Where identification breaks

| Failure mode | Mechanism |
|--------------|-----------|
| MCAR partial observation | \(G^{\mathrm{obs}}\) is a noisy version of \(G^{\mathrm{true}}\) → classical measurement error attenuates \(\gamma\); corner plug-in undershoots TTE. GPS conditions on \(d^{\mathrm{obs}}\), not true degree. |
| 2-hop spillover (\(\gamma_2\neq 0\)) | \(\mu(z,g,x)\) omits 2-hop exposure; corner contrast misses \(\gamma_2\); bias \(\asymp\gamma_2\). |
| Post-treatment nomination MNAR | Edge retention depends on \(Z\); observed GPS \(\neq\) design probability of the true exposure; soft arms are \(Z\)-selected. |
| Bandwidth | Large \(h\) softens IPW toward marginal residual IPW; small \(h\) empties soft sets. |

## Formal status

Structured sketch only — **not** Lean-checked. Does **not** claim the formal consistency
half of the ECON-0001 bounty. Empirically, the Monte Carlo suite shows the class fails the
catalog coverage band \([0.94,0.96]\) under partial observation, multi-hop spillover, and
post-treatment MNAR.
