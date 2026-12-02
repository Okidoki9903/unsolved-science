# Specification audit of FORM-20732

## What was and was not read

Source: A. Jalilzadeh, J. Lei, U. V. Shanbhag, *Open Problem—Iterative Schemes for Stochastic Optimization:
Convergence Statements and Limit Theorems*, Stochastic Systems 9 (2019) 299–302. The publisher refused
automated access; the abstract was read in full (Crossref record and a 2021 archive copy of the article
page). The body, including the authors' exact questions, was **not** read. The audit concerns the catalog
entry and the abstract only.

## The problem with the entry

The entry has no mathematical statement. The abstract asks for "limiting statements for estimators" of
min f(x) = E[F(x, ξ)], "where f(x) is a strongly convex function", with the central limit theorem and its
normal limit as the model. Read literally, the hypothesis is too weak and the estimator is unspecified.

## Lean results (`CltAudit.lean`)

Take F(x, ξ) = x²/2 + |x| − ξx with ξ ~ N(1, 1).

* `strongConvexOn_F`, `expectation_F`, `objective_min`: every F(·, ξ) is strongly convex,
  E[F(x, ξ)] = x²/2 + |x| − x, and the minimiser is 0.
* `prox_step`, `soft_min`: the proximal gradient step of length 1 with a batch of N samples returns the soft
  threshold of the batch mean from every current iterate; this is also the sample-average minimiser.
* `sum_law`, `estimator_law`: for independent N(1,1) samples the normalised error √N·(x_N − 0) has exactly the
  law of T_N(Z), Z ~ N(0,1), where T_N(z) = z for z > 0 and T_N(z) = 0 for −2 ≤ z ≤ 0.
* `no_gaussian_limit`: these laws do not converge weakly to any Gaussian law, of any mean and any variance
  (variance zero included). They have an atom at 0 of mass bounded below, and mass bounded below on [1, ∞).

So a variance-reduced proximal scheme on a strongly convex problem, with exactly Gaussian noise and exact
subproblems, has no normal limit at the rate √N. Differentiability of f at the solution (or a constrained
limit law) must be part of the statement. Non-Gaussian limits at kinks are classical in the asymptotic theory
of constrained and nonsmooth M-estimation; the point here is that the cataloged hypotheses allow them.

## Status of the smooth case

Lei and Shanbhag (arXiv:2006.07769) prove central limit theorems and confidence statements for
variance-reduced gradient, accelerated and heavy-ball schemes on smooth strongly convex problems with
geometrically or polynomially growing batches, and discuss constrained and nonsmooth extensions under
conditions (abstract of the 2024 version). A repaired entry should not list those as open.

## Check

    python tools/lean_check.py submissions/solutions/FORM-20732/artifacts/unbowedgod-strong-convexity-no-normal-limit-lean4/CltAudit.lean
