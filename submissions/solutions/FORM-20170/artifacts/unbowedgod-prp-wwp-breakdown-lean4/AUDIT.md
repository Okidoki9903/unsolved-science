# Specification audit of FORM-20170

## What was and was not read

Source: G. Yuan, X. Wang, Z. Sheng, *The Projection Technique for Two Open Problems of Unconstrained
Optimization Problems*, JOTA 186 (2020) 590–619. Only the abstract and the reference list (Crossref) were
accessible; the article body is behind a paywall and was not read. Nothing below is a claim about the
correctness of its theorems.

## The problem with the entry

1. The entry has no mathematical statement.
2. The only statement recoverable from the abstract, global convergence of the PRP conjugate gradient method
   and of BFGS for nonconvex functions under the weak Wolfe–Powell (WWP) line search, is described by the
   same abstract as settled: "Many scholars have proven that the two problems do not converge, even under an
   exact line search" (Powell 1984 and Dai 2003 are in its reference list).
3. What the paper proposes is a *different* method: an assistant point is projected onto a parabolic surface
   to produce the next iterate. Its convergence would not answer the question for PRP or BFGS.
4. The PRP question is not well posed without a descent safeguard. This is the part proved in Lean.

## Lean results (`PrpWolfe.lean`)

* `prp_breakdown`, `no_run`. Let q(x) = ‖x‖²/2 on any nonzero real inner product space, 0 < δ < 1/2 and
  δ < σ < 1. From every starting point v ≠ 0, the step 2 − 2δ along −∇q(v) satisfies WWP, but the next PRP
  direction is an ascent direction and no step length satisfies WWP along it. So a PRP run that uses an
  arbitrary admissible WWP step may have no second iterate, although q is strongly convex.
* `strongConvexOn_q`, `hasFDerivAt_q`: q is strongly convex and its gradient is the identity.
* `one_dim_convergence`. In dimension one, every method with descent directions and WWP steps has
  inf |f'(x_k)| = 0 for every differentiable f with continuous f' that is bounded below, convex or not.
  This covers one-dimensional BFGS. So once descent is assumed, a counterexample needs dimension at least two.

The possibility of PRP ascent directions is known in the literature (it is the motivation for PRP+ and for
sufficient-descent safeguards, Gilbert–Nocedal 1992). The formal, every-starting-point statement for the
quadratic is supplied here to show that the target needs the safeguard in its wording.

## Check

    python tools/lean_check.py submissions/solutions/FORM-20170/artifacts/unbowedgod-prp-wwp-breakdown-lean4/PrpWolfe.lean
