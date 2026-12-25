# Reich's problem on Halpern's iteration has a negative answer

## Target

FORM-21240 points to Fu Yong Ming, *On Reich's open problem in p-uniformly smooth Banach space*
(2009). The paper is on CNKI only and was **not read**; its abstract on OpenAlex (W2349056504) was. It
claims an affirmative answer inside p-uniformly smooth spaces, extending results of Zhang Shisheng on
the "modified Reich sequence". The same line of papers states the problem. Zeng Liu-chuan (Appl. Math.
Mech. 26(9), 2005, 1204-1211, communicated by Zhang Shisheng), read for this submission, has:

> **Open Question** Let E be a Banach space. He wondered whether there exists a real sequence
> {α_n} ⊂ [0,1] such that for any weakly compact convex subset D in E which has the fixed point
> property for nonexpansive mappings (FPP for short), and for any nonexpansive mapping T : D → D and any
> x ∈ D, the sequence {x_n} defined by Eq. (5) converges to a fixed point of T.

with Eq. (5): x_0 ∈ D, x_{n+1} = α_n x + (1 - α_n) T x_n, and "this question remains unsolved in
general". It is Problem 6 of S. Reich, *Some problems and results in fixed point theory*, Contemp.
Math. 21 (1983), quoted in the same words by Leuștean (arXiv:0903.1529, Problem 2.19) and by
Kohlenbach and Leuștean (arXiv:1107.3215, Problem 3.1):

> Let X be a Banach space. Is there a sequence (λ_n) such that whenever a weakly compact convex subset
> C of X possesses the FPP for nonexpansive mappings, then (x_n) converges to a fixed point of T for
> all x ∈ C and all nonexpansive mappings T : C → C?

Here x_0 = x and x_{n+1} = λ_{n+1} x + (1 - λ_{n+1}) T x_n, with λ_n ∈ [0, 1]. Kohlenbach and Leuștean
write that the problem "is still open in its full generality". Reich's original 1983 text was not
available to us; the statement is the quoted one. Zeng's version lets x_0 be any point of D. The
counterexamples start at x_0 = x, so they refute that version too; the shift of the index of λ does
not matter because the result is for all sequences.

## Result

**No.** Let X = ℝ² with the maximum norm. For **every** sequence (λ_n) in [0, 1] there are a compact
convex C ⊂ X, a nonexpansive T : C → C and x ∈ C such that (x_n) does not converge to a fixed point of
T (`fails_plane`, `not_reichProblem_plane`). The same holds in every normed space that contains a
linear isometric copy of that plane (`not_reichProblem_of_isometry`). In particular the two classical
conditions λ_n → 0 and Σ λ_n = ∞ never give convergence there (`halpern_conditions_fail`).

## Proof

1. *λ_n does not tend to 0.* Take the constant map 1 on [0, 1] with anchor 0: x_{n+1} = 1 - λ_{n+1}.
2. *Σ λ_n < ∞.* Take y ↦ -min(y, c) on [-1, 1] with anchor 1 and 1/2 ≤ c ≤ 1. If the iterates tended
   to 0 for every c, then late iterates would be below the truncation level, so two levels c, c' would
   give late iterates whose difference only changes sign and shrinks by the factors 1 - λ_n. It would
   have to be zero from some N on, the same N for all c. But the N-th iterate is affine in c with
   nonzero slope on some interval (`exists_slope`).
3. *λ_n → 0 and Σ λ_n = ∞* (the main case). On the triangle a, b ≥ 0, a + b ≤ 1 put r = 1 - a - b and

       T(a, b) = (a + r - h(r), b + h(r)),

   where h is nondecreasing, 1-Lipschitz and h(0) = 0. T is nonexpansive for the maximum norm: both
   coordinates of T p - T q have modulus |Δb + Δh|, and this lies between Δb and -Δa. T maps the
   triangle onto its hypotenuse and fixes the hypotenuse. From x_0 = 0 the second coordinate B_n of
   T x_n satisfies B_{n+1} = (1 - λ_{n+1}) B_n + h(λ_{n+1}), an average of the ratios h(λ_k)/λ_k with
   weights that move to ever smaller λ_k. Choose times m_j and thresholds c_j ↓ 0 such that at time m_j
   at most a fifth of the weight is outside (c_{j+1}, c_j]. Let h grow with slope 1 on
   (c_{2k+1}, c_{2k}] and slope 0 on (c_{2k+2}, c_{2k+1}]. Then B at m_{2k} is at least 4/5 and B at
   m_{2k+1} is at most 1/5, so x_n has no limit.

The fixed point property of compact convex sets is proved from Banach's theorem
(`hasFPP_of_isCompact`), and norm-compact sets are weakly compact, so all hypotheses of the problem
are met.

## Prior art

- Positive answers exist in smooth spaces: Reich (1980), Wittmann (1992, Hilbert space), Shioji and
  Takahashi (1997), Xu (2002) and others. They are consistent with this result, because the maximum
  norm is not smooth. The claim of the source paper for p-uniformly smooth spaces is not contradicted.
- Halpern (1967): λ_n → 0 and Σ λ_n = ∞ are necessary (known in Hilbert space). Steps 1 and 2 prove
  this on the line without any other assumption on the sequence.
- Zero-sum stochastic games: Vigeral (Dyn. Games Appl. 2013) built a four-state game with no
  asymptotic value, with payoffs that depend on the state only; Ziliotto gave another example. The
  n-stage values of such a game follow Halpern's recursion with λ_n = 1/(n+1) for a nonexpansive
  operator of the maximum norm. So failure of that particular sequence, in dimension 4, can be read
  off from game theory. Those papers do not treat arbitrary
  sequences or Reich's problem.
- We found no earlier negative answer to Reich's problem (search, November 2026). Suzuki (Arch. Math.
  2009, "Reich's problem concerning Halpern's convergence") and later work give partial positive
  answers.

## Scope

- Settled: the problem for general Banach spaces, with a negative answer, already in dimension 2.
- Not claimed: which Banach spaces have a good sequence. Spaces with a smooth norm do in many cases.
- Not claimed: anything about the source paper's "modified Reich sequence with errors" for
  asymptotically nonexpansive maps. `necessary_on_line` shows that for the plain iteration neither
  λ_n → 0 nor Σ λ_n = ∞ can be dropped, even on ℝ, which is p-uniformly smooth for all 1 < p ≤ 2.

## Check

    python tools/lean_check.py submissions/solutions/FORM-21240/artifacts/unbowedgod-reich-problem-negative-lean4/ReichProblem.lean
