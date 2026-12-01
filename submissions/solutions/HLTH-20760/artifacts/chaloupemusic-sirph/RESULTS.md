# HLTH-20760: partial results on the open questions of Avram, Adenane & Halanay (Symmetry 14(5):995, 2022)

Source: arXiv 2205.03700v1. Labels refer to its LaTeX source (`SIRPH.tex`, `SIR2.tex`, `SAIR2.tex`, `ArinSym.tex`).
Notation is the paper's, with the column-vector convention of its SAIRS example:
V = Diag(delta + Lam 1) - A, a = 1^T(-A), b = 1^T B, B = alpha b (rank one, 1^T alpha = 1), i0 = V^{-1} alpha,
Rv = b V^{-1} alpha, v0 = Lam + gr + gs, sd = (Lam + gr)/v0, R0 = sd Rv;
scalars alpha_ = a.i0, d = delta.i0, ell = 1.i0. Standing assumptions: Lam > 0, A irreducible.

**Status in one line each.**
- Q1 (positivity condition of the FA endemic point) is settled: it always holds.
- Q3 (existence of the IA endemic point) is settled: exactly one point lies in {n <= 1}.
- The FA determinant law is proved for every rank-one SIR-PH-FA model, and shown false at rank 2.
- A gap in the appendix proof for the Sun-Hsieh model is closed.
- The local-stability conjectures (FA, scaled model, SEIRS) remain open; for them we only have numerical evidence.

## Literature position (checked 2026-11-30)
OpenAlex lists 10 works citing the paper. The closest is by the same authors: Adenane, Avram, Halanay, Horváth,
"A Perron-Frobenius strong threshold theorem for (A,B,P,phi) balanced bilinear models", arXiv 2605.24629 / MBE 2026.
- Its Theorem 7 proves the determinant law for rank-one models with ONE susceptible class (m = 1).
- Its Theorem 8 keeps that law under recovery feedback, again for m = 1.
- Its Theorem 6 gives a Lyapunov function for m = 1 with no feedback.
- Its introduction says the law "had been proved for a SAIRS model only (but conjectured to hold more widely)".

The SIR-PH-FA model has two non-infection compartments, S and R, with vaccination gs and waning immunity gr. Theorem 2
below covers that case. We found no prior proof of Theorems 1 and 3 or of Remark 4. Say "no prior proof found", not "first".

## Theorem 1 (answers the open positivity condition: Abstract; Prop. p:ee, "This may yet turn out to be always verified, but we have not been able to establish that")
For every rank-one SIR-PH-FA model with Lam > 0,

    (b - Rv gr/(gr+Lam) a) i0 = Rv ( Lam/(gr+Lam) alpha_ + d + Lam ell ) > 0.

So the FA endemic point exists, is unique and lies in R_+^{n+2} iff R0 > 1, and it lies in {s + 1.i + r < 1}.

*Proof.*
- Since 1^T V = a + delta + Lam 1^T and (B/Rv - V) i0 = 0, multiplying by 1^T gives b.i0 = Rv(alpha_ + d + Lam ell).
- Substitute this. Every term is >= 0, and Lam ell > 0.

*Scope.*
- At Lam = 0 the quantity reduces to Rv d and can vanish (30 of 400 random instances).
- The same identity holds for an irreducible B of any rank, with Rv = lambda_PF(B V^{-1}). It was checked exactly on 150 rank-2 models.

## Theorem 2 (FA determinant law; the paper proves it only for SAIRS, and its Conclusions list the extension as open)
For every rank-one SIR-PH-FA model, any n, at the endemic point (R0 > 1):

    det J_ee = (-1)^n det V . Lam v0 (R0 - 1) = - det J_dfe.

*Proof.*
1. Order the variables as (i, s, r). Replace the s-row by the sum of all rows, which leaves the determinant unchanged.
   The column sums are -(delta + Lam 1) for the i-columns, -Lam for s and -Lam for r.
2. Subtract the r-column from the s-column. The lower-right 2x2 block now has determinant Lam v0.
3. Take the Schur complement: -V + alpha w, with w = b/Rv - lam Rv/(Lam v0)[(gr+Lam)(delta + Lam 1) + Lam a].
4. The matrix determinant lemma gives det = (-1)^n det V (1 - w.i0).
5. Theorem 1 and the normalisation turn this into Lam v0 (R0 - 1).
6. At the disease-free point the (s,r) block has determinant Lam v0 and the i-block is sd B - V, so
   det J_dfe = (-1)^n det V (1 - R0).

**Counterexample at rank 2.** Prop. p:ee item 2 (`SIR2.tex` l.48) is stated without "rank one". Its proof uses R_v
and Lemma l:R1, which are rank-one only, and that proof sits inside `\iffalse`.
- Instance: A = [[-3,1],[1,-3]], B = [[5,4],[4,5]], Lam = 1, delta = gr = gs = 0, so Rv = R0 = 3 exactly.
- Endemic point (s, i, r) = (1/3, (1/9, 1/9), 4/9).
- Exact values: det J_ee = 28, while -det J_dfe = 24.
- The law fails in 150 of 150 exact rank-2 models.
- The sign agrees in every case we looked at, so the index argument survives.

## Theorem 3 (IA half of the closing Remark of Section s:IA, "whether the endemic point must always exist")
The endemic points are s = 1/Rv, i = lam i0, r = (gs/Rv + lam alpha_)/(Lam + gr - lam d). They correspond to the roots
lam in (0, (Lam+gr)/d) of a convex quadratic Q, which satisfies:

    Q(0) = Lam(Lam+gr)(Rv - 1/sd)      > 0 iff R0 > 1
    Q(Lam/d) = -gr Rv Lam^2 ell / d     < 0 when gr > 0
    Q((Lam+gr)/d) = gr(gs + Rv alpha_ (Lam+gr)/d) >= 0

Since n' = (1-n)(Lam - delta.i) - (delta.i)(1.i), the set {n <= 1} is forward invariant, and an equilibrium has
n < 1 iff delta.i < Lam. For d > 0 and gr > 0:
- **R0 > 1:** there are exactly two endemic points with r > 0, and exactly ONE of them lies in {n <= 1}.
  The paper's admissibility test r_ee > 0 does not separate the two.
- **R0 < 1:** there is no endemic point in {n <= 1}.

For gr = 0 there is one root, with delta.i < Lam, iff R0 > 1. If d = 0, the IA model coincides with FA at equilibrium.
*Scope:* A irreducible. In the whole orthant there are two endemic points, not one.

## Remark 4 (gap in the Appendix proposition on the Sun-Hsieh model)
The proof evaluates p at i_c = min(1, Lam/delta) with a formula that is valid only at Lam/delta, so the case delta < Lam
is not covered.

*Repair.*
- f_SH is a cubic with roots -(gs+Lam)/(bi-delta) < 0 < v1/delta, v2/delta (both > Lam/delta).
- Its leading coefficient is positive, so it is unimodal on (0, Lam/delta).
- f(0) = 1, and f(Lam/delta) - R0 = gamma_e[gs(gamma+delta) + bi Lam gamma/delta]/((gs+Lam) v1 v2) > 0.

So there is exactly one feasible endemic point for every delta when R0 > 1, and none when R0 < 1. That second fact
rules out endemic points in the range R0 < 1 < Rv; it does not settle global stability.

*Paper typos found along the way.*
- The third root is printed as Lam/(bi-delta).
- The caption of Fig. pltSH has an extra factor Lam.
- Lemma l:id (`SAIR2.tex` l.6) prints (1 - R0) instead of (R0 - 1). Instance: R0 = 36/11, det J_ee = 25/4.

## Numerical evidence only (no proof)
- **FA local stability (Remark after Lemma 1):** 74,014 log-uniform SAIRS-FA samples with R0 > 1 were all stable,
  plus about 1,270 general rank-one models with n = 2..4.
- **Scaled SAIRS and scaled SEIRS (appendix conjecture):** exactly one feasible endemic point, always stable, in
  26,265 and 13,520 samples respectively.
- **IA:** the point in {n <= 1} was stable in 197 of 197 two-root cases on the latest exact run.

## Verification
- `certify.py <seed> <count>` asserts I1 (Theorem 1), I2 (Theorem 2) and I3 (the three values of Q) in exact
  rationals. The orchestrator re-ran it with seed 1 and count 1500: 1,368 models, all assertions passed.
- `rank2_det.py` reproduces the rank-2 counterexample exactly: 28 vs 24.
- An independent contradicter rebuilt the models from the LaTeX with its own exact code and confirmed every identity.
  Its instance counts: 1,500 for Theorem 1; 199 for Theorem 2 at rank one and 150 at rank 2; 383 + 348 for Theorem 3;
  5,000 + 356 for Remark 4.
