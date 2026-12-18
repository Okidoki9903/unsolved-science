# The sharp graceful-degradation constant of PSPJF is 1.1699...

**Question answered.** Mitzenmacher and Shahout (Section 2.3, "Open Questions", first bullet) ask:
"Can we tighten the various bounds of [83], in particular improving the constants C related to graceful
degradation?" [83] is Scully, Grosof and Mitzenmacher (ITCS 2022, arXiv:2110.00633v3). Its Theorem 9.1(b)
proves `E[T_PSJF-E] <= 1.5 (α/β) E[T_SRPT]` (PSJF-E is the PSPJF of the survey), and its footnote 6 says no
tight example is known, the largest known PSJF/SRPT ratio being about 1.125.

**Result.** The best possible constant for PSPJF is exactly

    C* = sup_{0<ρ<1} [ρ + (1-ρ) ln(1/(1-ρ))] / [ρ(2-ρ)],     1.1699 < C* <= 1.17

(numerically 1.169930, attained near ρ = 0.766). So 1.5 improves to C*, and no smaller constant works.

## Proof

`ρ(x)` is the load of jobs of size at most `x`, and `q(t,u) = (1-ρ(u))/(1-ρ(t))`.

1. **Two kernels** (`psjf_rep`, `srpt_rep`). With `T[φ] = ∫_{u>0} u^-2 ∫_{0<t<u} φ(q(t,u)) dt du`,

       2 λ E[T_PSJF] = T[1/q - 1 + ln(1/q)],      2 λ E[T_SRPT] = T[1/q - q].

   Both follow from the standard formulas by two layer-cake steps (`y = ∫_0^y dt`, `1/x = ∫_x^∞ du/u²`) and the
   change of variables `r = ρ(x)`.
2. **Pointwise comparison** (`kernel_le`). The ratio of the kernels at `q = 1-ρ` is `κ(ρ)`, hence at most C*.
3. **Estimates** (`V_eq`, `AZ_snd_le`, `V_snd_le`). A direct proof that PSPJF costs at most `α/β` times PSJF.
   The residence terms agree exactly, both being `ln(1/(1-ρ))/λ`.
4. **Sharpness** (`sharp`). Sizes and estimates independent and uniform on `[1,1+e]`, total load ρ. This has a
   joint density and `(1/(1+e), 1+e)`-bounded estimates. As `e → 0` the ratio tends to `κ(ρ)`.
5. **Numerics** (`Cstar_bounds`). Rational bounds on logarithms; no floating point.

Final statement: `PSPJF.main : IsLeast {C | IsGracefulConstant C} Cstar ∧ 1.1699 < Cstar ∧ Cstar ≤ 1.17`.

## Scope and assumptions

- The model is that of [83], Section 2: Poisson arrivals, i.i.d. (size, estimate) pairs with a joint density,
  `βs <= z <= αs`, load below 1. No moment assumption is made; `E[S²] = ∞` is allowed. `meanSRPT_lt_top` proves
  the right-hand side is always finite, so the bound is never vacuous.
- `meanPSPJF` and `meanSRPT` are **defined** by the standard M/G/1 formulas (preemptive priority by estimated
  size; Schrage-Miller for SRPT). The derivation of those formulas from the queueing process is classical
  (Schrage-Miller 1966; SOAP) and is not formalized.
- Addressed: the PSPJF constant of [83]. Not addressed: the 3.5 of SRPT-B (the survey's "SPRPT with bounce"),
  algorithms beyond rank-based policies, other performance measures, and the survey's other questions.
- The joint-density assumption is the source's. For atomic laws with FCFS tie-breaking, see its Appendix A.
- Prior work: the 1.5 is due to Wierman, Harchol-Balter and Osogami (2005). Web searches on 2026-11-30 found no
  earlier improvement; that is not proof that none exists.

Check: `python tools/lean_check.py Solution.lean` (Lean 4.36.0, Mathlib v4.36.0).
