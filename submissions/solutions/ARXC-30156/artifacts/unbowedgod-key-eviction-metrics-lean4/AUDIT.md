# Audit of ARXC-30156: the benchmark has no baseline and degenerate metrics

## The entry

The catalog asks for a "reproducible simulation or fixed-seed benchmark container objectively beating the
public baseline". The source (arXiv:2105.12613v1) is a survey of iOS and Android security with
recommendations; it has no benchmark, no baseline and no metric. The recommendations with a parameter to optimize are the
eviction of file keys and the promotion of data to Complete Protection "if unused during device lock"
(Section 3.5), said to protect users "without interrupting the user experience".

## What fails, with Lean witnesses (`LockMetrics.lean`)

A trace is a list of idle periods of a key, each ending with a use while locked or with an unlock.

1. `evict_at_once_optimal`. If only exposure is measured, the constant policy "evict at once" is optimal on
   every trace.
2. `never_evict_optimal`. If only interruptions are measured, the constant policy "never evict" is.
3. `no_policy_attains_both`. No policy attains both optima, already on one use.
4. `interrupts_of_evicts`, `never_evicts_of_no_interruption`, `promotion_can_fail`. "Without interrupting the
   user experience" cannot be guaranteed by anything that ever evicts or promotes; a policy that interrupts
   nobody never evicts.
5. `not_competitive`. Even with a rate of exchange R > 0 the answer depends on a convention that the source does
   not fix: if fetching a key again after an unlock is free, no policy is within any finite factor of the
   offline optimum. If it costs R, the optimal factors are known (companion reduction in this folder).

So a constant policy "objectively beats" any baseline in a one-sided metric, and in a two-sided one the result
is decided by conventions that the entry leaves open.

## Relation to other audits

The open pull request #1665 (phase-shift-lab) reports the truncated statement, the missing single problem and
the subfield. This audit concerns the verification criterion and the metrics, with machine-checked witnesses.

## Check

    python tools/lean_check.py submissions/solutions/ARXC-30156/artifacts/unbowedgod-key-eviction-metrics-lean4/LockMetrics.lean
