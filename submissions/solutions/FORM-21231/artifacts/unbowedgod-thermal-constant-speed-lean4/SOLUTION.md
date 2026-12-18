# Fisher's Problems 1 and 2 for EDF and fixed priority: the least schedulable constant speed is optimal

Source: N. Fisher, "Power-Aware Real-Time Scheduling: Models, Open Problems, and Practical Considerations",
DagSemProc 10071.9 (2010), PDF page 3. Given a sporadic task system τ and scheduling algorithm A:

- **Problem 1.** Determine the function s minimizing peak system temperature subject to τ being A-schedulable.
- **Problem 2.** Given T_thresh, determine the function s minimizing energy consumption subject to τ being
  A-schedulable and the CPU temperature never exceeding T_thresh.

Power and cooling follow equations (2)-(9): `P = h s^γ + δΘ + ρ`, `Θ' = α s^γ - βΘ + σ`.

## Answer

| A | Optimal s (constant) | Lean |
|---|---|---|
| EDF, arbitrary deadlines | `S = sup_{L>0} dbf(L)/L` | `problem1_EDF`, `problem2_EDF` |
| Preemptive fixed priority, `D_i <= T_i` | `S = max_i min_{0<x<=D_i} rbf_i(x)/x` | `problem1_FP`, `problem2_FP` |

- Optimal peak temperature: `max(Θ(0), (α S^γ + σ)/β)`, the second term being the limiting temperature.
- Problem 2 is feasible **iff** `T_thresh` is at least that value. If so the same constant S is optimal: its average
  power converges to `h S^γ + δΘ_∞ + ρ`, and no feasible s has smaller lower-limit average power.
- `EDF_universally_optimal`: under **every** algorithm A, no schedulable s has a lower peak than EDF at S.
- `adaptive_lower`, `sEDF_eq_util`: even a speed function chosen with knowledge of the arrivals has peak at least
  that of constant speed `U = Σ C_i/T_i` on the synchronous periodic sequence, and `S_EDF = U` when `D_i >= T_i`.

## Proof

1. *Necessity.* For EDF every window of length L must receive `dbf(L)` (`demand_le`); for FP, from every instant some
   window of length `x <= D_i` must receive `rbf_i(x)` (`fp_nec`, using the completion time of the first job). The
   FP condition is not convex in s; `rate_of_windows` turns either condition into `∫_0^T s >= v(T-B)`.
2. *Thermal step.* The tangent line of `x^γ` gives `∫ s^γ >= v^γ T - O(1)`. The heat balance
   `β∫θ = ∫s^γ + θ(0) - θ(T)`, proved for locally integrable `s^γ` by absolutely continuous integration by parts,
   gives the peak and the energy bounds.
3. *Sufficiency.* A priority-driven schedule is constructed on every legal arrival sequence (`exists_schedule`), and
   every such schedule at constant speed S meets all deadlines (`edf_suff`, `fp_suff`).

Nothing about schedulability is assumed: arrivals, schedules, EDF and FP are defined from first principles.
`Schedulable` also requires that a schedule exists, so it is never vacuous. Admissible s need only be nonnegative with
s and s^γ locally integrable.

## Interpretation and limits

- s is a function of time fixed in advance, as in the source's equations (1)-(9). `adaptive_lower` covers
  workload-dependent s only through the utilization bound, which is tight for EDF when `D_i >= T_i`.
- "Given A" is answered for EDF and for preemptive fixed priority with constrained deadlines. For other A only the
  universal lower bound is proved; no closed form can be expected for an unspecified algorithm.
- The horizon is infinite (sporadic tasks release potentially infinite sequences), so "energy" is long-run average
  power, in the strong lower-limit sense stated above.
- `γ >= 1` is used. The source states `0 < γ <= 3`, but its equation (1), `P = C_ef V² s` with V nondecreasing in s,
  already forces `γ >= 1` (`gamma_ge_one`). The bound `γ <= 3` is not needed.
- Schedules are cumulative-service functions, which include time sharing. Preemption is free, as in Section 2.1.
- The practical constraints of Section 4 (finite speed sets, transition overheads, nonlinear runtimes, memory power)
  are outside Problems 1 and 2 and are not modelled.

## Prior work and credit

That constant speed is good for temperature is well known in special cases. Ahmed, Fisher, Wang and Thiele
("Thermal-Aware Periodic Resources") use the same EDF value `max dbf(t)/t` as an idealized baseline; Quan et al. report
constant-speed optimality for jobs sharing one deadline interval. No published proof of the EDF and FP statements
above was found in web searches on 2026-11-30. The individual tools (demand bounds, convexity, busy periods) are
classical; the claim is the complete solution of the stated problems for these algorithms, with a formal proof.

An independent spec audit of this problem is in open PR #1846; it fixes Problem 2 as target and is consistent with this.

Check: `python tools/lean_check.py Solution.lean` (Lean 4.36.0, Mathlib v4.36.0).
