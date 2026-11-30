# Formal coverage and replay

The main theorems in `Proof.lean` are `ThreeMachineFlowShop.exact_deadline_scan`
and `ThreeMachineFlowShop.exact_minimization`. For every nonnegative integral
operation-duration bound, one fixed table program decides the existence of a
feasible schedule at every nonnegative integral deadline. The input may have
arbitrary real start times and nonnegative integral operation durations. Operations on one
machine are endpoint-separated, which lets a zero-duration operation share
an endpoint with another operation. The
theorem treats occurrences as a list, so repeated job types and empty inputs
are included. The program's table-probe cost is at most a fixed parameter-only
budget times one plus the canonical binary width of the deadline and
multiplicity summary.

The zero-time convention matters. If a zero-duration operation were
allowed inside another operation, jobs (0,2,0) and (1,0,1) could finish
by time 2. Run the first job on B from 0 to 2 and the second on A from
0 to 1 and C from 1 to 2. The second job's zero-time B operation occurs
at time 1. Endpoint separation either places that zero-time operation at
or after time 2 or delays the first job's B start to at least time 1.
The optimum with endpoint separation is 3.

`FlowScheduleRunner.native_cases_exact` proves that the three actual finite
graphs encode the guarded path criteria. The proof interprets their private
instruction chains as exact counter paths, reconstructs balanced grammar
derivations from production inventories, splits on connected finite
supports, and combines the three resulting affine recognizers. The binary
runner includes all-zero closure for witness digits beyond the input width.
These are all unbounded symbolic theorems.

The theorem quantifies over the finite program for each parameter. The
written proof and the Python implementation give the uniform construction of
the tables, binary-multiplicity support and minimization by binary search.
Integer extraction and job counting take polynomial time before the formal
table scan. Exact regression checks exercise the Python implementation.
Lean checks the table-based mathematical algorithm and its decision theorem.
The Python interpreter and optional Z3 implementation are outside that
formal claim.

Reproduce the Lean proof with the repository Lean verifier and the pinned
Lean/Mathlib project. The submission file imports only Lean and Mathlib and
has no local Lean dependencies. See `COMPILER.md` for commands to replay
the independent Python evidence.

The repository verifier accepts Proof.lean after compilation and an audit of 2,012 declarations. Only propext, Classical.choice and Quot.sound occur.
