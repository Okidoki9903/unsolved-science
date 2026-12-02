# Exact width for privately flagged weight-six extraction

Let $m$ be the group order. The five-block code has $5m$ data qubits and $4m$ weight-six check measurements per round. Each check uses one syndrome meter, six data CNOTs and two CNOTs to each of two private flags. Each single-flag readout is recorded. We require the generator-local zero-flag property from [PR #3925](https://github.com/Okidoki9903/unsolved-science/pull/3925). If neither flag is raised, a check with $v$ local faults must have a representative of each data Pauli sector of weight at most $v$ modulo its own generator.

The CNOTs fall in a common window of at most $D$ unit clocks. Preparation and readout each occupy their wire for one full clock. For a wire whose first and last CNOTs are at $a,b$, its shortest occupancy interval is the closed interval $[a-1,b+1]$. It may be reused in a different role after its readout has finished. Single-qubit operations may coincide with CNOTs on disjoint wires. A window with CNOT clocks 1 through $D$ has $D+2$ clocks from earliest preparation to latest readout when both ends of the window are used. The data remain live throughout the round.

| CNOT clock budget $D$ | Minimum ancillary wires | Minimum total wires |
|---|---:|---:|
| 10–15 | $12m$ | $17m$ |
| 16–17 | $10m$ | $15m$ |
| 18–19 | $8m$ | $13m$ |
| 20 | $6m$ | $11m$ |

## Lower bound with independent timings for every check

Order a check's CNOTs as $t_1<\cdots<t_{10}$. Label the first flag A and the other B. Of 630 possible contact words, 444 fail the local property with one fault and 182 more fail with two. The four survivors open A at gate 1 or 2 and close A at 7. They open B at gate 4 and close B at 9 or 10. The standalone checker reproduces the count by enumerating projected gate faults, wire flips, and pairs of distinct fault locations. Three or more faults always cover the reduced spreading weight of a six-site check.

Write $t_j=j+\delta_j$. The delays are nondecreasing from 0 or more to at most $D-10$. Put $s=\delta_4$. The three wires must occupy at least the following common translate of closed intervals:
$$
s+[0,11],\quad s+[1,8],\quad s+[3,10].
$$
For example, $t_2\le 2+s$, $t_7\ge7+s$, so A covers $[1+s,8+s]$. The meter and B follow by the same inequalities. Extra gaps or longer allocations preserve this containment. Each row and each group coordinate may have a different $s$.

Let $P(t)$ count the three displayed intervals containing $t$ before translation. Weight selected clocks by nonnegative integers $a_t$. Peak ancillary occupancy is at least the total weighted occupancy divided by $\sum_t a_t$. A single row contributes at least the minimum weighted value over the $D-9$ shifts $0\le s\le D-10$. These witnesses give the displayed lower bounds after multiplication by $4m$.

| $D$ | Clock weights | Minimum weighted occupancy per row |
|---|---|---:|
| 10–15 | clock 8, weight 1 | 3 |
| 16–17 | clocks 8 and 10, weight 1 each | 5/2 |
| 18–19 | clock 10, weight 1 | 2 |
| 20 | clocks 4, 10, 16 with weights 3, 6, 5 | 3/2 |

For the last row the eleven values of $3P(4-s)+6P(10-s)+5P(16-s)$ are 21, 21, 24, 24, 21, 23, 28, 28, 27, 27, 21. The weights sum to 14.

## Attainment

The prior ten-clock calendar supplies the first plateau. For the remaining plateaus use one fixed collection of four row calendars and start the Z rows 6, 8 or 10 clocks after the X rows. The two X row types use four distinct V clocks. The two Z row types do likewise. On each shared data block the last X data contact precedes the first Z contact even at lag six. Cross-sector gates that occur in the opposite order have disjoint operands, so the round implements conventional all-X then all-Z extraction. Each row retains the certified local word `DADBDDADBD`.

For each group coordinate, assign its twelve private meter and flag intervals to a shared bank pool. Process them in start-clock order and reuse a bank only when its previous inclusive interval ends strictly before the new one starts. A new bank is needed exactly when all earlier banks are occupied at the new start. The resulting bank counts are 10, 8 and 6. Replicating each bank across $m$ coordinates gives the stated widths. This construction permits a freshly reset wire to change roles or basis between gadgets.

## Gate-endpoint comparison

If preparations and readouts instead occur instantaneously between CNOT clocks, the three minimum intervals become $s+[1,10]$, $s+[2,7]$, and $s+[4,9]$. The exact total widths in this separate model are $17m$ for $D=10$–13, $15m$ for $D=14$–15, $13m$ for $D=16$–17, and $11m$ for $D=18$–20. The 14-clock witness uses temporal path cancellation. The other nontrivial plateaus admit all-X-before-all-Z ordering on each shared data wire. These bounds concern this locally certified direct-contact two-flag architecture. Other measurement gadgets and fault criteria change the optimization problem.

Run `python3 width_certificates.py --out width_certificates.json` for all layer weights, every shift sum, explicit group-independent calendars, corner-by-corner transfer checks and inclusive bank assignments.
