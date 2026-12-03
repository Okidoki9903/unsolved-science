# Repeated extraction on eleven physical banks

Write $n=5m$ for the number of data qubits. There are $4m$ checks per round. Both calendars use $6m$ ancillary wires, hence $11m$ wires in total. Preparation, CNOT and destructive readout each take one clock. Different wires can perform different operations during the same clock. Each fresh meter and each of its two private flag parities occupies its wire continuously from reset through readout, including both endpoints. A measured wire can be reset for another role starting the following clock. All unused wires are available for reuse. The gate and fault model uses the local zero-flag weight certificate from [PR #3925](https://github.com/Okidoki9903/unsolved-science/pull/3925).

The **span** $H$ is the length of the inclusive CNOT window assigned to one round. At start time $rP$ for round $r$, all ten CNOTs of each of its checks must lie between clocks $rP+1$ and $rP+H$, inclusive. The **initiation interval** $P$ is the integer spacing between round starts. Preparation can begin at the start clock and the final readout is at most one clock after the window. Counts exclude data preparation before the first round and terminal data measurement after the last round.

| Calendar | CNOT span $H$ | First reset to last readout | Initiation interval $P$ | Clocks for four rounds |
|---|---:|---:|---:|---:|
| [p20.json](p20.json) | 20 | 22 | 20 | 82 |
| [p19.json](p19.json) | 21 | 23 | 19 | 80 |

## Lower bounds

For the local certificate, any $s$ faults that leave both private flags zero must give a spreading data component of weight at most $s$ modulo the measured six-site row. Six distinct data CNOTs and four flag CNOTs on one meter produce 630 orders up to renaming the two flags. The replay propagates meter-only, endpoint-only, and joint Pauli components at all CNOTs. It includes independent flag readout flips. It tests every one- and two-fault signature. The reduced weight is at most three for three or more faults. The four accepted orders are `ADDBDDADBD`, `ADDBDDADDB`, `DADBDDADBD` and `DADBDDADDB`. Here `D` stands for the next data gate, and `A` and `B` denote the two private flags.

In every accepted order, closed gate intervals $[1,10]$, $[2,7]$, $[4,9]$ in *operation index* are contained in the lifetimes of the meter, A, and B respectively. Let the actual CNOT clocks of a row, measured relative to the round start, be $t_j=j+d_j$ for $1\le j\le10$. Strictly increasing clocks give $0\le d_1\le\cdots\le d_{10}\le H-10$. Each of these three intervals crosses operation four. Translating all three by $s=d_4$ therefore places them inside the corresponding actual intervals. The required reset and readout add one clock at either end. Earlier preparation or later readout can only lengthen the occupancy. A reset within an open parity interval would erase that private record. A completed record can release its wire, as in the construction.

The physical occupancy of one check consequently dominates a translate of

$$q=(1,2,2,3,3,3,3,3,3,2,2,1),$$

indexed by clocks 0 through 11 and zero elsewhere. This counts twelve meter-wire clocks and eight wire-clocks for each of two flags. Each round needs at least $28\cdot4m=112m$ ancillary wire-clocks. With $6m$ wires, sustained extraction at an integer initiation interval requires $P\ge\lceil112/6\rceil=19$, for any fixed bound on the per-round latency.

**At $H=20$, any two complete rounds require start times at least 20 clocks apart.** Translate their starts to 0 and $P$. For $P\le15$, the two rounds require at least $224m$ ancillary wire-clocks, exceeding the $6m(P+22)$ available. For $P=16,17,18,19$, use the finite clock multisets in the table below. A clock listed twice counts twice in both demand and capacity. Since $H=20$, a check's pulse can begin at any shift $s$ from 0 to 10 relative to its round start. For each round and each shift, sum its pulse over the listed clocks. The minimum for either round is $a$, determined by eleven integer sums per round. The $8m$ checks together therefore require at least $8ma$ sampled wire-clocks. In all four cases this exceeds $6m$ times the number of sampled clocks.

| Gap $P$ | Sample clocks, with multiplicity | $a$ | Required per $m$ | Available per $m$ |
|---|---|---:|---:|---:|
| 16 | 5, 10, 16, 21, 27, 32 | 5 | 40 | 36 |
| 17 | 7, 11, 19, 27, 31 | 4 | 32 | 30 |
| 18 | 3, 10, 10, 11, 18, 21, 28, 29, 29, 36 | 8 | 64 | 60 |
| 19 | 10, 10, 20, 30, 30 | 4 | 32 | 30 |

Every check can choose its own clock offset, gate permutation and idle placement in each round. Applying the bound to each adjacent pair also covers nonperiodic start times. Other rounds only increase the demand on the same wires.

## Calendars and checks

Every local word is `DADBDDADBD`. The four row types are X0, X1, Z0 and Z1. Their clock offsets are $0,0,10,10$ for period 20, and $0,1,9,11$ for period 19. The JSON files specify both contacts on every incident block and on each flag. The replay checks that all contacts at each data block have distinct times modulo $P$, that every X contact in round $r$ precedes every Z contact in round $r$, and that every such Z contact precedes every X contact in round $r+1$. The statement holds on all translated copies of each block. After labeling each reset-to-read interval as a fresh ancilla, the remaining interleavings are on disjoint wires or mutually commuting same-type CNOTs. Thus the ideal extraction records agree with serial X then Z extraction in every round.

The corresponding physical interval loads peak at six banks. For any finite sequence of rounds, greedy coloring of the closed reset-to-read intervals uses at most those six banks. Two jobs receive the same physical wire only if the earlier readout strictly precedes the later reset. Each measured flag retains its own recorded detector. A spreading data error entering a foreign meter stops in its nonspreading component. Destructive readout followed by fresh reset cuts ancillary propagation between uses. These are the conditions of the finite-distance argument from PR #3925. For a complete set of logical observables, each positive number of complete rounds preserves the same directional circuit distances as the code’s directional distances, under that Pauli fault model.

For $R$ complete rounds the total extraction interval is $(R-1)P+H+2$ clocks, including startup and flush. Both pipelines take 42 clocks for two rounds. The period-19 calendar realizes the integer throughput bound with one more clock of single-round latency. The period-20 calendar realizes the finite-$R$ bound at the shorter span. These bounds concern one meter per check, two independently read private flags, single-clock preparations and readouts, and the uniform local certificate. A shared flag parity or a different measurement gadget would require its own resource analysis.

Run `python3 verify_pipeline.py` beside the two JSON files. The replay uses the Python standard library. It publishes the exact dual sampling costs, per-block ordering inequalities, cyclic occupancy profiles, and finite interval allocations for one, two, four and one hundred rounds in [pipeline_receipt.json](pipeline_receipt.json).
