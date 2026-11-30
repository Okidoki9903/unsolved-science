# Two-server SRPT can incur a total flow-time gap that grows with the number of arriving pairs

The source credits Schrage (1968) with showing that SRPT minimizes mean response time in the single-server setting. The two-server arrival trace and policy comparison below are constructed for this analysis.

Use two unit-speed servers and start empty. Measure time from the first arrival. Jobs A, B, and C arrive at times 0, 0.1, and 0.2 with processing requirements 1, 1, and 2. For i = 1,…,N, unit jobs P_i and Q_i arrive at times i + 1.3 + (i − 1)/(10N) and i + 1.4 + (i − 1)/(10N), respectively. There are no further arrivals before the system drains.

Under SRPT, A and B finish at 1 and 1.1. C starts at 1 and finishes at 3. Each P_i starts on arrival, and each Q_i starts at i + 2 and finishes at i + 3. Thus A, B, and C contribute 4.8 total flow-time units, while pair i contributes 2.6 − (i − 1)/(10N).

The competing preemptive policy prioritizes larger original processing requirements and breaks ties by arrival order. C preempts B at 0.2. A finishes at 1, B at 1.9, and C at 2.2. Every later unit job starts on arrival. The initial jobs contribute 4.8 total flow-time units and each pair contributes 2. For N = 10, SRPT totals 4.8 + 26 − 0.45 = 30.35 and the competing policy totals 4.8 + 20 = 24.8.

At time 1.5, SRPT has one job in the system and the competing policy has two. At time 2.25, SRPT has one and the competing policy has zero. The first comparison rules out pointwise dominance by the competing policy on this trace. The second rules out pointwise dominance by SRPT, and the total flow times rule out pathwise flow-time optimality for SRPT.

This is a constructed finite-horizon witness. For each fixed N, sufficiently small perturbations preserve the strict priority comparisons at arrivals, the two queue-length comparisons, and the positive flow-time gap. The corresponding arrival windows have positive probability for a positive-rate Poisson process when the service distribution assigns positive mass to both 1 and 2 and the system starts empty. The witness addresses pathwise comparisons only. It gives no ranking of expected response times under medium load.

### Arithmetic replay

Each row compares two exact rational expressions.

| Calculation | Comparison | Common value |
|---|---|---|
| `4.8+2*10` | `24.8` | `124/5` |
| `(0+1+2+3+4+5+6+7+8+9)/100` | `0.45` | `9/20` |
| `4.8+2.6*10-0.45` | `30.35` | `607/20` |
| `30.35-24.8` | `5.55` | `111/20` |

### Evidence locations

- Author summary search phrase “SRPT was shown to minimize mean response time”.
- Author summary search phrase “these results are only known for single-server systems”.

[Catalog source](https://doi.org/10.1287/stsy.2019.0042)
