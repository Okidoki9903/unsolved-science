# Equal first two moments, 2.5x different waiting time

The abstract says queueing research for semiconductor manufacturing has refined inputs mainly in the first moment (averages) and second moment (variations). It says classical theory has performed unsatisfactorily in practice, and it proposes relaxing the independence assumptions of classical queueing theory. The paper's own proposed solution is not in the supplied text.

In this constructed example, one FIFO server receives a job every time unit. Service times are 2/5 and 7/5, each for half the jobs, giving a mean of 9/10, a variance of 1/4, and utilization of 0.9. The service order repeats in runs of k short jobs followed by k long jobs. Applying W_next = max(0, W + S − 1) gives the following steady-state waits in job order. For k = 1, the waits are (2/5, 0), with mean 1/5. For k = 2, they are (4/5, 1/5, 0, 2/5), with mean 7/20. For k = 3, they are (6/5, 3/5, 0, 0, 2/5, 4/5), with mean 1/2. The service mean, service variance, and interarrival times are identical in all three cases. A prediction of 1/5 passes an exact mean-wait check for k = 1 and fails it for k = 2 and k = 3, despite the identical inputs. Any prediction based only on those inputs can be exact for at most one of the three sequences. Kingman's heavy-traffic approximation uses utilization 0.9, squared interarrival coefficient of variation 0, and squared service coefficient of variation 25/81, giving 5/4 in each case. Changing the order alone produces a factor of 5/2 between the largest and smallest exact mean waits.

The calculation covers a constructed single-server FIFO queue with deterministic arrivals and periodic service. It shows how serial dependence in service times can change mean waiting time even when the entire marginal service-time distribution is fixed. Separate evidence would be needed to establish the prevalence or importance of this effect in semiconductor fabs or to evaluate the survey's proposed model.

### Arithmetic replay

Each row compares two exact rational expressions.

| Calculation | Comparison | Common value |
|---|---|---|
| `(2/5 + 7/5)/2` | `9/10` | `9/10` |
| `((2/5 - 9/10)*(2/5 - 9/10) + (7/5 - 9/10)*(7/5 - 9/10))/2` | `1/4` | `1/4` |
| `(2/5 + 0)/2` | `1/5` | `1/5` |
| `(4/5 + 1/5 + 0 + 2/5)/4` | `7/20` | `7/20` |
| `(6/5 + 3/5 + 0 + 0 + 2/5 + 4/5)/6` | `1/2` | `1/2` |
| `((9/10)/(1 - 9/10)) * ((0 + (1/4)/(81/100))/2) * (9/10)` | `5/4` | `5/4` |
| `(1/2)/(1/5)` | `5/2` | `5/2` |

### Evidence locations

- Author summary search phrase “relaxing the independent assumptions in the classical queueing theory”.
- Author summary search phrase “in the first moment (averages) and the second moment”.

[Catalog source](https://doi.org/10.1109/tase.2007.906348)
