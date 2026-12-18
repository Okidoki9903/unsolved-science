# How far apart must readings be allowed to move?

On the same 48 Lausanne participant-days and 4,496 original pairs, **every day first allowed a different complete pairing at 19 or 20 minutes**. A different pairing first reduced the glucose discrepancy after a median of **19 minutes**, with a range of **19–124 minutes**. Reaching the best unrestricted agreement required a median of **525 minutes (8 h 45 min)**, with a range of **19–1,174 minutes**. Only one day reached that optimum within an hour, and two days within two hours. These are limits on the time difference of any new pair under a within-day bijection. The measurements alone cannot identify a physiological lag. [Prespecified follow-up](./windows-protocol.md) · [Original paired cohort](./README.md) · [Primary source](https://doi.org/10.1016/j.crmeth.2023.100545)

| Maximum separation of reassigned pairs | Mean absolute difference (mmol/L) | Fraction of original gap | Days with an alternative pairing | Days with a smaller gap | Days attaining unrestricted minimum |
|---|---:|---:|---:|---:|---:|
| 15 minutes | 0.35986 | 100.00% | 0 | 0 | 0 |
| 30 minutes | 0.34707 | 96.45% | 48 | 46 | 1 |
| 60 minutes | 0.32190 | 89.45% | 48 | 47 | 1 |
| 120 minutes | 0.30303 | 84.21% | 48 | 47 | 2 |
| Unrestricted within day | 0.26703 | 74.20% | 48 | 48 | 48 |

Means give equal weight to each participant and equal weight to each of their qualifying days. Threshold medians and ranges give each day one vote. Every row uses the same fixed observations and the same native clock separation. Allowing intermediate windows can change the mathematical optimum even though the two physical sensors and their readings stay fixed. In particular, the 15-minute clock constraint was binding on all 48 days. [Aggregate results and daily digest](./window-results.json)

## Certification

Order the selected times on each device. The maximum separation of their order-preserving pairing is the smallest radius at which any complete assignment exists. To see this, uncrossing two inverted partners of sorted times cannot increase the larger of their two absolute separations. Repeated uncrossing produces the order-preserving assignment. Above this radius, every nonidentity permutation crosses some cut between two adjacent ranks in both directions. If two crossing edges fit the time window, monotonicity of the timestamps and feasibility of the original pairing imply that the two adjacent cross-edges fit as well. Conversely, exchanging those adjacent partners gives a different complete assignment. This proves the adjacent-swap test used to compute the first possible change. The independent code checked it at the nominated minute and its predecessor by looking for a directed cycle in the allowed-pair graph. [Computation](./windows.py) · [Graph check](./verify_windows.py)

Increasing the radius can only decrease the minimum absolute glucose cost. The primary solver searched the finite set of observed time separations using sparse assignments, with matching integer primal and dual objectives. The independent code decoded the Zenodo clocks, reconstructed the initial chronological matching with a separate dynamic program, solved dense assignments, and checked strict improvement both at the first improving minute and the minute before it. Both methods reproduced all 192 costs at the four prespecified windows. [Independent results](./window-verification.json)

For the unrestricted optimum, place the two integer glucose samples on the same one-dimensional grid in tenths of a mmol/L. At each threshold let the transport potential change by minus the sign of the difference in cumulative counts. This potential is 1-Lipschitz and its dual objective equals the sum of the absolute cumulative-count differences, the unrestricted assignment cost. Every edge of an optimum must have zero dual slack. On each of the 48 days the independent code found a full matching consisting of such edges at the reported radius. One minute below it, a set of left vertices had fewer right neighbors than its cardinality. Hall's theorem rules out a full matching in that smaller graph. Thus the threshold is necessary as well as sufficient for these observations. [Prior finite-window method](../damiano-2013/displacement.md) · [Runnable certificate](./verify_windows.py)

## Replay

Use the data and environment from the [Lausanne reproduction instructions](./README.md). The two comparisons check byte-for-byte agreement with the published outputs.

```sh
python windows.py raw results.json > window-replay.json
python verify_windows.py raw lausanne.zip window-replay.json > window-check.json
cmp window-replay.json window-results.json
cmp window-check.json window-verification.json
```
