# Stale shortest-queue routing can alternate between servers and create avoidable waits

The opening extract specifies parallel queues with infinite buffers, first-come, first-served service, and one stream of jobs routed on arrival. It identifies messaging and routing delays as the problem. Its cited optimality results concern shortest-queue routing with current information. The periodic snapshot rule, fluid orbit, and job trace below are constructed for this contribution.

In the fluid model, two unit-rate servers receive total arrival rate λ = 2ρ, with 1 < λ < 2. At times kT the dispatcher refreshes its queue information. Until the next refresh it sends all arrivals to the queue that was shorter at the refresh. Start with fluid backlogs 0 and a = (λ−1)T. During the interval the first queue rises linearly to a, and the second drains in time a and then idles. The states swap at the next refresh. The average total backlog is (aT/2 + a²/2)/T = λ(λ−1)T/2. At ρ = 3/4 and T = 1 this is 3/8. Equal splitting sends λ/2 < 1 to each server, so from the same initial state any backlog drains and the long-run average is zero.

For a discrete paired test, start both queues empty. Use infinite buffers, first-come, first-served service, job sizes of one, unit-rate servers, and snapshots at integer times. A single dispatcher routes each job on arrival. In every two-time-unit block, jobs arrive at offsets 1/4, 3/4, and 5/4. Process departures before simultaneous arrivals. Stale shortest-queue routing breaks snapshot ties in favor of queue 1. At each even snapshot the queue lengths are tied. The first two jobs go to queue 1, and the third goes to queue 2 after the odd snapshot. Their waits are 0, 1/2, and 0, giving a mean wait of 1/6. Round robin on the same arrivals and job sizes uses no information beyond what the same snapshot schedule supplies. Consecutive jobs assigned to either server are at least one time unit apart, so all waits are zero. The trace therefore rejects the claim that stale shortest-queue routing preserves zero waiting whenever a policy under the same information constraint can achieve it.

The fluid calculation establishes existence of the stated two-server orbit. The deterministic trace establishes a failure on one admissible input. Neither result estimates stochastic mean waiting or resolves a delayed idle-report threshold.

### Arithmetic replay

Each row compares two exact rational expressions.

| Calculation | Comparison | Common value |
|---|---|---|
| `1/4+1/8` | `3/8` | `3/8` |
| `(3/2)*(3/2-1)/2` | `3/8` | `3/8` |
| `2-3/2` | `1/2` | `1/2` |
| `(0+1/2+0)/3` | `1/6` | `1/6` |

### Evidence locations

- Author summary search phrase “a single stream of incoming jobs that are routed by a dispatcher upon arrival”.
- Author summary search phrase “in the presence of messaging and/or routing delays”.

[Catalog source](https://doi.org/10.1287/stsy.2019.0045)
