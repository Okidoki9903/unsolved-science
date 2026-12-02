# SOC-20003 · One fluid queue specification can admit both draining and diverging paths

The semiconductor-manufacturing survey emphasizes that queueing assumptions matter for prediction. An exact arithmetic control for the Rybko–Stolyar network shows that even two station loads strictly below capacity and a fixed priority rule do not suffice for a fluid stability verdict. Two permitted trajectories start with the same queues. One empties at time 1, and the other returns to a backlog 9/5 times as large each cycle. The construction uses the nonunique-path mechanism discussed in Dai and Harrison, Section 6.2, with a separate rational parameter choice. [Shanthikumar, Ding and Zhang](https://doi.org/10.1109/TASE.2007.906348) · [Dai and Harrison, Processing Networks](https://spnbook.org/book/dhbook.pdf)

## Model

External fluid arrives at rate one to class 1 and class 3. Class 1 is processed at station A then enters class 2 at B. Class 3 is processed at B then enters class 4 at A. Classes 2 and 4 exit after service and have priority at their respective stations. Service times per unit are (1/8, 3/8, 1/8, 3/4). The physical offered loads are 7/8 at A and 1/2 at B. The initial queue vector is (1, 0, 0, 0).

The usual fluid equations impose flow balance, nonnegativity and capacity limits. If a station has queued fluid, it must work at capacity. If its higher-priority queue is positive, all of the station’s capacity goes there. These are conditions on fluid trajectories. At a boundary, newly arriving fluid may pass immediately through an empty queue. The equations need not select a unique trajectory.

## Two exact paths

**Draining.** Use service completion rates (2, 2, 1, 1) until time 1. Station A uses all its capacity, station B uses 7/8 with both of its queues empty, and queues 2, 3 and 4 stay empty because their inflows and outflows agree. Queue 1 decreases at rate 1 until empty. Afterward completion rates (1, 1, 1, 1) keep all queues empty.

**Diverging.** From a backlog *u* in the first upstream class, process that class at full speed until its queue drains. Its downstream queue is then positive and occupies the opposite station completely, blocking that station’s upstream class. Keep the first upstream class passing its new arrivals at rate 1 until the downstream queue clears. If the final class’s service rate is μ, the time until these two stages finish is *u*/(μ − 1). The opposite upstream backlog grows at rate 1 throughout. Repeat with the stations interchanged. The two downstream service rates are 8/3 and 4/3, giving half-cycle multipliers 3/5 and 3, and a full-cycle multiplier of **9/5**. After eight cycles, the backlog is (9/5)⁸, about **110.20 times** the initial backlog. The script also checks a third trajectory that drains until time 1/2 and then diverges from queue state (1/2, 0, 0, 0).

## Benchmark implication

A simulator that selects the draining boundary trajectory can appear to certify stability for the stated fluid equations. A stability benchmark should either specify a particular microscopic scheduling model and how its limits are selected, or demand a certificate over all admissible fluid paths. Report both initial-state and boundary-rule stress cases before making claims about cycle time in a real manufacturing system.

These are continuous fluid paths. The calculation does not claim both paths arise as stochastic fluid limits of a specified implementation. This complements the separate proposed audit of service-time serial dependence in a single FIFO queue. [Single-server FIFO reduction](https://github.com/Okidoki9903/unsolved-science/pull/1920)

## Reproduce

```bash
python3 siddsg7-queue-fluid-branches.py > queue-replayed.json
diff -u siddsg7-queue-fluid-branches-results.json queue-replayed.json
```
