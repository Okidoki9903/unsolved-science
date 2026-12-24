# Occupancy, throughput and time-to-bed metrics cannot tell throughput-bound from boarding-bound emergency departments

Constructed illustration, not source data. Both departments have 20 treatment beds and 6 arrivals per hour, with the queue never empty. Department A has no boarders and a 4-hour in-bed treatment time, so it completes 20/4 = 5 patients per hour. Department B has 10 beds held by boarders for the whole observation window and a 2-hour treatment time on the other 10 beds, so it also completes 10/2 = 5 per hour. Both show 20 of 20 beds occupied, 5 patients treated per hour, and a queue growing by 6 - 5 = 1 patient per hour, so time-to-bed is identical.

Now apply an output-side intervention that releases every boarded bed. In A nothing changes: capacity stays at 5 per hour and the queue keeps growing by 1 per hour. In B all 20 beds become active at 2 hours each, capacity becomes 20/2 = 10 per hour, and the queue clears. The same intervention is a null result in one world and a doubling of capacity in the other, although the two worlds matched beforehand on occupancy, patients treated per hour, queue growth and time-to-bed. They did not match on in-bed time per treated patient (4 hours versus 2 hours), so a benchmark that also scored per-patient length of stay could separate them. That is the same information as the split between treatment bed-hours and boarding bed-hours: 0 versus 10 boarded bed-hours per hour.

Source locator: the passage describing the three-process flow model and the following sentences on boarders. Scope limit: this is a deterministic, saturated-queue sketch. It shows non-identifiability of the bottleneck from the four listed metrics only, and says nothing about the real mix of causes in any actual department or about which intervention is preferable.

## Proposed acceptance rule

Accept a benchmark result only if (1) the simulator logs boarding bed-hours separately from active-treatment bed-hours, alongside the arrival rate; (2) the submission declares which of the three processes it acts on; and (3) the gain over baseline is reported at two or more pre-declared boarding fractions, including zero and the calibrated value. A claim is scoped to the boarding fractions at which it was shown, and a result reported only on pooled occupancy or wait metrics is marked non-identified.

## Exact checks

- `20/4 = 5`
- `10/2 = 5`
- `6-5 = 1`
- `20/2 = 10`

[Publication](https://doi.org/10.3389/femer.2023.1310474)
