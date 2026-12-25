# When can a wider window improve bilateral agreement in Lausanne?

The previous replay established that all 48 primary participant-days in the Lausanne Multi-Sensor Study allow only one complete matching at 15 minutes. This follow-up fixes the following calculations before looking at any longer window. The paper, repository and original result describe the two blinded sensors, original measurements and primary support. The Boston three-monitor work previously established a method for computing a least displacement. [Lausanne primary result](./README.md) · [Lausanne paper](https://doi.org/10.1016/j.crmeth.2023.100545) · [Boston method](../damiano-2013/displacement.md)

## Fixed observations

Reuse the original same-day, timestamp-only matching at 450 seconds, requiring 48 pairs per person-day. Check its 48-day, five-person, 4,496-pair support and its observed and unrestricted cohort endpoints against the published replay. Use absolute differences of the actual paired device timestamps. Preserve the selected observations of each device throughout. Report minutes because every original timestamp was recorded to the minute.

## Endpoints

1. For each day find the smallest window that allows a complete assignment different from the chronological assignment, the smallest window that strictly improves its absolute glucose cost, and the smallest window that attains the unrestricted daily minimum. If no improvement is possible, count that day explicitly. Compute daily medians and ranges of these three thresholds, and the number of days reaching the unrestricted minimum within 60 and 120 minutes.
2. Compute exact restricted daily costs at 15, 30, 60 and 120 minutes. Reuse the original equal-day, equal-participant weighting and report the mean costs and the fractions of observed cost that remain. Treat day-threshold medians as equally weighted days.
3. Independently reconstruct all day supports and costs from the Zenodo copy, verify feasibility immediately below and at each claimed transition, and check a full assignment achieving each terminal minimum. Certify unrestricted optimality by a value-sorted or empirical-distribution calculation. Only aggregate outputs and fingerprints of the serial daily quantities are published.

These thresholds measure how far the timestamps of the selected readings must be allowed to differ in a bijection. They provide no estimate of physiological lag or sensor accuracy.
