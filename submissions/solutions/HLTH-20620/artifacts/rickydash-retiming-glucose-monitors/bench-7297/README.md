# Agreement between glucose sensors in a common flow chamber

Eight physical sensors of one CGM system were tested in two groups of four. Each group received the same programmed rise and fall of glucose on two consecutive days. In all four runs, **99.59% to 100% of the aggregate sensor-to-sensor absolute difference remained after the most favorable one-to-one reassignment of the retained readings**. The original mean differences ranged from 13.88 to 20.93 mg/dL. The result describes the eight devices under this bench exposure. Khoroshun, Kozlov, Ivanov and Momynaliev compared the sensors with a reference analyzer and studied repeat-day transfer coefficients. Here the comparisons are between simultaneously exposed sensors. [Primary article](https://doi.org/10.3390/s26227297) · [Public File S1](https://www.mdpi.com/article/10.3390/s26227297/s1)

## Native-time comparisons

Use the first 380 minutes of each run. For each sensor pair select the largest possible chronological one-to-one match within two minutes, then minimize total clock separation. All 24 primary pair-by-run matches were unique. The table sums absolute costs over the six pair comparisons per run and divides by the number of retained pair observations for the two mean columns. The percentage is the ratio of the two unrounded sums. Observations enter more than one comparison. [Frozen protocol](./protocol.md) · [Exact sums, denominators and individual pairs](./results.json)

| Stage 2 bench run | Pair observations | Observed mean absolute difference, mg/dL | Minimum after reassignment, mg/dL | Difference remaining |
| --- | ---: | ---: | ---: | ---: |
| Group 1, first day | 762 | 20.934 | 20.877 | 99.73% |
| Group 1, repeat day | 633 | 20.849 | 20.764 | 99.59% |
| Group 2, first day | 762 | 15.319 | 15.319 | 100.00% |
| Group 2, repeat day | 762 | 13.883 | 13.883 | 100.00% |

The aggregate hides a difference in scale. In 22 of the 24 pair-by-run comparisons, the observed cost already attained the minimum. The remaining two concern the same two devices, S3 and S4. On their first day the mean difference fell from 1.701 to 1.361 mg/dL under optimal reassignment, leaving 80.00%. On their repeat day it fell from 1.950 to 1.307 mg/dL, leaving 67.03%. Both pairs had small absolute discrepancies. On the repeat day S4 provided only 84 readings in the window, compared with 127 for each of its three peers.

## Four sensors at once

An additional comparison restricts each run to groups of four observations, one per device, whose earliest and latest timestamps fall within two minutes. Each row below uses the same retained observations for all six sensor comparisons. Sorting each of the four lists in ascending order attains the pairwise absolute-cost minimum simultaneously for all six pairs. The last column permits permutations only within each of the five prespecified phases of the glucose challenge.

| Stage 2 bench run | Matched quartets | Observed mean, mg/dL | Joint minimum, mg/dL | Difference remaining | Remaining within phases |
| --- | ---: | ---: | ---: | ---: | ---: |
| Group 1, first day | 127 | 20.934 | 20.877 | 99.73% | 99.89% |
| Group 1, repeat day | 84 | 22.800 | 22.693 | 99.53% | 99.69% |
| Group 2, first day | 127 | 15.319 | 15.319 | 100.00% | 100.00% |
| Group 2, repeat day | 127 | 13.883 | 13.883 | 100.00% | 100.00% |

The time matching uses a greedy rule. If the first unused observations fit the time tolerance, they may replace the first quartet of any maximum chronological matching while preserving every later quartet. If they do not fit, any head earlier than the latest head minus the tolerance can never join a quartet among the remaining observations. Induction proves maximum cardinality. The verifier independently enumerates feasible quartets and solves the longest-chain problem in four timestamp coordinates.

For two equal-size value lists, uncrossing absolute-distance assignments shows that pairing equal ranks minimizes the total. For four lists, summing the six pairwise minima gives a lower bound for every joint assignment. Sorting all four lists attains the bound. This unrestricted reassignment admits permutations that no physical clock shift could realize. It quantifies how much of the observed difference must survive even that freedom. It does not identify the most accurate sensor or the contributions of clocks, response, position, and calibration.

## Supporting run and sensitivity

Four separate Stage 1 sensors gave 749 pair observations within two minutes. Their mean absolute discrepancy and optimal minimum were both 24.996 mg/dL. On the common 124 quartets both means were 25.051 mg/dL. The prespecified range 40–400 mg/dL excluded four Stage 1 readings and zero Stage 2 readings inside the window. There were no duplicate or conflicting eligible timestamps for any device. Stage 1's numerical extracts retain the source's decimal representations after its unit conversions.

Exact-clock matching produced **zero four-sensor quartets** in all five runs. Widening the tolerance to five minutes gave the same Stage 2 pairwise and joint costs as the primary analysis. In Stage 1 the five-minute quartet rule retained 124 quartets and left 99.58% of their discrepancy. These calculations use the source timestamps as supplied, without filling or resampling. The publisher documents preservation of timing and missingness. The original clock-offset record for the Group 1 repeat day was unavailable. Readings near the end of the challenge are absent from the truncated S4 record. [Source methods and limitations](https://www.mdpi.com/1424-8220/26/22/7297)

All eight primary sensors came from one production lot. The four sensors within a run shared one exposure. Repeat days reused the same sensors in the same positions. There were two exposure groups, no human participants and no basis here for a patient-level fraction or a confidence interval across thousands of independent readings. The original human CGMacros result and the separate one-donor Nightscout result retain their own denominators. [Original analysis](../README.md) · [Nightscout check](../openhumans/README.md)

## Reproduce

Run from this directory with Python and curl. The checked environment used Python 3.12.14 and the packages pinned below. Both programs can also read a local copy of the public supplementary bundle via `--archive /path/to/bundle.zip`. The primary program reuses the chronological matcher from the previous Nightscout analysis. It works in exact decimal-scaled integer units and checks sorted matching against the empirical-CDF integral. The methods and exclusions were committed before the sensor values were inspected. [Protocol commit](https://github.com/RickyDash/unsolved-science/commit/a865e8ff28b05dda50d2f90420f6eb101e6c6218)

~~~sh
python -m pip install -r requirements.txt
python analyze_bench.py > /tmp/bench-7297-replay.json
diff -u results.json /tmp/bench-7297-replay.json
python verify_bench.py
~~~

The source archive is pinned by SHA-256. The second program reads the CSVs with pandas and exact rational values, reconstructs optimal chronological assignments by a suffix dynamic program, and checks the glucose costs by independent bipartite assignment. For the latter it uses the integer ranks of the combined glucose values and evaluates the chosen assignment using the original values. Sorting attains the smallest possible number of crossings of every cut between adjacent ranks. Any minimizing rank-cost assignment attains these same cut bounds and remains a minimizer for the original positive gaps. All 90 pairwise and 15 four-sensor comparisons across stages and tolerances passed, including the phase-restricted costs. Two source downloads and primary runs gave byte-identical aggregate JSON. [Primary code](./analyze_bench.py) · [Independent verifier](./verify_bench.py)
