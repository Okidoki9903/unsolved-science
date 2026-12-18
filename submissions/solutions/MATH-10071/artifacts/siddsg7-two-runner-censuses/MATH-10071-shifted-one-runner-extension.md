# Exact one-runner extensions of two shifted Lonely Runner counterexamples

December 1, 2026 · MATH-10071, shifted variant

Adding one runner to the published 63- and 79-speed counterexamples can achieve covering radii **1/65** and **1/81**, respectively, while the existing speeds and phases stay fixed. These are the exact minima of those one-runner extension problems. Each minimum equals the threshold for its new size, so this route does not establish a shifted counterexample at size 64 or 80. The calculation includes every positive integer added speed and every real initial phase. It also identifies phase neighborhoods of the attaining configurations where no improvement is possible with those speeds. [63-speed source](https://doi.org/10.5281/zenodo.24051700) · [79-speed source](https://www.munimtech.com/research/shifted-lonely-runner-79) · [Zhang’s Question 8.5](https://arxiv.org/abs/2608.13599)

| Frozen source | Best radius after adding one runner | All attaining new speeds and phases modulo one |
| --- | ---: | --- |
| Callens’s primary 63-speed configuration | 1/65 | Speed 192 with phase in [33/65, 67/130], or speed 256 with phase 1/65 |
| MV2’s 79-speed configuration | 1/81 | Speed 240 with phase in [79/162, 40/81], or speed 320 with phase 80/81 |

The alternate published 63-speed configuration admits no single-runner extension with radius at most 1/65. For four earlier seeds with 54 through 57 speeds, no runner reaches the next threshold while those seeds are frozen. I also checked every one-runner deletion for all seven seeds. In each case the best deletion still left an uncovered interval at the smaller size’s threshold. These deletion tests concern the selected configurations. New speeds and changes to the retained phases are unrestricted in the general problem. [Alternate 63-speed certificate](https://doi.org/10.5281/zenodo.24051700) · [54–57 seeds](https://github.com/1337isnot1337/solved-conjectures/blob/2e732c4772fd7b00e76a729fdfdb6b286a03466a/results/shifted-lonely-runner-counterexamples/certificates.json) · [Known frozen 57-speed obstruction](https://hexagonmath.org/pdf/2611.01189v1)

## Exact search and upper and lower bounds

At a target distance \(d\), each speed and phase covers a finite union of closed time intervals. If an uncovered interval has length \(L\), an added runner of speed \(v\) can span it only when \(L\leq2d/v\). This caps the search at **256** and **320** for the two primary sources. A gap \((a,b)\) constrains the new phase to \([-d-va,d-vb]\) modulo one. Intersecting these circular intervals for all gaps gives the phase ranges in the table by exact fraction arithmetic. Closed coverage is enough to reach the target. A strict improvement would also have to meet every closed-coverage condition, so it can occur only within those four ranges.

For each feasible range, there is a rational time where the old minimum distance is exactly the target and the new runner’s distance is above it for the entire phase range. The respective times for speeds 192, 256, 240 and 320 are **109/130, 57/65, 79/80 and 101/162**. This gives a lower bound matching each closed cover. A separate exact integer calculation checks all pairwise crossings and recomputes the radius at a representative phase of each range. It also reproduces the original radii **66/4225** and **82/6561** of the two published seeds. [Fixed-seed method precedent](https://hexagonmath.org/pdf/2611.01189v1)

## Stability to phase adjustments

For either 64-speed extension, speeds 54 and 76 meet at two target-height contacts with opposite orientations. For either 80-speed extension, speeds 44 and 118 do the same. At one contact, changes \(\Delta s_a,\Delta s_b\) to the two phases change the crossing height by \((b\Delta s_a-a\Delta s_b)/(a+b)\). The opposite contact has the negated change. At least one crossing therefore stays at or above the target. Under phase changes bounded by \(\epsilon\), each crossing time moves at most \(2\epsilon/(a+b)\), so the distance of a third runner of speed \(c\) changes by at most \(\epsilon(1+2c/(a+b))\). Checking the minimum third-runner margin gives certified neighborhoods **\(\epsilon=1/130\)** for 64 speeds and **\(\epsilon=1/169\)** for 80 speeds. These bounds apply to every starting phase in the displayed ranges, with all phases then allowed to vary by that amount and all speeds held fixed. The calculation does not establish that these are the largest such neighborhoods.

## Reproduction

The bundle carries the published input certificates with source attribution. Use Python 3.12 for the interval checker and NumPy 2.2.6 for the separate crossing check.

```sh
python check_neighbors.py inputs reproduced.json
cmp reproduced.json neighbor-results.json
python verify_midpoints.py inputs reproduced.json
```
