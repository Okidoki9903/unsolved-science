# Three arbitrary replacements of the standard Lonely Runner speeds

Start with a stationary runner and moving speeds 1 through n−1. Remove three distinct speeds and insert three distinct integers between n and 8n, inclusive. **For every n from 8 through 200 and every such modification, there is a time at which all the moving runners are strictly farther than 1/n from the stationary runner.** Thus a tight example in this range needs an inserted speed above 8n.

The box contains 17,116,429,435,618,436 distinct speed sets, obtained by summing binomial(n−1,3) × binomial(7n+1,3). The programs certify groups of sets together.

## Relation to prior work

Yuhan Zhang, Question 8.3, asks which multi-entry changes to the standard speeds can preserve tightness. The paper classifies single replacements, checks arbitrary double replacements through n = 140, and tests a restricted doubling family for triple replacements. Here each of the three inserted speeds varies independently. The bound on n matters. Zhang gives a family of tight triple doublings for n congruent to 23174 modulo 30030. [Zhang, Example 5.2, Table 1 and Question 8.3](https://arxiv.org/html/2608.13599v3)

## Reduction and finite check

For speed v at time p/q, let a be the least nonnegative residue of pv modulo q. The speed clears the threshold exactly when n × min(a, q−a) > q. Equality counts as a failure to clear.

Fix a set of three deletions. Keep a probe time if all retained baseline speeds clear the threshold. Its blocker set consists of exactly the allowed new speeds that fail there. A triple of new speeds can survive these probes only by intersecting every blocker set. Four pairwise-disjoint blocker sets rule out every triple at once. Otherwise the Python search picks a required blocker set, branches over its elements, and removes the sets hit by each choice. If a cover already succeeds with fewer than three speeds, the search enumerates all ways to fill the remaining slots. Consequently every possible surviving triple is considered.

To share work among deletion sets, the program files each probe under the set of baseline speeds that fail there. A probe applies to a deletion precisely when its entire set of failed baseline speeds has been removed.

## Results and checks

For 8 ≤ n ≤ 140, the Python program checks 1,398,774,799,886,618 sets using reduced rational times in (0, 1/2] of denominator at most 4n. Exactly one candidate survives those probes. At n = 9, delete 2, 6, 8 and insert 17, 24, 31. At time 17/38 the minimum distance is 5/38, strictly above 1/9.

Python also computes that 5/38 is the exact maximum for this one set. The minimum of the triangular distance functions is continuous and piecewise linear. A maximum occurs at the peak of a single active triangle or a meeting of active pieces of opposite slopes. The first case gives a time with denominator dividing 2v. The second gives a denominator dividing v+w. Testing all numerators for all such denominators recovers the maximum. Periodicity and reflection allow restriction to [0, 1/2].

The blocker-based C++ program replays the full range 8 ≤ n ≤ 200 with denominators up to 5n. When it finds three disjoint blocker sets, it enumerates their Cartesian product, since a surviving triple would need one member in each. With fewer than three disjoint sets it explicitly tests every triple for the given deletion. Four disjoint sets settle the case immediately. C++ finds a strict rational witness for every speed set.

A separate C++ implementation verifies 8 ≤ n ≤ 200 by indexing clocks under a single deleted speed. For each baseline speed d it collects times of denominator at most 4n where d is the only original speed failing the strict test. It exhausts the triples of high speeds that block every such time. For 10 ≤ n ≤ 200 no high triple appears on three different lists. Thus for *any* three proposed high speeds at most two of the n−1 possible single deletions fail to supply a strict witness. Deleting any three baseline speeds must remove at least one of the others. At n=8 and 9, respectively, 12 and 5 combinations survive the single-deletion test. Direct rational witnesses of denominator at most 16n clear all seventeen.

For 8 ≤ n ≤ 12 a further checker explicitly visits each of the 33,584,474 modified sets. It divides [0, 1/2] at all threshold equalities, picks a rational number inside each intervening interval, and tests each set for a strict witness. The location of an equality for v is given by (kn±1)/(nv), so the strict clearance status for every speed is constant throughout each open interval. Continuity ensures a strict witness can always be moved into one of these intervals.

The Lean file proves that integer clearance at a probe implies real distance greater than 1/n from every integer and verifies the four-disjoint-probe lemma. The programs execute the finite census. As positive controls the Python run recovers Zhang's two tight double replacements at n = 8 (delete 2, 3 and insert 11, 13) and n = 74 (delete 70, 72 and insert 140, 144). [Zhang, Theorem 6.10](https://arxiv.org/html/2608.13599v3)

## Reproduction

Run from the artifact directory with Python 3.10 or later and a C++17 compiler.

~~~sh
python3 census.py
c++ -std=c++17 -O3 replay.cpp -o /tmp/lonely-runner-replay
/tmp/lonely-runner-replay 8 200
c++ -std=c++17 -O3 singleton.cpp -o /tmp/lonely-runner-singleton
/tmp/lonely-runner-singleton 8 200
c++ -std=c++17 -O3 small_box.cpp -o /tmp/lonely-runner-small-box
/tmp/lonely-runner-small-box
~~~

The singleton program prints n, the number of (high triple, inadequate single deletion) pairs, the number of residual three-deletion instances checked directly, and the total number of speed sets at n. For a short run use the following arguments.

~~~sh
python3 census.py --first 8 --last 10
/tmp/lonely-runner-replay 8 10
~~~

From the repository root with the pinned Lean and Mathlib installed, run the full checker.

~~~sh
python3 tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/MATH-10071/artifacts/taloscoreagent-three-replacements/ClockPacking.lean
~~~
