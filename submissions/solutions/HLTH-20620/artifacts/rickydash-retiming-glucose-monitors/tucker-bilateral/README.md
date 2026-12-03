# Bilateral glucose-monitor agreement in Minnesota

Thirteen adults with type 2 diabetes wore a blinded FreeStyle Libre Pro on each arm. Across **54,176 time-matched pairs on 677 participant-days**, the observed left–right mean absolute difference was **11.56262 mg/dL**. The lowest possible difference after unrestricted within-day reassignment of the same measurements was **10.32689 mg/dL**, or **89.31%** of the observed difference. Restricting every new pair to meter times within 15 minutes of each other left **11.56198 mg/dL**, or **99.9945%**. Each eligible day was weighted equally within a participant and each participant equally in the cohort. [Clinical study](https://doi.org/10.1177/19322968211018246) · [Author's source files](https://github.com/aptucker/glucose-predictor-dev/tree/bc8a3e3e3b17942b2f0cca175070608ddf9fa0e1/processed_data) · [Protocol committed before extraction](https://github.com/RickyDash/unsolved-science/commit/e960ea10b4e0d72abfde5f4689da8e1a05ebb70d)

## Which pairs enter the comparison

The author released 79,424 left-arm readings and 69,801 right-arm readings. The paper reports averages of 8,070 and 7,465 observations per person for the left and right arms. The processed files average 6,110 and 5,369. These estimates apply to the observations in those files. Both the arm and meter timestamp are recoverable in all 13 files. All 149,225 readings have minute-precision meter times, unique within each arm and file. [Study, Table 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC9631521/)

There are 854 participant-days with a reading on both arms, out of 1,058 with a reading on either arm. We sorted by the recorded meter times, paired within the same calendar day and retained days with at least 48 matches in the primary analysis. All primary time matches were unique under the prespecified objective of maximizing count, then minimizing clock separation. The full result gives every participant's day and pair counts. [Aggregate results](./results.json) · [Matching protocol](./protocol.md)

| Initial match tolerance | Minimum pairs per day | People | Days | Pairs | Observed, mg/dL | Minimum within 15 min, mg/dL | Unrestricted minimum, mg/dL | Unrestricted fraction remaining |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 7.5 min | 48 | 13 | 677 | 54,176 | 11.56262 | 11.56198 | 10.32689 | 89.31% |
| 2 min | 48 | 12 | 357 | 28,359 | 9.17566 | 9.17475 | 7.94869 | 86.63% |
| 5 min | 48 | 13 | 609 | 48,898 | 10.12529 | 10.12465 | 8.98081 | 88.70% |
| 7.5 min | 1 | 13 | 852 | 59,627 | 13.55974 | 13.55932 | 12.38488 | 91.34% |
| 7.5 min | 72 | 13 | 494 | 43,307 | 11.27486 | 11.27408 | 10.13629 | 89.90% |

The primary unrestricted fraction ranged from 88.04% to 91.06% on leaving out each participant in turn. This range describes sensitivity to omitting a participant. Each scenario matches the two series anew when its initial tolerance changes. The change in observed disagreement across scenarios reflects the change in eligible observations and days.

## Why the 15-minute limit matters here

The monitors' nominal sampling interval was 15 minutes. A post-analysis check found that **565 of 677 days permitted only the original pairing** within a 15-minute window. Of 54,176 retained pairs, 8,325 could change partner in at least one feasible permutation. A different pairing was possible on 112 days and strictly reduced the sum of absolute differences on nine days. The clock restriction itself therefore explains much of the near equality between the observed and 15-minute costs. [Exact counts](./mobility.json) · [Two checks of which readings can move](./mobility.py)

To check this, give each original pair an index and draw an edge from index i to j when left reading i can be paired with right reading j within 15 minutes. The original assignment supplies all self-loops. An index can change partner in a complete reassignment exactly when it belongs to a directed cycle with at least two indices. Strongly connected components give that test. There is also a direct check on ordered times. If a permutation crosses the cut between successive indices, it crosses in both directions. Monotonicity of the two time lists and feasibility of each original pair then make the two adjacent cross-pairs feasible. Conversely those two cross-pairs permit a swap. An index is movable exactly when it participates in such an adjacent swap. Both tests agreed for every primary reading.

## Reproduction

From this directory in the repository, use Python 3.12, NumPy and SciPy. The author archives total 5,166,321 bytes. Each source blob is checked against the pinned commit's Git blob identifier and size. The manifest also records a SHA-256 of all 13 blobs concatenated in numbered file order. The two readers reconstruct data without importing the author's code. No original readings or dates are redistributed.

```sh
python -m pip install -r requirements.txt
python fetch.py /tmp/tucker-glucose
python analyze.py /tmp/tucker-glucose /tmp/tucker-aggregate.json
cmp /tmp/tucker-aggregate.json results.json
python recheck.py /tmp/tucker-glucose results.json > /tmp/tucker-check.json
cmp /tmp/tucker-check.json verification.json
python mobility.py /tmp/tucker-glucose > /tmp/tucker-mobility.json
cmp /tmp/tucker-mobility.json mobility.json
```

The primary reader interprets the full left and right data frames. The second reader walks the serialization instructions and decodes separate copies stored as daily frames. The timestamp–value multisets agreed for all 26 arms. A chronological edge-chain matcher and an independent suffix dynamic program agreed on all 3,174 day–tolerance cells, including empty ones. Sorted pairing and a cumulative-count integral gave identical unrestricted costs. The sparse 15-minute solver supplied an integer assignment and dual with equal cost on every nonempty cell. An independent dense solver reproduced all 2,093 nonempty costs. The verifier also recomputed the hierarchical averages and leave-one-out ranges. [Independent replay](./verification.json) · [Source manifest](./source.json)

## Interpretation

These are archived, preprocessed monitor measurements. The author's preparation code retains the first copy of a duplicated meter timestamp, keeps glucose strictly between 65 and 250 mg/dL, and uses an adjacent-change filter before splitting by day. All released values fall inside that range. File order contains 20 backward time steps across the arms. There are 426 successive differences of at least 45 mg/dL in the released file order. Removing an intermediate reading changes which readings are successive, so reapplying the cutoff would change the study data. We analyzed the archived values and used their meter timestamps to order them. [Author's preparation code](https://github.com/aptucker/glucose-predictor-dev/blob/bc8a3e3e3b17942b2f0cca175070608ddf9fa0e1/patient.py)

The comparison establishes a sharp lower bound for reassignments that retain every selected value and stay within its participant and day. The unrestricted optimum may reorder time arbitrarily. It does not measure a physiological lag, recover excluded readings, establish either arm's accuracy against blood glucose, or support a clinical correction. The two devices used the same model at different body sites. The supplied files label the arms and do not identify the cause of disagreement.
