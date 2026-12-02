# Why are certain attractors rare in biological regulatory-network models?

**A two-node feedback circuit accounted for 534 of 598 positive networks (89.3%)** in the part of a published 40-node, two-input experiment before any cohort seed repeated. A positive network possesses at least one *motif-avoidant attractor*. These attractors are recurrent patterns missed by descriptions based only on minimal closed coordinate patterns, called minimal trap spaces. The circuit has two nodes that each read both nodes and update to either the parity of their states or its complement. Its behavior survives arbitrary downstream wiring. [Original scientific question](https://doi.org/10.1007/s00285-025-02235-8) · [Regenerated circuits and archive comparison](audit.md)

The published 40-node two-input log contains 78,142,938 rows. **A cohort cycle of 130,225 networks recurred 402 full times**, followed by a final partial copy. Reconstructing the random-number stream from the published initial seed found the exact repeated seed and predicted both the start and length of the cycle. Counting every visited cohort seed once gives 598 positive cases in 25,822,500 networks, or **0.002316%**, compared with **0.001280%** across all archived rows. The 40-node three-input run also reused a 7,313,850-network period, with a much smaller change in frequency. These frequencies describe the archived runs. [Raw-byte verification and both seed replays](audit.md)

## A mathematical limit on how rare the patterns can be

For independently sampled critical random networks with two inputs per node, qualifying two-node circuits have expected count $1/[32N(N-1)]$. We derived the exact probability that at least one qualifying two- or three-node autonomous circuit is present. At 40 nodes the result is **0.00201132%**, a rigorous lower bound on the incidence of motif avoidance from all mechanisms. For every fixed input count $K\ge2$, the same method gives a positive constant $C_K$ such that the unrestricted incidence is asymptotically at least $(C_K-o(1))/N^2$. The exact unrestricted probability remains open. We also calculate how fixing nodes with globally constant rules exposes additional qualifying circuits. [Proof, assumptions and finite-size formula](proof.md)

![Exact probability lower bound and reconstructed accumulation of positive archive rows](results/rarity-and-repetition.png)

The left panel compares the independent-ensemble floor with finite sample frequencies. Samples can fall below a population bound. The right panel shows the original 40-node two-input record, with the repeated cohorts shaded. In this run one positive network within the repeated cycle was counted hundreds of times.

## What was verified

- Exhaustive enumeration covers all 256 two-node and 16,777,216 three-node networks. The 817,092 three-node networks with motif avoidance match an earlier independent census. The present analysis identifies 800,784 strongly connected qualifying circuits and weights them by their probability in the larger ensemble. [Census and prior work](https://github.com/Okidoki9903/unsolved-science/pull/2123)
- A separate backward-search implementation checked every three-node network with at most two effective inputs per node. All 16 qualifying three-node circuits in this class have two effective inputs at every node. Exact weighting of the full three-node census checks the clamping formula at critical $N=K=3$. [Independent sparse census](results/independent-sparse-census.json) · [Complete three-node weights](results/direct-three-node-weights.csv)
- Every one of the 180,405,387 rows in the 56 archived conditions was counted. Original TSV bytes and deterministic seed replays independently verified the two terminal repetitions. All 534 predicted two-node-circuit labels and 616 sampled effective-degree values matched their archived rows. [Archive counts](results/archive-counts.json) · [Replay results](results/seed-validation.json)
- Lean verifies the general trap-refinement lemma, the two-state-variable parity identities, and a numerical Bonferroni lower bound at 40 nodes. The written proof develops the ensemble probability and asymptotic result. [Formal lemmas](AutonomousCore.lean)

## Reproduce

Use Python 3.11, a C++17 compiler and the packages in requirements.txt. The download command retrieves the 187 MB Experiment 3 member from the authors’ public Zenodo archive and verifies its SHA-256 digest. If the original outer archive is already available, add `--outer path/to/experiments.zip` to the download command. The replay compiles the two small C++ programs locally, runs the complete census and seed reconstructions, streams the source logs, regenerates all tables, and draws the figure. The large source archive is stored separately from the research packet. We also streamed the full 3,670,282,555-byte outer ZIP, confirmed the MD5 supplied by Zenodo, and recorded its SHA-256 in the reproducibility manifest. [Original archive, CC BY 4.0](https://doi.org/10.5281/zenodo.13860057)

```sh
python -m pip install -r requirements.txt
python fetch.py data
python check.py data/experiment3-data.zip replay
```

Pastva, Park, Huvar, Rozum and Albert identified the two-node motif and built the original archive. RPinho previously counted all three-variable examples for a question about delays. The empirical attribution, exact finite-size formulas, asymptotic lower bound and seed-cycle reconstruction are the contributions of this packet. The scientific results concern the stated random-network model. Gene regulation in living organisms requires separate biological evidence. [Primary paper](https://doi.org/10.1007/s00285-025-02235-8) · [Versioned generator code](https://github.com/jcrozum/pystablemotifs/blob/4b5c88e68cc4c8d61a2358a24991bd12c50ccbd5/pystablemotifs/random_boolean_networks.py)
