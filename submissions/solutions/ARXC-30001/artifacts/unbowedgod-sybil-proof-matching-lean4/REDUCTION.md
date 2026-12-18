# The Sybil question for quadratic funding reduces to one number, the price of an identity

## Target

"Open Problems in DAOs", arXiv:2310.19201v2, Section 3.7, question 1, on quadratic voting and quadratic
funding: "What are the practical limitations such as evasion through creating multiple identities akin to a
Sybil attack?" The paper is an agenda of open-ended questions from computer science, economics, law, ethics
and political science. This file treats one of them, for quadratic funding, in one model.

## Model

A matching rule pays a project a subsidy S(c) on top of the multiset c of contributions. The owner of the
project can add contributions from identities he controls. That money comes back to him; every identity costs
κ (a fake account, or a rented real one). S is κ-Sybil-proof if no such attack gains anything, whatever the
other contributions are. The merged dead end of this entry (square-root voting and Sybil splits) asks for an
explicit identity model before any further attempt; κ is that model.

## Results (`SybilProofMatching.lean`)

* `sybilProof_iff`. S is κ-Sybil-proof iff one more identity never raises S by more than κ.
* `isGreatest_env`. Below every rule g there is a pointwise largest κ-Sybil-proof rule, the minimum over
  sub-multisets d of c of g(d) + κ·(|c| − |d|).
* `env_qf`, `isGreatest_cappedQF`. For quadratic funding, (Σ√x)² − Σx, that rule is: sort the contributions
  increasingly and cap the marginal match 2·√x_k·Σ_{j<k}√x_j of each one at κ. It needs one sort and one pass.
* `cappedQF_eq_qf`. It pays the full quadratic match if every 2·√x·Σ√x_j is at most κ (many small gifts).
* `cappedQF_le`. It never pays more than κ·(n − 1) to n contributors.
* `qf_attack`, `qf_not_sybilProof`. n identities with b each gain exactly n((n − 1)b − κ) under quadratic
  funding, so two identities break it for every κ.
* `pairwise_not_sybilProof`, `pairwiseBounded_not_sybilProof`. Every rule that sums over pairs a
  weight that is positive for some two equal contributions fails for every κ, in particular pairwise-bounded
  quadratic funding with coefficient M/(M + √x√y): the match grows with the square of the number of identities and their cost only linearly.
* `free_identities`. For κ = 0 no rule pays any match.

## What remains

The number κ has to be measured, and it may differ between attackers. The model has one project, additive
identity costs and an owner who values money only; budget limits across projects, the welfare loss of the cap
and donors who are not owners are not treated. An owner who already has m free genuine identities can gain at
most κ·m (the cap applies to each identity). Nothing is said about the other questions of the paper.

## Prior art

For quadratic *voting* the Sybil part is settled: Bennett, Vander Vos, Belenkiy and Le (arXiv:2605.18990)
prove that every concave rule becomes asymptotically linear when wallets can be bought. That paper treats
voting power, not matching funds. Quadratic funding is due to Buterin, Hitzig and Weyl (arXiv:1809.06421); the
vulnerability to fraud is discussed there and by Pasquini (arXiv:2010.01193); pairwise bounds are due to
Buterin (2019). The general question which mechanisms are Sybil-proof when Sybils are costly is raised as
Question 3 in "On Sybil-proof Mechanisms" (arXiv:2407.14485), for another class of mechanisms. The envelope is
the standard largest-Lipschitz-minorant construction. A short search (arXiv and web, 2026-11-30) did not find
the characterization or the closed form for matching funds; no priority is claimed.

## Why this is not filed as a solution

The entry has no single problem to solve. This answers one sub-question under a stated model.

## Check

    python tools/lean_check.py submissions/solutions/ARXC-30001/artifacts/unbowedgod-sybil-proof-matching-lean4/SybilProofMatching.lean

Besides the proof, the closed form and Sybil-proofness were compared with brute force over all sub-multisets
on 4000 random instances with up to 8 contributions (no mismatch).
