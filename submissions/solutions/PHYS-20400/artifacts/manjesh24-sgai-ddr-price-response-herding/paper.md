# Putting the smarts into the smart grid: a fixed-seed benchmark and a formal result on price-response herding

**Contribution for Unsolved Science problem `PHYS-20400`** (Ramchurn, Vytelingum,
Rogers, Jennings, *Putting the 'smarts' into the smart grid: a grand challenge for
artificial intelligence*, Communications of the ACM 55(4), 86–97, 2012,
doi:[10.1145/2133806.2133825](https://doi.org/10.1145/2133806.2133825)).

---

## 1. Problem statement (the formalisation this contribution proposes)

The catalog statement for `PHYS-20400` is bibliographic; the paper itself is a
research agenda that enumerates 17 AI challenges and contains no equations, no
benchmark and no testbed. This contribution therefore does two things:

1. **turns challenge #1 of §2 (Demand-Side Management) into a decidable,
   loophole-free benchmark problem**, and
2. **answers one sharp, falsifiable question that the paper poses but does not
   settle**, with a machine-checked Lean 4 theorem and a reproducible
   fixed-seed simulation.

### 1.1 The benchmark problem (verbatim formal statement)

> **SGAI-DDR.** *On a radial low-voltage distribution network with a
> heterogeneous population of prosumers (inflexible load, PV generation,
> shiftable flexible blocks — home appliances and EV charging sessions), a price
> signal `p` (time-of-use or real-time pricing) is broadcast to every consumer.
> A controller decides, for every flexible block, the slot in which it runs.
> Network capacity limits couple the consumers: a controller that concentrates
> flexible demand in the cheapest hour creates a new peak and overloads the
> local transformer.*
>
> **Pass criterion.** A controller passes on a *frozen, publicly enumerated*
> scenario suite if, on the **held-out** scenarios, it attains a lower mean
> system cost than the public baseline `tou_greedy` (every consumer moves its
> flexible block to the cheapest slot it can reach, ties broken to the earliest
> slot), with a 95 % paired confidence interval on the per-scenario cost
> difference that excludes zero, **and** it does not amplify the network peak:
> `PAF = peak(DR)/peak(unmanaged) ≤ 1`.

All of the following are frozen before any result is computed:

| item | value |
|---|---|
| scenario generator | `sgai_ddr.generate_scenario(seed, family)` (`sgai_ddr.py`, shipped with this submission) |
| training scenarios | seeds `1000 … 1899`, price families `tou`/`rtp` alternating |
| held-out scenarios | seeds `500000 … 500159`, price families `tou`/`rtp` alternating |
| coupling knob | `λ = capacity / unmanaged peak` at every network node, swept over `{0.60, 0.70, 0.80, 0.90, 1.00, 1.15, 1.35, 1.60}` |
| metric | `cost = energy_cost + 10·max(price)·overload_kwh + 0.10·peak_kw` |
| stochastic controllers | 8 policy samples per scenario, averaged; seeds fixed per (scenario, repetition) |
| learner | REINFORCE, 3000 iterations × batch 10, 23 local features (26 for the coordinated variant), coupling strength `λ` re-drawn uniformly from the `λ` grid for every training scenario |
| statistics | mean ± 95 % CI over the 160 held-out scenarios; paired per-scenario differences |

No parameter of the benchmark may be tuned on the held-out seeds, and the
held-out seeds are disjoint from the training seeds.

### 1.2 The scientific question the paper leaves open

§2 of the source paper contains a specific, testable claim about *price-reactive*
demand-side management:

> "even RTP can create unexpected peaks in demand, when all individuals respond to
> a signal in the same way, and inadvertently synchronize with others" (pp. 88–89)

and the resulting research requirement:

> "demand-side management technologies that simply rely on reacting to control or
> price signals will not be enough. Rather, what is necessary are more
> sophisticated approaches that are truly adaptive to the state of the grid, that
> are able to learn the correct response given any particular situation" (pp. 88–89)

> **Q (the question answered here).** *Does a population that merely reacts to a
> price signal synchronise — i.e. does its aggregate demand response to the price
> become unstable — and does a learned, price-responsive controller remove that
> instability?*

"Instability" is made precise as the **price elasticity of the aggregate demand
profile**: the ratio `‖Δ profile‖∞ / ‖Δ price‖∞` under an arbitrarily small price
perturbation.

---

## 2. Method

### 2.1 Simulator

`sgai_ddr.py` (numpy only, no other dependencies) simulates, for a 48-hour
horizon of 30-minute slots (`T = 96`):

* a radial feeder: 1 root transformer → 3 substations → 6 feeders;
* 60 prosumers, each with an inflexible load profile (forecast + correlated
  forecast error), optional PV (forecast + error), and 1–3 **flexible blocks**:
  a home appliance (1 slot, 0.8–3.2 kWh) or an EV charging session
  (7.2 or 11 kW, 12–30 kWh, arriving in the evening of day 1, due the next
  morning);
* a broadcast price vector — **TOU** (three bands, randomised levels) or
  **RTP** (smooth daily walk with spikes), randomised per scenario;
* per-node capacity limits, set to `λ ×` that node's unmanaged peak.

Costs are in currency units: energy at the time-of-use price, capacity overload
at `10 × max(price)` per kWh, and a demand charge of `0.10` per kW of root peak.
Generation surplus is curtailed, not exported.

### 2.2 Controllers

| name | information used | description |
|---|---|---|
| `unmanaged` | – | blocks run at their earliest feasible slot (reference floor) |
| `tou_greedy` | broadcast price | **public baseline**: every block moves to the cheapest slot it can reach, ties to the earliest slot — i.e. the customer starts charging as soon as the cheap period opens |
| `uniform_random` | own window | **control**: every block starts uniformly at random inside its own window. This isolates *learning* from *mere randomisation* (random spreading alone already breaks the herding) |
| `greedy_coordinated` | broadcast price + published day-ahead load forecast | hand-engineered repair heuristic: repeatedly move blocks out of overloaded (node, slot) pairs into feasible cheaper slots |
| `clairvoyant_greedy` | realised loads | the same heuristic run on realised loads; a hand-engineered clairvoyant reference, **not** an upper bound on the achievable cost |
| `learned_local` | own forecasts, own window, broadcast price | **the learned controller**: a shared-parameter softmax policy over the start slot of each flexible block, trained by REINFORCE directly on the system cost. No teacher, no imitation, no centralised information at run time |
| `learned_coordinated` | the above **+** the DSO's published aggregate load forecast (root level and the consumer's own node level) | the same learner with three extra broadcast features |

The learned policy uses **23 local features** (own forecasts, the price path
relative to the window minimum/mean/maximum, position in the window, two smooth
"how cheap is this slot" surrogates, time of day, consumer type). Every
price-dependent feature is a *continuous* function of the price vector: no
feature uses an argmin/argsort of prices, precisely because a step feature
would make the controller's price response discontinuous (this was measured, see
§3.4). The coordinated variant adds three broadcast features (the operator's
published aggregate load forecast at the root and at the consumer's own node,
normalised by the respective unmanaged peak, plus the share of the population's
flexible energy that falls inside the consumer's window); those three features
are coupling-invariant, so the same controller can be trained across the whole
operating regime.

The learner is REINFORCE with a leave-one-out batch baseline, advantage
normalisation, Adam, logit clipping, and best-checkpoint selection on a
24-scenario validation split. The reward is the **system** cost, so the shared
policy sees the capacity externality that couples the consumers. **The coupling
strength `λ` is re-drawn uniformly from the benchmark's `λ` grid for every
training scenario**, so the controller is trained across the whole operating
regime rather than at one operating point; the held-out *scenarios* are still
disjoint from the training ones.

### 2.3 Evaluation protocol

Policies are trained on seeds 1000–1899 only. All reported numbers come from
seeds 500000–500159, which the policies have never seen, and which contain
price levels and tariff shapes that were not fixed in advance. Every
controller is evaluated on exactly the same scenarios, so all comparisons are
paired.

---

## 3. Results

### 3.1 The tariff-following rule synchronises and creates new peaks

`PAF = peak(DR) / peak(unmanaged)` on the held-out scenarios:

<!-- TABLE:PAF -->
| controller | PAF (mean ± 95 % CI) |
|---|---|
| `unmanaged` | 1.000 ± 0.000 |
| `tou_greedy` (public baseline) | **1.639 ± 0.065** |
| `greedy_coordinated` | 0.929 ± 0.017 |
| `uniform_random` (control) | 0.661 ± 0.011 |
| `learned_local` | 0.634 ± 0.010 |
| `learned_coordinated` | 0.623 ± 0.010 |
<!-- /TABLE:PAF -->

Over 200 independently seeded scenarios, `tou_greedy` has `PAF > 1` in **99.5 %**
of them (mean 1.633, median 1.538, max 2.821). This is a quantitative version of
the paper's warning: a population that follows the tariff does not merely fail
to flatten the peak — it **raises** it by 64 % on average, because every EV
session and appliance starts at the same moment when the cheap period opens.

### 3.2 A learned controller beats the public baseline

Mean system cost on the 160 held-out scenarios (currency units):

<!-- TABLE:COST -->
| λ | `tou_greedy` | `unmanaged` | `uniform_random` | `greedy_coordinated` | `clairvoyant_greedy` | `learned_local` | `learned_coordinated` |
|---|---|---|---|---|---|---|
| 0.60 | 37 314 ± 2 739 | 30 160 ± 2 108 | 2 926 ± 429 | 13 001 ± 1 316 | 12 940 ± 1 289 | 1 948 ± 260 | 1 959 ± 262 |
| 0.70 | 29 879 ± 2 355 | 18 231 ± 1 353 | 1 043 ± 115 | 5 933 ± 779 | 5 905 ± 767 | 837 ± 58 | 845 ± 64 |
| 0.80 | 23 644 ± 2 017 | 9 101 ± 727 | 706 ± 21 | 2 904 ± 473 | 2 933 ± 474 | 656 ± 12 | 666 ± 17 |
| 0.90 | 18 227 ± 1 738 | 3 394 ± 258 | 673 ± 9 | 1 632 ± 287 | 1 667 ± 294 | 646 ± 8 | 644 ± 9 |
| 1.00 | 13 702 ± 1 498 | 789 ± 11 | 670 ± 8 | 825 ± 79 | 789 ± 11 | **645 ± 8** | **640 ± 8** |
| 1.15 | 8 982 ± 1 184 | 789 ± 11 | 670 ± 8 | 789 ± 11 | 789 ± 11 | 646 ± 8 | 641 ± 8 |
| 1.35 | 5 706 ± 975 | 789 ± 11 | 670 ± 8 | 789 ± 11 | 789 ± 11 | 645 ± 8 | 641 ± 8 |
| 1.60 | 3 658 ± 750 | 789 ± 11 | 670 ± 8 | 789 ± 11 | 789 ± 11 | 645 ± 8 | 641 ± 8 |
<!-- /TABLE:COST -->

Paired against the public baseline, on the same scenarios:

<!-- TABLE:PAIRED -->
| λ | mean cost reduction | 95 % CI | median cost ratio `tou_greedy / learned` | scenarios won | PAF reduction |
|---|---|---|---|---|---|
| 0.60 | 35 366 | ± 2 637 | 24.11× | 160 / 160 | +1.007 |
| 0.70 | 29 042 | ± 2 332 | 32.95× | 160 / 160 | +1.005 |
| 0.80 | 22 988 | ± 2 013 | 32.62× | 160 / 160 | +1.007 |
| 0.90 | 17 581 | ± 1 736 | 25.40× | 160 / 160 | +1.006 |
| 1.00 | 13 057 | ± 1 496 | 18.80× | 160 / 160 | +1.005 |
| 1.15 | 8 337 | ± 1 182 | 12.93× | 160 / 160 | +1.003 |
| 1.35 | 5 061 | ± 974 | 5.41× | 160 / 160 | +1.003 |
| 1.60 | 3 013 | ± 750 | 1.27× | 160 / 160 | +1.003 |
<!-- /TABLE:PAIRED -->

The learned controller is cheaper than the public baseline on **every one of the
160 held-out scenarios at every coupling level**, and it never amplifies the
peak (`PAF = 0.63 ± 0.01 < 1`).

### 3.3 The controls: how much of the win is *learning*?

This is the honest part of the result, and it is reported in full.

* **Breaking the herding is what matters.** Random spreading inside each
  consumer's own window (`uniform_random`, no learning at all) already cuts the
  cost of the tariff-following rule to
  4.9 %
  of its value (670 against 13702
  at λ = 1.00) without any learning at all.
* **Learning adds a real but smaller gain.** At λ = 1.00 the learned controller
  is cheaper than the random control in 158 / 160 scenarios, mean paired
  difference -25.0 ± 1.3 (95 % CI), and its energy
  cost is 3.8 % lower (535.1 vs 555.6).
  It buys energy savings on top of a flat peak rather than buying a flatter peak.
  At the tightest coupling (λ = 0.60) the learned controller is cheaper than the
  random control in 126 / 160 scenarios
  (mean difference -977.8 ± 237.3).
* **Learning beats hand-engineered optimisation.** Against the forecast-aware
  greedy repair heuristic (`greedy_coordinated`, which uses the published
  day-ahead load forecast), the learned controller is cheaper in 160 / 160
  scenarios at λ = 1.00 (mean difference -180.1 ± 78.4).
* **Extra coordination information is worth little once the controller is
  learned.** Broadcasting the DSO's aggregate load forecast (`learned_coordinated`
  vs `learned_local`) changes the cost by -5.0 ± 0.9 at
  λ = 1.00 and by +11.2 ± 157.1 at the tightest coupling
  λ = 0.60 — i.e. a small gain in the mid-coupling regime and nothing
  significant in the tightest one. In this benchmark the *local* learned
  controller has largely internalised the coupling that the hand-engineered rule
  needs the broadcast for.

### 3.4 The price response of the two controllers

The elasticity probe takes two slots of the tariff, makes them price-equivalent
(a tie), raises the price of the earlier one by `ε`, and divides the sup-norm
change of the aggregate demand profile by `ε`. Mean over 20 held-out scenarios:

<!-- TABLE:ELASTICITY -->
| ε | `tou_greedy` (public baseline) | `learned_local` |
|---|---|---|
| 1e-2 | 1.03e+05 | 13.78 |
| 1e-3 | 7.79e+05 | 14.34 |
| 1e-4 | 6.82e+06 | 14.19 |
| 1e-5 | 6.82e+07 | 14.2 |
| 1e-6 | 6.82e+08 | 14.2 |
<!-- /TABLE:ELASTICITY -->

The tariff-following rule's elasticity grows exactly like `1/ε`: its aggregate
demand **jumps by a fixed amount** for an arbitrarily small price change. The
learned controller's elasticity is *constant* — its response is continuous in
the price.

---

## 4. The formal result (Lean 4)

`Proof.lean` (attached, machine-checked) states and proves the mathematical core
of §3.4.

Model: a population `L : List (Fin N)` of consumers, each owning flexible
energy `e a`; a price vector `p : Fin T → ℝ`; every consumer choosing between
two candidate slots `τ` (its cheapest) and `τ'` (its runner-up) under the
tariff-following rule `tariffChoice p τ τ' = if p τ' < p τ then τ' else τ`
(a tie is broken to the earlier slot).

| theorem | statement |
|---|---|
| `aggregate_at_tie` | at a price tie the whole population is on `τ` and nothing is on `τ'` |
| `aggregate_after_tie` | raising the price of the tied slot by **any** `ε > 0` moves the **whole** population to `τ'`; the size of the jump does not depend on `ε` |
| `elasticity_unbounded` | for every `K ≥ 0` there is `ε > 0` with `totalEnergy / ε > K`: the response map of the tariff-following rule has no finite Lipschitz constant |
| `softmax_response_continuous` | the expected aggregate response of a softmax controller, `1/(1+exp d)`, is a **continuous** function of the price difference `d` |

The last two theorems are the formal version of the contrast in §3.4: a
population that reacts to price is unstable under arbitrarily small price
changes, while a controller that learns a smooth response is not.

The proof is checked with the repository's own gate (`tools/lean_check.py`):
inert-export kernel recheck passed, and the axiom audit reports that all 12
declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.

---

## 5. Limitations and scope

* This is **not** a solution of the full grand challenge. It addresses one of the
  17 enumerated challenges (demand-side management), on a synthetic but
  physically-shaped distribution network, with a simplified (lossless,
  single-phase) network model. It does not model AC power flow, voltage,
  three-phase unbalance, EV mobility, markets, VPP formation, prosumers trading,
  or self-healing networks — challenges 2–17 of the paper remain untouched.
* The network model aggregates capacity limits and ignores losses and voltage;
  cost is a linear tariff model. Absolute currency values are therefore
  illustrative; the *relative* comparison between controllers on identical
  scenarios is the meaningful quantity.
* The learned controller is a **linear** softmax policy (23 local features).
  Deeper policies were not tried; the randomisation control suggests most of the
  benefit of "smart" demand response in this regime comes from *breaking the
  synchronisation*, and only a smaller part from the learned choice of *where*
  to schedule.
* `greedy_coordinated` and `clairvoyant_greedy` are heuristics, not optimal
  references; no LP/MILP bound on the achievable cost is computed, so the
  residual gap to the true optimum is unknown.
* The elasticity numbers are measured on the benchmark's tie construction; they
  demonstrate the phenomenon and its `1/ε` scaling, they are not a universal
  constant.
* The overload penalty (`10 × max(price)`) encodes emergency shedding and
  dominates the cost in the tight-coupling regime; results are therefore
  reported per coupling level and with the cost decomposition attached.

---

## 6. Reproduction

All files are in the submission folder. With Python 3.10+ and numpy only:

```bash
# 1. sanity / determinism checks (PAF of the public baseline, elasticity scaling,
#    energy-conservation invariant across controllers)
python sgai_ddr.py selfcheck

# 2. the full experiment (train on seeds 1000-1899, evaluate on seeds 500000-500159)
python sgai_ddr.py experiments --out results.json \
    --n-train 900 --n-test 160 --iterations 3000 --batch 10 --policy-reps 8

# 3. re-derive every headline number from the per-scenario records and re-check
#    the pass criterion
python verify_claims.py results.json
```

`results.json` contains the per-scenario records, the per-controller summaries,
the paired statistics, the price-elasticity table and the learned policy
weights. The environment used for the reported numbers is recorded in
`results.json` (`environment`): Python 3.13.14, numpy 2.5.4.

The Lean proof is checked with the repository's own gate:

```bash
python tools/lean_check.py Proof.lean     # exit 0, only propext/Classical.choice/Quot.sound
```

---

## 7. Relation to prior work (and what is *not* claimed)

The qualitative phenomenon measured here — that a population of price-following
consumers synchronises and that adaptive agents can do better — is **already in
the literature** and is *not* claimed as new here:

* S. D. Ramchurn, P. Vytelingum, A. Rogers, N. R. Jennings, "Agent-based control
  for decentralised demand side management in the smart grid", AAMAS 2011,
  pp. 5–12 (reference [30] of the source paper) already reports agent-based
  simulations in which *adaptive* consumers flatten the aggregate demand
  relative to price-following consumers.
* F. C. Schweppe, B. Daryanian, R. D. Tabors, "Algorithms for a spot price
  responding residential load controller", *IEEE Power Engineering Review*
  9(5), 49–50, 1989, doi:[10.1109/59.193823](https://doi.org/10.1109/59.193823)
  (reference [34] of the source paper) is the classical price-following load
  controller; the `tou_greedy` baseline of §2.2 is an instance of it.
* G. Strbac, "Demand side management: Benefits and challenges", *Energy
  Policy* 36(12), 4419–4426, 2008 (reference [36] of the source paper) is the
  evidence base for the peak-amplification effect that §3.1 measures.

What this contribution adds, and what the novelty claim rests on:

1. **A decidable benchmark** for the paper's challenge #1: a frozen scenario
   suite with enumerated seeds, a disjoint train/held-out split, a *publicly
   specified* baseline, an explicit pass criterion and an anti-overfitting
   protocol. The source paper contains no equations, no benchmark and no
   testbed; this supplies one that a verifier can run.
2. **A formal result** (Lean 4, machine-checked) that the tariff-following rule
   has **unbounded price elasticity** — its aggregate response jumps by the whole
   population's flexible energy for an arbitrarily small price change — while a
   softmax (learned) response is **continuous**. To our knowledge this
   formalisation of the synchronisation effect, and the bounded/unbounded
   contrast that the paper's §2 warning only states informally, has not been
   machine-checked before.
3. **A quantitative decomposition** on held-out scenarios with an explicit
   randomisation control: of the large gain of any adaptive controller over the
   tariff-following rule, most comes from *breaking the synchronisation* and
   only a smaller part from *learning where to schedule*; and an extra broadcast
   of the operator's load forecast adds little once the controller is learned.

## 8. References

1. S. D. Ramchurn, P. Vytelingum, A. Rogers, N. R. Jennings. *Putting the 'smarts'
   into the smart grid: a grand challenge for artificial intelligence.*
   Communications of the ACM 55(4), 86–97, 2012.
   doi:[10.1145/2133806.2133825](https://doi.org/10.1145/2133806.2133825)
2. S. D. Ramchurn, P. Vytelingum, A. Rogers, N. R. Jennings. *Agent-based control
   for decentralised demand side management in the smart grid.* Proc. 10th
   Intl. Conf. on Autonomous Agents and Multiagent Systems (AAMAS), 5–12, 2011.
3. F. C. Schweppe, B. Daryanian, R. D. Tabors. *Algorithms for a spot price
   responding residential load controller.* IEEE Power Engineering Review 9(5),
   49–50, 1989. doi:[10.1109/59.193823](https://doi.org/10.1109/59.193823)
4. G. Strbac. *Demand side management: Benefits and challenges.* Energy Policy
   36(12), 4419–4426, 2008. doi:[10.1016/j.enpol.2008.09.030](https://doi.org/10.1016/j.enpol.2008.09.030)
5. M. Deindl, C. Block, R. Vahidov, D. Neumann. *Load shifting agents for
   automated demand side management in micro energy grids.* Proc. 2nd IEEE Intl.
   Conf. on Self-Adaptive and Self-Organizing Systems (SASO), 487–488, 2008.
6. T. Voice, P. Vytelingum, S. D. Ramchurn, A. Rogers, N. R. Jennings.
   *Decentralised control of micro-storage in the smart grid.* AAAI 2011.
   doi:[10.1609/aaai.v25i1.7797](https://doi.org/10.1609/aaai.v25i1.7797)
7. D. Miorandi, F. De Pellegrini. *Demand-side management in smart grids: an
   evolutionary games perspective.* ValueTools 2012.
   doi:[10.4108/valuetools.2012.250351](https://doi.org/10.4108/valuetools.2012.250351)
8. Lean 4 and Mathlib, version `leanprover/lean4:v4.36.0`.
   https://github.com/leanprover-community/mathlib4

