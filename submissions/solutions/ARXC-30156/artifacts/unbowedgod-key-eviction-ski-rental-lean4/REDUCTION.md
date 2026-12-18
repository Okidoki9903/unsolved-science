# Dynamic Data Protection is ski rental with predictions

## Target

"Data Security on Mobile Devices", arXiv:2105.12613v1, Section 3.5, recommends for iOS "an intelligent system
which learns from user and app behavior to predict when certain file keys will be used, and evict the
encryption keys from memory of files which are unlikely to be imminently used", which "could fetch keys as
needed". Chapter 5 calls "prediction systems for limiting available decryption keys" a deeply technical
challenge. The source gives no model and no measure of quality.

## Model

After a use, a key stays in memory until it is evicted. Keeping it costs 1 per unit of time (exposure).
Evicting it costs R at the next use (fetching, re-authentication). A gap g until the next use therefore costs g
if the eviction time x is later than g, and x + R otherwise. A predictor announces a guess y of g beforehand.
This is ski rental (rent or buy) with predictions; many keys and many gaps add up.

## Results (`KeyEviction.lean`), R > 0

* `opt_le_cost`, `exists_cost_eq_opt`. The offline optimum of a gap is min(g, R).
* `two_le_of_competitive`. For every predictor that does not see the future, no policy has total cost at most
  c·optimum + b on all sequences with c < 2.
* `trust_exact`, `trust_robust`. Policy: evict after idle time R if a short gap is predicted; evict at once if
  a long gap is predicted, until this has gone wrong once; from then on always evict after idle time R. With
  correct predictions it is exactly optimal; with arbitrary predictions it costs at most 2·optimum + R. Both
  factors, 1 and 2, are best possible. So over a long run a predictor can be used without losing anything in
  the worst case except the price of one interruption.
* `consistent`, `robust`, `frontier`. If instead the guarantee has to hold for every single gap, without an
  additive constant, the exact trade-off is 1 + λ with correct predictions against 1 + 1/λ without, 0 < λ ≤ 1.

## What remains

Estimating R and the predictor. Also: the last gap of a key, after which it is never used again, is not a gap
of this model (it costs at most the threshold of the policy, an additive constant per key); randomized
policies, keys shared between files, and an adversary that chooses the moment of seizure depending on the
policy are not treated. If re-fetching after an unlock is free, no policy is competitive; see the companion
audit in this folder. This is a worst-case model, not a measurement on devices.

## Prior art

The theory is known. Ski rental: Karlin, Manasse, Rudolph, Sleator (1988). The rule with parameter λ:
Purohit, Svitkina, Kumar (NeurIPS 2018); tightness of the trade-off: Gollapudi and Panigrahi (2019), Angelopoulos
et al. (arXiv:1905.05655), Wei and Zhang (arXiv:2010.11443). Switching to a robust policy after an error is a
standard device. The contribution is the reduction of the recommendation of the source to this problem, with
complete formal proofs; a short search did not find this connection.

## Why this is not filed as a solution

The source is a systems survey with recommendations; the catalog asks for a benchmark that beats a "public
baseline", and there is none. This file settles the worst-case theory of one recommendation.

## Check

    python tools/lean_check.py submissions/solutions/ARXC-30156/artifacts/unbowedgod-key-eviction-ski-rental-lean4/KeyEviction.lean
