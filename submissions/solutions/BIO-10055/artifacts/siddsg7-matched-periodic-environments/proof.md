# Matching every environmental autocorrelation can hide a change in coexistence

Two 12-step periodic environments give the same one-step frequencies, the same joint distribution of environmental states at every pair of lags, and the same distribution of consecutive triples. Three types compete for the same vacant sites with identical survival and fertility weights in the two environments. In one environment a two-type state attracts some trajectories that start with all three types. In the other, all three types persist uniformly. The example isolates what a description of environmental variation by its means and correlations can miss in a lottery model. [Hutchinson's plankton problem](https://doi.org/10.1086/282171) · [Chesson and Warner's lottery model](https://doi.org/10.1086/283778) · [Schreiber on temporal autocorrelation and competition](https://doi.org/10.1086/713066)

## Model and controls

Let `x_i` be the share of sites occupied by type `i`. At each step the same fraction `p=3/10` survives, and the remaining sites are recruited in proportion to `x_i b_i(s)`, where `s` is the current environmental state. Thus

```text
x_i(next) = x_i [p + (1-p) b_i(s) / (sum_j b_j(s) x_j)].
```

| State | Type 1 fertility weight | Type 2 fertility weight | Type 3 fertility weight |
| --- | ---: | ---: | ---: |
| A | 32 | 1 | 4 |
| B | 3 | 22 | 14.23 |

Schedule I repeats `AABBABABBBBB`, and schedule II repeats `AABABBBABBBB`. Using a uniformly chosen phase and counting pairs cyclically, the numbers of `AA` pairs at lags 0 through 11 are `4, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1` in both schedules. The numbers of `AB`, `BA` and `BB` pairs then follow from the four A states and eight B states. Since pair counts are periodic in the lag, this establishes equality at every integer lag. This also matches all lagged pair distributions of the fertility weights, since each weight is a function of the state. The schedules match all eight possible consecutive triple counts. They differ in consecutive four-step histories, and neither is a cyclic shift or reversal of the other.

## Boundary dynamics

Let `T` be the map over one complete schedule from phase zero. On the edge occupied by types `i,j`, write `x` for the share of type `i`. For the current fertility weights `a,b` of these residents, the edge map is

```text
f(x) = p x + (1-p) a x / D,   D = a x + b (1-x).
```

It has positive derivative `p + (1-p)ab/D^2`. In the log-odds variable `q=log(x/(1-x))`, one step adds `log((pD+(1-p)a)/(pD+(1-p)b))`. Its derivative with respect to `x` is

```text
-p(1-p)(a-b)^2 / [(pD+(1-p)a)(pD+(1-p)b)].
```

It is strictly negative here. The step is increasing in log odds, with derivative strictly between 0 and 1. The period map also has this property. Its change in log odds is strictly decreasing, and its limits at the two ends are the logarithm of the rare-type multiplier for type `i` around the type-`j` vertex and the negative logarithm of that for type `j` around the type-`i` vertex. Mutual invasion therefore gives a unique attracting point of `T` on the open edge. If the first type cannot invade the second and the second can invade the first, the change is negative throughout and edge trajectories approach the second vertex.

The vertex multipliers are products of factors `p+(1-p)b_k(s)/b_j(s)` for a rare `k` at the pure `j` vertex. Both schedules give the same factors over the period. On edge 2–3, the type-2 multiplier at vertex 3 is about 0.67826 and the type-3 multiplier at vertex 2 is about 9.52265, so trajectories in the open edge approach vertex 3. Edges 1–2 and 1–3 have mutual invasion in both schedules. For the resident cycles on those edges, the rare multiplier is the product of `p+(1-p)b_k(s)/D_s` along the corresponding boundary orbit.

| Resident edge | Invader | Schedule I period multiplier | Schedule II period multiplier |
| --- | ---: | ---: | ---: |
| 1–2 | 3 | 0.990523773985 | 1.010688792228 |
| 1–3 | 2 | 1.051362748375 | 1.051108973745 |

The displayed numbers are rounded summaries. Exact outward intervals in `results.json` certify the inequalities against 1. At the edge 1–2 fixed point under schedule I the derivative along the edge lies in `(0,1)`. The transverse eigenvalue is the type-3 multiplier, also in `(0,1)`. The two eigenvalues are the diagonal entries because the edge is invariant. The boundary fixed point is locally asymptotically stable in the full simplex. This gives an open set of interior starting points whose type-3 share tends to zero.

## Why the other schedule keeps all three types

For schedule II, let `P(x)=x_1 x_2 x_3` and let `G(x)` be the product of all three per-type multipliers over the full period, evaluated continuously even on the boundary using the update formula. Then `P(Tx)=P(x)G(x)`, and `G(x)>=p^36>0` everywhere. At each boundary fixed point each resident has full-period multiplier 1. At the two edge fixed points the missing-type multiplier exceeds 1. At the three vertices the product of missing-type multipliers is approximately 5,424,442.15, 1,512.29 and 1.32353. Thus `G>1` at every boundary fixed point.

Every boundary orbit tends to one of these fixed points by the edge analysis. For each boundary point there is some finite number of periods over which its product of `G` factors exceeds 2. Continuity gives the same strict gain on a neighborhood of that point. A finite subcover of the boundary gives a common upper bound `K` on how many periods are needed for a gain above 2 wherever `P<=epsilon`, for some `epsilon>0`. Write `g=p^36`. Each such block loses at most a factor `g^K` at its intermediate periods. A trajectory that starts below `epsilon` eventually leaves it, since successive completed blocks more than double `P`. Any later entry into the region begins at `P>=g epsilon`. Completed blocks increase `P` until it leaves again. Therefore all sufficiently late values satisfy `P>=g^(K+1) epsilon`, a bound common to all interior initial conditions. Each share is at least the product, and at most 11 steps between the sampled periods reduce a share by a factor no smaller than `p^11`. This proves uniform persistence at every step.

## Replay

Run `python3 certify.py` and compare with `results.json`. The script counts cyclic pairs and triples and uses rational arithmetic for vertex multipliers. For edge cycles it brackets each fixed point and rounds outward after every map evaluation on a fixed integer grid. Monotonicity of the edge map and of each rare multiplier as a function of the resident share justify the propagated bounds. The contrast is a mathematical example for a single recruitment pool. Assessing whether such histories account for coexistence in a natural plankton community requires observations of its environmental sequence and demographic responses.
