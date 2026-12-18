# Sharp bounds on individual poverty exits from household totals

Kanbur asks how much targeting based on household information can miss when the objective is individual poverty reduction. This benchmark isolates the allocation problem under exact household reporting. Haddad and Kanbur study a related question using individual nutrition data and age-based targeting. Their empirical application and the divisible-resource model here concern different outcomes. [Kanbur 2025](https://doi.org/10.1007/s10797-025-09929-1), [keynote slides 26–28](https://static1.squarespace.com/static/58cc36ed03596e3341b757ac/t/68b839619d0a6526fbe24993/1756903777435/Nairobi%2BPresentation.pdf#page=27), [Haddad and Kanbur 1993](https://doi.org/10.2307/20075896).

## Model and exact bounds

Consider a household of `n ≥ 1` people with observed total baseline consumption `T ≥ 0`, a transfer `B ≥ 0` fully converted into private consumption, and a common individual poverty line `z > 0`. Let `x_i ≥ 0` be individual baseline consumption and `t_i ≥ 0` each individual increment, with `sum(x_i) = T` and `sum(t_i) = B`. Poverty means consumption strictly below `z`. Let `q` count the people with `x_i < z ≤ x_i + t_i`. This also equals the reduction in the poverty headcount because every increment is nonnegative.

If `B = 0`, then `q = 0`. Otherwise the attainable counts are exactly all integers from `L` through `U`, inclusive, where

```text
L = 1                              if T < z and T+B >= n*z
L = 0                              otherwise

U = n                              if T < n*z <= T+B
U = min(n-1, floor((T+B)/z))        otherwise
```

Every exit requires at least `z` in final consumption. For all `n` people to exit, they must all have been poor, requiring `T < n*z`, and their final consumption must total at least `n*z`. If `T < z` then everyone started poor. When `T+B ≥ n*z`, at least one person must reach the line. These facts give the stated limits.

If `q=0` is permitted and `T≥z`, allocate all initial resources and the full transfer to one person who already meets the poverty line. If `q=0` is permitted and `T<z`, equal sharing keeps everyone poor. If `q=n` is permitted, equal sharing puts everyone below the line before the transfer and at or above it afterward.

For `1≤q<n` and `B>0`, choose `δ = min(z/2, B/(2*q))` and assign each of the `q` intended exits `a = min(T/q, z−δ)` initially. Put the remaining baseline consumption with a single person outside that group. It costs `q*(z−a) = max(q*z−T, q*δ) ≤ B` to bring the intended exits to the line. Assign all remaining transfer to one of those exits. Everyone else keeps their baseline consumption. The construction gives precisely `q` exits, including at total values equal to the poverty-line thresholds.

## A fixed-budget ranking reversal

Set the individual line to 10 and the budget to 12. A policy can pay either household A or household B the whole budget. The untreated household has no consumption changes. A and B have four people each, with fixed individual baselines `(8,8,8,8)` and `(9,9,9,15)`. Household averages alone identify A as poor. If A receives the transfer, its observed total rises from 32 to 44. If B receives it, its observed total rises from 42 to 54.

| Within-household allocation | Increment if A is paid | Exits if A is paid | Increment if B is paid | Exits if B is paid |
| --- | --- | ---: | --- | ---: |
| First | `(3,3,3,3)` | 4 | `(0,0,0,12)` | 0 |
| Second | `(12,0,0,0)` | 1 | `(1,1,1,9)` | 3 |

The individual baselines and all household totals under both policies are identical across the two allocation scenarios. The better policy for reducing the individual headcount reverses. If only A's household totals are observed and its baseline split is also unknown, all counts from 0 through 4 are compatible with its records. For instance, giving the entire 32 baseline and the entire 12 transfer to one person yields 0 exits.

## Reproduction and scope

Run `python3.10 siddsg7-household-exit-bounds.py` or use a newer Python interpreter. The script constructs and checks 281,649 rational witnesses over 54,760 household cases. An independent enumeration checks 1,097,424 pairs of integer allocations over 1,296 cases. Every integer count falls within the predicted range; integer allocations give a proper subset in 202 cases, as the proof uses divisible resources. The attached JSON is the full summary output.

A household-only evaluation of this headcount objective can report the attainable interval, with sums of household endpoints giving sharp population endpoints when household allocations are unconstrained across households. Tighter conclusions require allocation measurements or explicit restrictions on how members share baseline resources and the transfer. The model assumes a fixed household, constant prices, a common poverty line, fully divisible private consumption, and no decreases for individual members. It is a mathematical identification benchmark for those assumptions.
