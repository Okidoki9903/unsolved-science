# Four indivisible goods admit a competitive equilibrium at all distinct positive incomes when every buyer values bundles by size

The four integer grids contain C(30,2) + C(20,3) + C(16,4) + C(12,5) = 435 + 1,140 + 1,820 + 792 = 4,187 income vectors. The supplied checker tests candidate partitions against all 16 bundles using rational prices. At (160, 130, 90, 66), the allocation of sizes (2, 1, 1, 0) costs the buyers (160, 130, 90, 0). The cheapest triple costs 250, the cheapest pair costs 160, and the cheapest singleton costs 80. These exceed the respective incomes of every buyer who would prefer that bundle size. At (3, 2), a common price q > 1 gives aggregate demand of at most three goods, while 0 < q ≤ 1 gives demand of at least five. Prices (3/2, 3/2, 1, 1) support two goods per buyer because the cheapest triple costs 7/2 > 3.

## Acceptance rule

Record the four-agent negative result as existential over additive profiles. For a positive control, use four distinct indivisible goods with u_i(S) = |S|, allowing indifference between bundles of equal size and a separate nonnegative price for each good. Require a partition of all four goods, affordability of each assigned bundle, and a cost strictly above the buyer’s income for every larger bundle. With positive prices, a buyer holding k < 4 goods need only check the cheapest k+1 goods.

Sort the positive incomes in descending order, writing a and b for the first two and c and d for the next two when present. Use zero for a missing income. In each pattern, list bundles in descending income order and leave later buyers empty.

(2,2): Give the first buyer two goods at a/2 each and the second two at b/2 each. Sufficient conditions are b > a/2 and b/2 > c. The cheapest triple costs a/2 + b > a.

(3,1): Give the first buyer three goods at a/3 each and the second one at b. Sufficient conditions are 2a/3 > b and a/3 > c. Every pair costs more than b, and all four goods together cost a+b.

(2,1,1), for n ≥ 3: Assign two goods at a/2 each and singletons at b and c. Sufficient conditions are b−c < a/2 < b+c and a/2 > d. Every pair costs more than b, every triple costs more than a, and every singleton costs more than d.

(1,1,1,1), for n ≥ 4: Price the four goods at a, b, c and d. If c+d > a, even the richest buyer cannot afford a pair. Every unassigned buyer has income strictly below the cheapest price d.

For n = 2, the ranges b > a/2 and b < 2a/3 cover all possibilities. For n ≥ 3, use (2,1,1) whenever its conditions hold. If a/2 ≥ b+c, then 2a/3 > b and a/3 > c, giving (3,1). If a/2 ≤ b−c, then b > a/2 and c ≤ b−a/2 < b/2, giving (2,2). If a/2 ≤ d, a fourth buyer exists and c+d > 2d ≥ a, giving (1,1,1,1).

Run `python3 check.py` to reproduce the numerical example.

[↑ Segal-Halevi, Erel (2020). "Competitive equilibrium for almost all incomes: Existence and fairness". Autonomous A](https://arxiv.org/abs/1705.04212)
