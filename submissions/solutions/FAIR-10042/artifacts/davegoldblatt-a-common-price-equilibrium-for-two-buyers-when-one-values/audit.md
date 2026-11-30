# A common-price equilibrium for two buyers when one values bundles by size

For five goods, give buyer 1 additive values (9, 7, 4, 2, 1) and buyer 2 unit values. With b = 100, the five exceptional ratios 1/5, 1/2, 1, 2 and 5 give a = 20, 50, 100, 200 and 500. Thus 595 of the 600 integer budgets a = 1 through 600 admit the floor-based construction. The supplied code searches the common-price interval for each possible bundle size and checks each returned allocation against all 32 bundles. At a = 200, unequal prices (200/3, 200/3, 200/3, 50, 50) support the first three goods for buyer 1 and the last two for buyer 2. Buyer 1 receives value 20 out of 23. Every strictly better bundle includes all three assigned goods and at least one more, costing at least 250. Buyer 2’s cheapest three goods cost 50+50+200/3 = 500/3 > 100.

## Acceptance rule

Set q = (a+b)/(m+1), so a/q + b/q = m+1. Unless both terms are integers, their fractional parts sum to one and floor(a/q) + floor(b/q) = m. Give buyer 1 a most-preferred k-item bundle, where k = floor(a/q), and give buyer 2 the remaining m−k items. Both bundles are affordable. Every bundle of fewer than k items can be extended to k items, so monotonicity makes buyer 1’s assigned bundle optimal among all affordable bundles. Buyer 2 receives exactly the largest affordable number of items. This verifies demand and allocates every good.

The integer case occurs precisely at a/b = j/(m+1−j) for j = 1,…,m. These are m distinct ratios, giving m rays of measure zero in the positive two-dimensional income space. At such a ratio, the sum of the two budget floors jumps from m−1 to m+1 as the common price falls, so no price makes that sum equal m. Record this as failure of the floor-based construction. An equilibrium certificate at any prices remains valid if its allocation clears the market and both buyers receive optimal affordable bundles.

Run `python3 check.py` to reproduce the numerical example.

[↑ Babaioff, Moshe; Nisan, Noam; Talgam-Cohen, Inbal (2021). "Competitive equilibrium with indivisible goods and gen](https://arxiv.org/abs/1703.08150) · [↑ Segal-Halevi, Erel (2020). "Competitive equilibrium for almost all incomes: Existence and fairness". Autonomous A](https://arxiv.org/abs/1705.04212)
