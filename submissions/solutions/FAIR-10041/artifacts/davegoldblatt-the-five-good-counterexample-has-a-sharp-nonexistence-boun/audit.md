# The five-good counterexample has a sharp nonexistence boundary at the income ratio 3/4

At a = 100 and b = 60, prices (50, 50, 20, 20, 20) support vw | xyz. Alice’s cheapest improvement costs 110 and Bob’s costs 70. The supplied code checks the rankings for strict inclusion monotonicity and enumerates demand over all 32 bundles at each of the 24 integer budgets b = 51 through 74. At b = 50 the proposed prices let Alice buy vxyz for 100. At b = 75 Bob can buy a mixed pair for 75. The six mixed pairs count v and w three times each and x, y and z twice each. At b = 75 their total price under any prices affordable for vw | xyz is at most 3(100)+2(75) = 450, whereas blocking all six requires a total strictly above 6(75) = 450. The market-wide endpoint conclusion follows from the budget-margin argument.

## Acceptance rule

Specify five distinct indivisible goods, positive budgets a > b, nonnegative item prices and complete allocation. A competitive equilibrium requires each assigned bundle to be affordable and every strictly preferred bundle to be unaffordable. Use the following strictly inclusion-monotone rankings, with ties within each tier. Alice’s tiers from best to worst are the full set, all quartets, {vwx,vwy,vwz}, vw, xyz, the other six triples, pairs other than vw, all singletons, and the empty set. Bob’s tiers are the full set, all quartets, triples other than xyz, pairs containing one of {v,w} and one of {x,y,z}, xyz, vw, w, v, {xy,xz,yz}, {x,y,z} as singletons, and the empty set.

For the partition vw | xyz, use p(v) = p(w) = a/2 and p(x) = p(y) = p(z) = b/3. In the range 1/2 < b/a < 3/4, the cheapest bundle Alice prefers costs a/2+b, attained by vxyz and wxyz. The cheapest bundle Bob prefers costs a/2+b/3, attained by every mixed pair. Both costs strictly exceed the corresponding budget, and both assigned bundles exactly exhaust their budgets.

To test necessity at arbitrary prices, write V = p(v)+p(w) ≤ a and X = p(x)+p(y)+p(z) ≤ b. Alice prefers both vxyz and wxyz, so V+2X > 2a, forcing b > a/2. Bob prefers all six mixed pairs, so 3V+2X > 6b, forcing b < 3a/4. These bounds determine the exact support interval for this partition.

For market-wide nonexistence, use Theorem 6 on 3/4 < b/a < 1. Its displayed strict comparisons are preserved by the tie-class completion. Even if strict rankings are required, a putative equilibrium with ties could be refined by placing each buyer’s assigned bundle first in its own tier, preserving that equilibrium. To include b/a = 3/4, suppose any partition and prices supported an equilibrium there. Every bundle Bob strictly prefers has a positive cost margin above b. With finitely many bundles, b can be increased slightly while preserving all those margins, affordability, Alice’s demand, and b < a. This would give an equilibrium inside the theorem’s nonexistence interval.

Run `python3 check.py` to reproduce the numerical example.

[↑ Segal-Halevi, Erel (2020). "Competitive equilibrium for almost all incomes: Existence and fairness". Autonomous A](https://arxiv.org/abs/1705.04212)
