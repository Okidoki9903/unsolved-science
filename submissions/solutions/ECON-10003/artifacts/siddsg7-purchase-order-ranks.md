# Which gross-value ranks are compatible with a purchase order?

The catalogue asks whether buying A, then C, then B reveals the order in which a shopper values the goods when all three are affordable. This control gives an exact answer for a timing model with a clear opportunity cost. All goods can be bought, while only one can be bought in each slot. The sorting argument and rank test use that model. They address a different observation from complete-bundle rationalizability under the Generalized Axiom of Revealed Preference. [Varian, finite demand data](https://doi.org/10.2307/1912771), [intertemporal revealed-preference tests](https://doi.org/10.1257/mic.20180028), [earlier complete-budget audit](https://github.com/Okidoki9903/unsolved-science/pull/132).

## Model and exact test

Each good is bought once, every permutation is feasible, and the shopper receives its value and pays its price in the purchase slot. The price `p_i` is fixed across slots within a round, and gross value `v_i` is in the same monetary units. All slots have known strictly decreasing positive weights `d_t`. The objective for order `π` is `sum_t d_t (v_{π(t)}−p_{π(t)})`. The observed order is the unique best one, so ties in net value are excluded. Gross-value rankings are also taken to be strict.

If a larger net value occupied a later slot than a smaller one, swapping them would change the objective by the product of their net-value difference and the slot weight difference. This is positive. Therefore the observed order sorts the net values `v_i−p_i`. With equal prices the observed order identifies the gross ranking. With unequal prices it gives inequalities for possible rankings. Multiple rounds can use different prices and orders while sharing the same `v`.

Build an edge `j→i` of weight `p_i−p_j` when `i` precedes `j` in any observed order. For a candidate gross ranking add an edge `j→i` of weight zero when the candidate ranks `i` ahead of `j`. Every edge of weight `w` requires `v_i−v_j>w`. Summing around a directed cycle shows that any cycle of weight zero or above rules out the candidate rank.

For sufficiency, let `L` clear the denominators of the rational weights and let `n` be the number of items. Increase every edge weight by `1/(L(n+1))`. If every cycle of the original graph has negative weight, every simple cycle has weight at most `−1/L` before this increase and still has negative weight afterward. Add a zero-weight source feeding every vertex. Longest path values are finite and satisfy all increased constraints, yielding a strict solution to the original inequalities. A common upward shift can make every gross value exceed its highest observed price. Thus the cycle test is exact under the stated model.

## Pairwise comparisons fail first at four goods in one round

Suppose prices of `(A,B,C,D)` are `(1,2,3,2)` and the observed purchase order is A, B, C, D. Each time an earlier good costs at least as much as a later one, its gross value must be larger. Checking just these pairs gives `B>D` and `C>D`. Candidate gross order B, C, D, A satisfies both.

Yet the observed A-before-B implies `v_B−v_A<1`, and C-before-D implies `v_C−v_D>1`. The candidate also has `v_B>v_C` and `v_D>v_A`, which together with the second inequality imply `v_B−v_A>1`. The certificate is the zero-weight cycle `A→D→C→B→A`. The other seven rankings consistent with the two pair comparisons have explicit feasible value vectors in the JSON. Those seven rankings share only the two pair comparisons, so no set of pair comparisons alone describes the exact rank set.

This is minimal for one round. With two types of edge, a directed cycle of length three has adjacent edges of the same type. Those two can be merged without changing their total weight, because gross edges have zero weight and net-order weights telescope within the round. A violating three-cycle would therefore imply a violating two-cycle. These two-cycles are precisely what the pair rule checks. The same argument shows that any shortest unresolved obstruction in one round alternates gross and net edges.

## Three goods across repeated rounds

Use prices `(1,1,2)` and observed order A, B, C in the first round. Use prices `(2,1,1)` and order C, A, B in the second. Each round can accommodate both A, C, B and C, A, B if its own gross values are chosen independently. With stable values the first round implies `v_C−v_B<1`, and the second implies `v_A−v_B>1` and `v_C>v_B`. Thus only A, C, B is compatible jointly. The witness is `(15/4,5/2,3)` for `(A,B,C)`. This illustrates why intersecting separately feasible lists of ranks can overstate what a common-value model permits.

## Exact checks and scope

Run `python3.10 siddsg7-purchase-order-ranks.py` or use a newer Python interpreter. The script checks 2,124 price-vector/rank pairs across two to four goods and integer prices one through three. It compares a longest-path calculation with direct simple-cycle enumeration and checks each constructed value vector by scoring every purchase permutation. The grid has two false acceptances by the pair rule at four goods. The theorem also covers rational prices outside that grid. The result depends on sequential slots, time-invariant prices within a round, stable additive gross values when rounds are pooled, and a strict optimum. It supplies a decision rule for the proposed protocol and does not infer what motivated any observed shopper outside it.
