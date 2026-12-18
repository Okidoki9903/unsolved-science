# The two nearly constant halves

Let \(s\ge12\), \(c=2s-1\). In the opposite-center reading with \(w_{c-1}w_c=RL\), let \(e_1\) be the number of R's in the first half and \(e_2\) the number of L's in the second. The two quantities interchange on reversing and complementing. The two shifted frames and direct O’Keefe give a labeling whenever \(\min(e_1,e_2)\le4\) and \(|e_1-e_2|\le2\). Combined with the low-K imbalance argument, this covers every extreme half-count case of the [four-piece reduction](FOUR-PIECES.md).

Normalize \(e_1=r,e_2=r+\delta\), where \(1\le r\le4\) and \(\delta=0,1,2\). The early and late error locations are otherwise arbitrary. The checker asks for a failure of every tested layout in both readings. Each integer variable \(Q(i)\) counts L's strictly before an index \(i\). The half totals, endpoints and middle moves are constrained. Whenever a model gives two consecutive sorted checkpoints \((i,x),(j,y)\) with \(0\le y-x\le j-i\) violated, their two possible index orders are constrained in the next solve. Such an inequality is valid for every word. As a result, even an UNSAT verdict before all pairs have been constrained excludes a real counterexample. Conversely, when all consecutive checkpoints satisfy the bounds, fill each interval with \(y-x\) L's and \(j-i-y+x\) R's to realize a word. Both directions hold with virtual indices for the reversed reading. The [row formulas](LAYOUTS.md) check the individually stated shifted O’Keefe, shifted Bang and direct O’Keefe schedules.

| First-half minority count | \(\delta=0\) | \(\delta=1\) | \(\delta=2\) |
|---:|---|---|---|
| 1 | direct O | shifted O | shifted Bang |
| 2 | shifted O | shifted O | shifted O |
| 3 | direct O | direct O | shifted Bang |
| 4 | direct O | shifted Bang | shifted Bang |

An entry reports the last family added. Every cell returned UNSAT on all integer \(s\ge12\). Run python -I -B -O symbolic.py extreme for all twelve cases. The checker asks for simultaneous failure of the documented sufficient rules and requires UNSAT. The variables range over unbounded integers; the cases concern extreme half counts only.
