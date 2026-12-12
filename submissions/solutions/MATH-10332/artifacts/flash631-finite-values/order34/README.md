# The exact minimum overlap at order 34

The minimum possible maximum directed overlap for 34 ones and 34 zeros is **$M(34)=14$**. A 68-letter word attains 14. Rational quadratic certificates restrict the moment and deficit budget of any word with cap 13. Exhaustive enumeration of the two remaining cases excludes every such word. The enumeration includes both palindromes and nonpalindromes. [Upper word](upper.json) · [Exact coefficients](coefficients.json) · [Enumeration source](BudgetParity.cs)

## Finite reduction

The four rational certificates use the same quadratic inequalities as the order-42 package, with order 34 and cap 13. The inputs are integers and rational interval endpoints. The shared verifier checks positive definiteness on the balanced subspace with fraction-free integer elimination, checks interval coverage, and regenerates the path data. The numerical optimizer used to find the coefficients is unnecessary for replay. [Exact matrix verifier](../verify_dual.py)

For a balanced binary word $(a_0,\dots,a_{67})$, write $M=\sum_i(2i+1-68)a_i$. Reflection changes the sign of $M$ and exchanges positive and negative lag counts. It preserves the cap, so only $M\ge0$ is needed. The normalized moment $h=M/34^2$ lies in $[0,1]$. These are the exact weighted-overlap lower bounds from the four certificates.

| Interval for $h$ | Lower bound | Consequence under cap 13 |
| --- | ---: | --- |
| $[0,1/100]$ | $517667138679/40000000000$ | Integer path row 0, $0\le M\le11$ |
| $[1/100,1/40]$ | $518629444737/40000000016$ | Integer path row 1, $12\le M\le28$ |
| $[1/40,1/20]$ | $521991209635/39999999996$ | Excluded |
| $[1/20,1]$ | $264527836923/20000000008$ | Excluded |

The two integer rows are produced by subtracting the rational lower bound from the weighted overlap caps, then multiplying by a common positive factor and rounding each deficit coefficient down. All deficit counts are nonnegative. The rounding preserves a necessary inequality for cap-13 words. The integer rows are stored with the certificates. [Integer budgets and weights](paths.json)

## Shared-budget parity enumeration

Let $L=68$. For $d>0$, $D_+(d)$ counts pairs with a zero at $i$ and a one at $i+d$, and $D_-(d)$ counts the opposite direction. Set $q_d=\sum_{i<d}(a_i-a_{L-1-i})$. Cancellation gives $D_-(d)-D_+(d)=q_d$ and $q_d=q_{L-d}$. The first 34 increments of $q$ determine the unequal mirror pairs and their orientation. They also determine $M$ because

$$
M=\sum_{i=0}^{33}(2i+1-L)(q_{i+1}-q_i).
$$

Each increment is $-1$, $0$, or $1$. The search tries all such paths. It prunes when $|q_d|>13$, when the remaining absolute moment change is too small to reach the row, or when a suffix recurrence finds that even the cheapest completion exceeds the path budget. With $r$ increments left, their absolute moment change is at most $r^2$. The suffix cost recurrence tries the three possible next heights, uses the corresponding prefix charge, and stores the minimum over the remaining positions. Both pruning rules use bounds that every feasible completion satisfies.

If $m$ mirror pairs are unequal, $(34-m)/2$ equal pairs must be `11`. An equal pair needs a single free bit. Reverse-complement preserves the directed counts and $M$. It changes every equal mirror pair from `00` to `11` or the reverse, while fixing each unequal pair. If any equal pair exists, its first free bit can therefore be fixed to zero. This leaves at least one representative of every feasible word under that symmetry.

Set $U_d=\min(13,L-d)$ and $t_d=U_d-\max(D_+(d),D_-(d))$. At a cap-feasible word the two deficits are $\max(q_d,0)+t_d$ and $\max(-q_d,0)+t_d$. The prefix cost $P$ is fixed by the path. The sum $w_d$ of the two integer lag weights charges each unit of $t_d$. The remaining rows give the required inequality

$$
P+\sum_{d=1}^{L-1}w_dt_d \le \texttt{scale}.
$$

For a fixed path, the parity of each directed count is affine in the equal-pair bits. Pair $(i,i+d)$ with $(L-1-i-d,L-1-i)$. If both mirror slots are free, adding the reflected products over $\mathrm{GF}(2)$ cancels the quadratic terms and leaves the two endpoint variables. If just one slot is free, the two linear coefficients agree because the two ends of the fixed unequal slot are complementary, so they cancel. A self-reflected term with a free slot is $x(1+x)=0$. The affine constant is the directed count when all equal-pair bits are zero. The fixed first equal bit is substituted only after forming that row.

The search starts with the balance parity equation. It visits lags by descending $w_d$. An odd $t_d$ costs at least $w_d$ and an even $t_d$ costs at least zero. A dependent row determines its required parity and the search pays that minimum cost. An independent row gives two branches, with the odd branch available only if its minimum fits the remaining budget. This is a lower bound on total lag cost, since it uses only the first unit at odd deficits and charges each visited lag once. When at most five free dimensions remain or there are no positive lag weights left, the search checks every remaining affine assignment. It tests exact balance, the actual nonnegative deficits at all distances, and the full integer budget. Thus unprocessed or even deficits receive their full cost before any candidate is accepted.

## Replay and checks

The search uses PowerShell 7 with `System.UInt128` and its bundled C# compiler. The saved runs used PowerShell 7.6.9 and .NET 10.0.14. The rational checks use the Python standard library. From the parent directory, verify the rational certificates and the upper word, run the literal controls and path census, and replay both rows with these commands.

```powershell
python -B .\verify_dual.py .\order34 --order 34 --cap 13
pwsh -NoProfile -File .\order34\run.ps1 -Controls
Add-Type -Path .\order34\CountPaths.cs -CompilerOptions '/optimize', '/checked', '/warnaserror'
[CountPaths]::Run((Resolve-Path .\order34\paths.json).Path)
pwsh -NoProfile -File .\order34\run.ps1 -Leaf 1 -MaxSeconds 750
pwsh -NoProfile -File .\order34\run.ps1 -Leaf 0 -MaxSeconds 750
```

The time limit is per row. `UNKNOWN` denotes a stopped run without a conclusion. A complete run returns `EXHAUSTED` or a cap-13 witness. The `paths` counter includes paths that fail a later balance or parity test. The `affine` and `balanced` counters count assignments reaching their respective checks.

| Moment $M$ | Paths | Affine assignments | Balanced candidates | Cap-13 survivors | Wall seconds |
| --- | ---: | ---: | ---: | ---: | ---: |
| $0\le M\le11$ | 24,810,551 | 813,048,704 | 271,945,678 | 0 | 188.723 |
| $12\le M\le28$ | 35,767,946 | 1,125,693,568 | 383,661,147 | 0 | 297.279 |

Both rows report `EXHAUSTED`. The serial enumerations took 486.002 wall seconds in total. The original and portable versions have the same search body. The portable command adds a configurable cap. A full run of both rows from the submission directory independently reproduced every original counter with this same algorithm. The receipt records the two runs along with the source and input hashes. [Replay receipt](receipt.json)

The independent path census merges prefixes with the same height, cost, moment and number of unequal pairs. It counts 24,810,551 nonnegative-moment paths for the low row and 35,767,946 for the middle row, before the overlap and parity tests. The literal small-order checker counts every signed ordered pair directly and compares complete survivor sets. It passed 128 cases through order eight, including 45 with survivors. The additional planted controls ran at orders three through nine. Each planted word survives at its exact budget and disappears when the budget drops by one, and the full survivor sets agreed in all 14 comparisons. [Path census source](CountPaths.cs) · [Planted controls](PlantedControls.cs)

The upper word is a palindrome. The shared verifier checks it by counting all $34^2$ ordered pairs. A second exhaustive method holds the first ten mirror pairs explicit and uses squared residuals from the four quadratic certificates to prune branches. It checked 520,885 and 1,287 balanced candidates in the two intervals and found no cap-13 word. This gives a second enumeration using the same matrix certificates. A further optional check uses characteristic polynomials of the full balanced-space matrices. Run `python -B ../verify_gram.py . --order 34 --cap 13` from this directory with `python-flint` installed. [Second exhaustive method and reproduction](../residual/order34/README.md) · [Exact matrix and upper-word checker](../verify_dual.py)
