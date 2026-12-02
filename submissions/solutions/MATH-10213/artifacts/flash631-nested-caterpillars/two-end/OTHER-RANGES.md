# Other exact ranges

## Final order $4m$ with a large end

If $b\ge2m$, read the larger end first and name its first letter L. The large move of the reversed Skolem pairing is at index $2m-1$, still inside that L run. The unit row gives one extra left unit. Hence the left endpoint $u$ just before the macro is $2m$. The preceding move is L. On the middle-exception row immediately before the last early row, the low private is $4m-2$. The first late left endpoint is $4m-1$, and every ordinary early low is at most $4m-3$. The ordinary early lows decrease strictly and exceed $u$, so they occupy the new gap, separate from the middle exception. The last early private is $u+6m+1$, above all late low candidates. It is below every right rail label, since after the macro the right endpoint loses at most $2m-1$ units. The late low candidates decrease strictly to two above the last left endpoint. The unit private is in its original skipped spot below $u$. This works for both end parities.

When both runs have even length, the center of the canonical word is L, as are the two end runs. This is already part of the ordinary same-parity theorem. For odd run lengths with $a+b\ge2m$ the cut count is at most $2m+1$ and the same source's terminal extension applies. [Same-parity family](../alternating/ALTERNATING-ZERO.md) · [Both-end extension](../alternating/ALTERNATING-REPEAT.md)

## Final order $4s-1$

For $s\ge8$ the shorter checks in [hooked_three_fast.py](hooked_three_fast.py) certify all odd/odd run lengths, and all even/even run lengths with $b\ge2s-1$. They use shifted O'Keefe and shifted Bang, each in both directions and with both possible unit placements.

In the shifted O'Keefe rule A uses $4s-1$, and the two central specials use $v+4s-3,v+4s-2$, where $v$ is the final early left endpoint. All late rows choose right. The two central specials avoid the early lows, which are at most $v+4s-5$, and the late right stream starts at least at $v+4s+1$. The value $4s-1$ is usable if above the last left endpoint and $v\ne1,2$. The initial K takes its low $2s-1+2f$ if above the last left endpoint. Otherwise require its high to lie strictly between the late and early right rails. The early lows decrease strictly and are at most $4s-2$. Select one when strictly above the last left endpoint and distinct from K. An ordinary early high is usable if strictly above the top late right endpoint and distinct from K, since its value is below the early right rail.

The shifted Bang rule uses the opening mark, the skipped unit mark, the fixed marks from the [complementary layout](../density/DENSITY-ONE-THREE.md), and all late lows. Its only extra possible conflicts without a balance assumption are among a chosen early high, the fixed marks, and the right rail. The test checks these conflicts explicitly. To see why there is no collision with an untested late low, let $v$ be the preceding left endpoint, before the macro. The late lows are at most $v+6s-7$, while B1 and the ordinary early highs are at least $8s-1$, with $v\le2s+2$. The terminal high is at least $v+6s-2$, since the total right decrease after the large left move is at most $2s+1$. The early lows selected below the first late left endpoint are above $v$, and the regular and unit labels remain separated. In case of equality of B1 high and the terminal high, the indicated left last move permits B1's low in the terminal left gap.

The proof asks whether both tables, both unit forms and both orientations fail jointly. Runs are split by parity and by where the larger run lies relative to the unit and central moves. [Short-query record](verified.json)

## Literal calibration

The independent literal calibration compares the symbolic frame against 42 manually computed endpoint and fixed-mark cases, checks 28 complete named pairing inventories, and builds 3,936 hooked graphs. [Replay receipt](verified.json) · [Endpoint formulas](general_symbolic.py)
