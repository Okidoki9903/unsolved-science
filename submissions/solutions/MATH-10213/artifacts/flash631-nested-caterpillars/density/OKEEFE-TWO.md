# A second pairing covers at least 35/36 of hooked cut-path shapes

For n=4m+2, a different hooked pairing gives a limiting lower bound of 35/36 for the fraction of cut-path cacti admitting an almost-graceful labeling. No maximum degree assumption is needed. Use [O'Keefe's pairing](https://doi.org/10.7146/math.scand.a-10624) in decreasing order of upper position q. Each row has width n+q and gap g. [Row formulas and literal checker](okee2.py)

| Row | Index within its family | q | g |
|---|---:|---:|---:|
| A | | 8m+5 | 4m+2 |
| B | 1≤i≤m−1 | 8m+4−i | 4m+1−2i |
| C | | 7m+4 | 1 |
| D | 1≤i≤m−1 | 7m+3−i | 2m+1−2i |
| E | | 6m+3 | 2m+1 |
| F | | 6m+2 | 4m+1 |
| G | 1≤i≤2m | 4m+2−i | 4m+2−2i |

Write L and R for the endpoints on each row. Normalize the F-to-first-G move to R. Write e=L_F, U for the final left endpoint and H=e+8m+3 for the first G right endpoint. Use left privates on A and F, all G right privates, and the skipped unit immediately after C as the C private. The first two-unit move skips either 3n or 1. In the latter case reflect all labels about 3n+1 at the end. For E choose its right private L_E+8m+4 if the E-to-F move is R, and its left private L_E+2m+1 otherwise. On B,D use the left candidate if it exceeds U and differs from E's private. Otherwise use the right candidate if it exceeds H. Failure of this latter test is the only obstruction that we need to bound.

## Separation under uniform prefix concentration

Call a word regular when every prefix of the entire normalized word has its number of left moves within m/100 of half its length. Binomial concentration and a union bound imply failure probability exponentially small in m, also after conditioning finitely many letters. The following numerical intervals hold for all sufficiently large m; bounded errors from rounding, the first two-unit move and the two-unit move out of C are harmless. We give their margins so the conclusions do not depend on asymptotic equalities.

* Up to F, on global row index j the physical left endpoint is in [j/2−m/100,j/2+m/100+2]. Consequently E and F have left endpoints within m/100+3 of m. After the big move the left endpoints never exceed U≤2m+m/100+4. Indeed the middle step was right and all other nonunit contributions to the left rail are at most two.
* The B,D left candidates decrease strictly, including across C. One loses four in gap and at most three in width there. The left candidates never exceed 4m+1, since the first is at most 2+4m−1. The right candidates increase and end at most R_F−1, since the final D gap is three and at most two unit moves remain before F.
* All forced ordinary right choices, namely those with left candidate at most U, lie above H+m/4. On B or D, in terms of global row j, the gap is 4m+1−2j, so such a choice implies 3j/2≥1.97m for all sufficiently large m. Its right candidate is at least L_j+8m+j+4, whereas H=e+8m+3. The separation exceeds m/4.
* The G private stream strictly increases from e+4m+3 to two below the last G right endpoint. F uses e+4m+1. A uses 4m+2. The E left candidate lies within m/100+4 of 3m, strictly above U. Its right candidate, when used, is H+1, above G and below the early right endpoints. The latter are at least e+10m+4. These ranges clear C's unit hole on whichever rail it is used.

These inequalities separate every ordinary label choice. The extra B,D row forced right by a coincidence with E's low private has that low candidate within m/100+4 of 3m, which implies |3j/2−m|≤m/40 for all sufficiently large m. In particular it is a B row. If its right private is strictly above H, it too is clear. Right candidates are strictly increasing and E uses the low alternative in this case.

## Isolated center and exact integer hits

Index letters from zero. The E-to-F move is w[2m], the middle letter. The F-to-G move is w[2m+1]. Upon reversing the original word, the latter role is played by w[2m−1]. If either neighbor agrees with the middle, that direction works on regular words: after normalization E's right alternative H+1 is available.

It remains to consider the one quarter of words with a middle letter different from both neighbors. Normalize that middle to L and the two neighbors to R. The central E-to-F move is then L, so e=L_E+1 in both directions. Any relevant B row i with its left candidate equal to E's left candidate satisfies

$$2i+(L_E-L_i)=2m.$$

At this equality its right candidate is L_i+8m+i+5 and differs from H by 3i−2m+1. A failed test therefore requires i≤floor((2m−1)/3). Write k=2m−i, the number of letters from the B row to E, and define T_k=2k−(L_E−L_i). The equality is T_k=2m. A failure requires such an equality at k≥K=2m−floor((2m−1)/3). Read these letters from the center outwards. Normally the increments of T are two for R and one for L. There is one extra subtraction by one if the two-unit outgoing move from C goes left. That exceptional move is already included at K. The first exposed letter is the fixed neighbor R.

Thus T_K equals K plus a binomial count on K−1 fair letters, up to a perturbation bounded by two. Its mean differs from 2m by a constant and its standard deviation grows on the order of sqrt(m). In particular P(T_K≤2m)→1/2 and P(|T_K−2m|≤m^{1/4})→0. Later increments in the relevant B range are independently one or two with equal probabilities. The chance of ever hitting a remaining distance h≥0 is 2/3+(−1/2)^h/3, by the elementary two-step recurrence. Extending the walk with fresh random letters gives an upper bound even after the B range ends. Consequently a given side has an obstruction with probability at most 1/3+o(1). Conditional on the isolated center the two walk tests use disjoint independent halves. Both must fail, giving overall failure probability at most (1/4)(1/3+o(1))²+O(exp(−cm)). Reversal-fixed words have exponentially small proportion, so the same 35/36 lower bound holds on unlabeled shapes.
