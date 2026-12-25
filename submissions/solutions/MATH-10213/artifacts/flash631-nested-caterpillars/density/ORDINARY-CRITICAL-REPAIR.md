# Repairing the last collision at orders 4 and 8 modulo twelve

Write $F_n$ for the fraction of unlabelled cut-path triangular cacti on $n$ triangles admitting Rosa's prescribed labeling. For $m\equiv1,2\pmod3$, the failure fraction $1-F_{4m}$ is exponentially small in $m$. For $m\equiv0\pmod3$,
$$
 \limsup_{m\to\infty,\ 3\mid m}m(1-F_{4m})\le\frac{3}{8192\pi}.
$$
The earlier bound for all orders divisible by four was $3/(2\pi)$. These new estimates use the same two Skolem pairings. Both orientations of a word constrain the change of one private label in the Davies construction. [Earlier proof, notation and counting measure](ORDINARY-DENSITY-ONE.md)

Use zero-based indices, let $c=2m-1$, and call a word regular if its R count on each interval of length $\ell$ is within $m/40$ of $\ell/2$. We work with $m\ge400$. As before, irregularity has exponentially small probability. The earlier Table 12 construction handles any regular word whose center agrees with either neighbor. Otherwise normalize the central three letters to LRL, and apply the following argument in each direction.

## A fixed index in the Davies pairing

Let $x_j=\#R[0,j)$, $a=x_c$. In Table 12 let $\beta=[w_{m-1}=R]$. The turned unit-row version has exactly the same formulas before that row and changes the bonus to $\beta=[w_{m-2}=R]$. The forced high lies before both unit positions on a regular word. In either version, failure needs an $h$ satisfying
$$
 h+x_h=a+\beta-1,\qquad 3h\le2m-3.
$$
In Davies, using a high private at F, failure needs
$$
 2i-x_i=2m-2-a,\qquad i+x_i\le a+1.
$$
Both statements follow from the early choice of a low tip up to $u+2m-2$ in the earlier proof. Write $d=i-h$, $z=x_i-x_h$, $t=2m-3-3h$. The equations give $2d-z=t+\beta\ge0$ and $d+z\le2-\beta$. Since $2j-x_j$ is strictly increasing, $d\ge0$, and hence $0\le z\le d\le2$. The following are all possibilities. Each choice of the unit bonus must permit one line.

| $m\bmod3$ | $\beta$ | $d$ | $z$ | $t$ | $\tau=a+1-i-x_i$ |
|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 | 0 | 2 |
| 1 | 0 | 1 | 0 | 2 | 1 |
| 2 | 0 | 1 | 1 | 1 | 0 |
| 2 | 0 | 2 | 0 | 4 | 0 |
| 2 | 1 | 1 | 0 | 1 | 0 |

In every line $i=\lfloor(2m-1)/3\rfloor$ and $\#R[i,c)=2m-2-2i$. The high at $i$ equals F's high, $H_F=u+8m-1$. For a later early row to take its high still requires $j+x_j\le a+1$. Each step to the next row uses one or two units of this allowance; its high grows by two on L and one on R. When $m\equiv2$, $H_F$ is the last selected early high. When $m\equiv1$, the next high can reach at most $H_F+2$. When $3\mid m$, a selected early high equals $H_F+1$ only if $w_i=R$.

## Moving F to its low label

Assume both directions have failed the tests above. Replace F's high by $u+4m-1$. This is above all left endpoints on regular words and below every right endpoint. It is away from the early lows, highs, unit label, H and B by the same band estimates as in the earlier proof. A single late low can meet it since late lows strictly decrease.

Let $j$ count late steps from F and let $b_j=\#R[c+2,c+2+j)$. For $j\ge m$ the width-two late step contributes $\delta=[w_{3m}=R]$ to the right displacement. A late low equals the new F tip precisely when $j+b_j+\delta=2m$. For $j<m$ the test has zero bonus, and on regular words $j+b_j<2m$. The late row's other tip is $u+10m-3(2m-j)$ at equality. These formulas follow by subtracting the late gap $4m-2j-1$ from the right endpoint, or adding it to the left endpoint. [Davies row table](../alternating/ALTERNATING-DAVIES.md)

Set $j_*=2m-2-i$. The reverse critical suffix count gives $b_{j_*}=2m-2-2i$, since the omitted macro letter $w_{c+1}$ is L. The difference between $j_*+b_{j_*}+\delta$ and the target $2m$ is $2m-4-3i+\delta$. The first step *after* $j_*$ is the letter at index $i-1$ of the reversed word. The bonus $\delta$ is its unit bonus at index $m-2$.

* For $m\equiv1$, both reverse bonuses are zero and the reverse letter $i-1$ is L. We start two short. A hit can only be at $j_*+2$; otherwise the walk skips its target. At a hit the proposed late high is $H_F+3$, greater than every selected early high.
* For $m\equiv2$, we start $3-\delta$ short. A hit at $j_*+1$ would require $\delta=1$ and reverse letter $i-1=R$. The last line of the table requires that letter to be L for $\beta=1$, so a hit takes at least two steps. Then $2m-j\le i$, and the proposed high exceeds $H_F$.
* For $3\mid m$, both reverse bonuses are zero and we start one short. A hit requires the reverse letter $i-1=L$, and the proposed high is then $H_F+1$. The only possible collision requires $w_i=R$. Applying the same test backwards forces $w_{i-1}=L, w_i=R$ in *both* directions.

All these proposed late highs are $H_F+O(1)$: the hit is at most three unit-index steps after $j_*$. They lie above H, B and all late lows and below the final right endpoint on the regularity event, by the earlier separation estimates. F now uses its low. Thus a proposed high different from the selected early highs completes the graph. [Critical-profile and reverse-side replay](ordinary_critical_repair.py)

## A five-letter test and the remaining constant

There is one more way to use Table 12. Remove the middle interval of width $10m+1$ and gap $2m-1$, and place it immediately after B using its shorter width $8m+2$. The new private is its left endpoint minus $2m-1$; the triangle's three edge differences stay the same. Normalize the large move at $c-1$ to L. Suppose the preceding move at $c-2$ is also L. Write $u=L_B$. The width-two move into B skips $u-1$. The new interval starts at $u+2m-2$, so its outside private is exactly $u-1$.

Use early lows strictly below $u+2m-2$, otherwise use early highs. The final early low is $u+1$. B uses $u+6m+1$; the largest late low is at most $u+6m-1$. The two candidate streams remain strictly ordered across the unit row. To verify the right endpoint margin directly, the number of L letters up to any index $j$ differs from $j/2$ by at most $m/40$. Thus $u\le m+m/40+3$ and $u\ge m-m/40-3$. A forced high on an early regular row $j$ requires $4m-3-2j+L_j\ge u+2m-2$, so $j<0.72m$. Its high is at most $8m+3+j+j/2+m/40<9.2m$. All later right endpoints are at least $u+10m-(m+m/40+3)>9.8m$. The unit's skipped label is outside the open low band or above the selected highs. The smallest late tip is two above the final left endpoint. These separations give the requested labeling. [Turned interval and graph checks](turned_middle_zero.py)

In the only remaining residue $3\mid m$, failure thus requires five alternating central letters, with probability $1/16$. Normalize the center to R. In each half the four additional bits $w_{m-2},w_{m-1},w_{i-1},w_i$ must be L,L,L,R. These distinct fair bits cost $1/16$ per half. Write $m=3l$, so $i=2l-1$. In the suffix $[i,c)$ the five fixed bits at $i,m-2,m-1,c-2,c-1$ are R,L,L,R,L. The bit at $i-1$ is outside the suffix. Its other $4l-5$ bits must contain exactly $2l-2$ right letters. Thus before the deviation and reversal corrections the remaining probability is bounded by the exact expression

$$
2^{-12}\left[2^{-(4l-5)}\binom{4l-5}{2l-2}\right]^2.
$$

The binomial mass in brackets is $(1+o(1))\sqrt{3/(2\pi m)}$ by Stirling's formula. The two half-word conditions are independent, without conditioning on regularity. The resulting leading bound is $3/(8192\pi m)$; the irregularity and reversal corrections are exponentially small. No assumption of independent layout success enters the count.
