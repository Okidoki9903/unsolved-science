# A second construction for unrestricted cut paths at order $4s-1$

At order $4s-1$ the lower limit of the fraction of unlabelled triangular cacti whose cut vertices induce a path that admit an almost-graceful labeling is at least
$$
 \frac13+\frac{\arcsin\sqrt{8/11}}{9\pi}.
$$
Numerically this is $0.3694554604\ldots$, a lower bound of over 36.9 percent. It permits arbitrarily large cut degrees. The distribution and passage from oriented words to unlabelled graphs are given in the [cut-path counting argument](README.md).

Use these rows of O'Keefe's hooked Skolem pairing in decreasing width, including F in its original position. [O'Keefe, 1961](https://doi.org/10.7146/math.scand.a-10624) · [Published explicit pairs, p. 63](https://jims-a.org/index.php/jimsa/article/download/216/pdf#page=3)

| Part | Width | Gap |
|---|---:|---:|
| A | $12s-2$ | $4s-1$ |
| B, $1\le i\le 2s-2$ | $12s-3-i$ | $4s-2-2i$ |
| H | $10s-2$ | $4s-2$ |
| F | $8s-2$ | $2s-1$ |
| Late, $1\le j\le2s-3$ | $8s-2-j$ | $4s-1-2j-2[j\ge s]$ |
| C | $5s$ | 1 |

Normalize the H-to-F move to L. First consider words whose last move is R; these constitute one half. Let $u$ be the left endpoint at H and $b$ the number of right moves from F through the final late row. The last move to C drops the right endpoint by $s+1$. At A, H and F choose $R-g$. At B choose $L+g$ when $L+g\le u+2s-1$ and $R-g$ otherwise. On all late rows and C choose $L+g$. If the first step moves left then globally complement the constructed labels about $12s-2$. Its width-two step skipped the low label one and this puts the required hole at $12s-3$.

## The two candidate collisions

With probability tending to one, $u,b=s+O(s^{3/5})$ and $L_i=i/2+O(s^{3/5})$ simultaneously on the B rows. Binomial concentration with a union bound proves this, including the one extra unit from the first width-two move. An early high placement then requires $i\le 2s/3+O(s^{3/5})$, so it has value at most $9s+O(s^{3/5})$. All right endpoints through the final late row are at least $u+10s-2-b=10s+O(s^{3/5})$.

The early low candidates decrease strictly and the high candidates increase strictly. The last early low candidate exceeds $u$ because its gap is two and at most one unit move remains to H. The early high candidates exceed A's private $8s-1$. H uses $u+6s$; the largest late private is at most $u+6s-2$, and the late privates decrease to three above the last left endpoint. C's private lies one above that endpoint. All left endpoints lie at or below $u$ or at or above $u+2s$, with the latter group below all late privates. These ranges leave exactly two additional high labels to check, F's private $u+8s-1$ and C's endpoint $u+9s-3-b$. Both are $9s+O(s^{3/5})$. They are distinct except when $b=s-2$, an event of probability $O(s^{-1/2})$. All privates exceed one, so the hook reflection is valid when needed.

On B the high candidate is $8s-1+i+L_i$. In reverse order before H, let $k=2s-1-i$ and $X_k=k+u-L_i$. For $i\ge1$ the reversed steps have independent increments one and two with equal probabilities; the first width-two move is outside this segment. Equality with F requires $X_k=2s-1$, with the high candidate actually selected only if $3i\le2s-2$. Equality with C requires $X_k=s+1+b$, with the high candidate selected only if $3i\le3s-4-b$. The two tests follow by substitution in the low threshold. [Exact tests and literal labels](ookeefe_density.py)

## Bounding each failure probability

Let $H$ be either target and $K$ the first reverse time at which its inequality permits the high choice. For F, $K=2s-1-\lfloor(2s-2)/3\rfloor$. For C, $K=2s-1-\lfloor(3s-4-b)/3\rfloor$. One can extend the walk beyond the end of the B rows to upper-bound its hit probability. Conditional on the walk through $K$ and on $b$, it can hit $H$ at or after time $K$ only if $X_K\le H$; when the deficit is $d\ge0$, the chance is $2/3+(-1/2)^d/3$. This follows by conditioning on the next increment. The variable $b$ is independent of the entire walk.

For F, $K=4s/3+O(1)$ and the binomial central limit theorem gives $\Pr(X_K\le H)=1/2+o(1)$. For C let $k_0=\lfloor4s/3\rfloor$. Then $K-k_0=(b-s)/3+O(1)$, and

$$
 X_K-H=(X_{k_0}-3k_0/2)-(b-s)/2+o_P(\sqrt{s}).
$$

Indeed $|K-k_0|=O_P(\sqrt{s})$, and the centered increment over this random interval, conditional on $b$, has variance $|K-k_0|/4$. Its size divided by $\sqrt{s}$ tends to zero in probability. After division by $\sqrt{s}$ the two main terms have independent centered normal limits of variances $1/3$ and $1/8$. For either target the limiting centered variable is continuous, so the probability of a deficit between zero and $s^{1/4}$ vanishes. Each hit can therefore prevent the labeling with probability at most $1/3+o(1)$, conditional on the last move being R. The union bound leaves at least $1/3-o(1)$ successful words under that condition. This already covers at least one sixth of all shapes in the limit.

## Joint probability and the other last move

For the sharper result expose the walk through $k_* = k_0-\lceil s^{3/5}\rceil$. Set $Z=(X_{k_*}-3k_*/2)/\sqrt{s}$ and $B=(b-s)/\sqrt{s}$. Their limits are independent centered normals of variances $1/3,1/2$. With probability tending to one, both targets lie above $X_{k_*}$ by order $s^{3/5}$, differ by at least $s^{1/4}$, and are crossed by time $k_0+2\lceil s^{3/5}\rceil$. These facts follow by binomial concentration, and by the continuous limit for $B$ at zero. The centered deviations of the walk between $k_*$ and that later time are $o_P(\sqrt{s})$ by the maximal inequality for independent centered increments (or a union of exponential binomial tails). Consequently an exact hit of the F target is eligible to block precisely when $Z\le0$, up to an event of probability $o(1)$. For the C target the corresponding sign is $Z-B/2\le0$. These assertions use the two threshold expansions above and the vanishing probability of approaching either boundary within $o_P(1)$.

Conditional on $b,X_{k_*}$, a hit of the lesser target followed by a hit of the greater has probability $p_{\min(H_F,H_C)-X_{k_*}}p_{|H_F-H_C|}$, where $p_d=2/3+(-1/2)^d/3$. This product follows by restarting the independent walk at its first visit to the lesser target. On the typical data it converges uniformly to $4/9$. A single target has conditional hit probability tending to $2/3$. Both sign tests are already fixed by the conditioning. Inclusion and exclusion therefore give limiting success for this last-R rule of
$$
 1/3+(4/9)q,\qquad q=1/4+\arcsin\sqrt{8/11}/(2\pi).
$$
Here $q=\Pr(Z\le0,Z-B/2\le0)$ in the normal limit. The correlation is $\sqrt{8/11}$, giving the displayed probability by the planar-normal angular measure.

When the last move is L, keep all private choices except at C, which now uses its right private one below the final right endpoint. There is no isolated right endpoint. The new left endpoint is $L_{\mathrm{last}}+s+1$, where $L_{\mathrm{last}}$ belongs to the preceding late row. With typical counts it is $5s+O(s^{3/5})$, away from early private labels and all fixed exceptional values; only the strictly decreasing late private sequence can intersect it. A collision on a late row $j$ requires $g_j-(L_{\mathrm{last}}-L_j)=s+1$. For $j<s$ the left side is at least $2s+2-j>s+1$. For $j\ge s$ put $d=2s-3-j$, so $g_j=3+2d$. Reading the final $d$ unit moves before the last move in reverse, let $Y_d=2d-\#L$. The condition is $Y_d=s-2$. Its increments are independent fair one-or-two steps. Its hit probability is at most $p_{s-2}=2/3+o(1)$. The only possible early collision is the F event above, which occurs with probability at most $1/3+o(1)$. That event depends on the initial part and this late hit depends on the disjoint final unit steps. The concentration exceptions have vanishing total probability. At least $2/9-o(1)$ of last-L words are therefore successful. Averaging the two last-move bounds yields $5/18+2q/9=1/3+\arcsin\sqrt{8/11}/(9\pi)$.
