# The finite minimum overlap at order 63

Partition the 126 positions into two sets of 63. For a binary word $x$ encoding the partition, let $D_d$ count ordered pairs $(i,j)$ with $x_i=1$, $x_j=0$, and $i-j=d$. The minimum of $\max_d D_d$ over all such words is **25**. The word in [upper.json](upper.json) has peak 25 among its 3,969 ordered differences. The computation below excludes peak 24 or less. The infinite limiting constant is the subject of [Erdős problem 36](https://www.erdosproblems.com/36).

## The finite quadratic bound

Write $n=63$, $L=126$, $s_i=2x_i-1$, and $i'=L-1-i$. Let $h=n^{-2}\sum_i(i-(L-1)/2)s_i$. Its maximum is 1 by placing all positive signs at the largest positions. Reflection exchanges the two signed counts at each distance and allows us to take $0\le h\le1$. Direct expansion gives

$$4D_{\pm d}=L-d-\sum_{i=0}^{L-1-d}s_i s_{i+d}
 \ \pm\sum_{i=0}^{d-1}(s_{i'}-s_i).$$

The rows in [coefficients.json](coefficients.json) specify nonnegative signed weights $w_d$, a constant diagonal coefficient $a_*$, one diagonal coefficient $a_i$ per reflected pair, and three nonnegative multipliers $m_j$. For $h\in[l,u]$ subtract from $4\sum_{d\ne0}w_dD_d$ the diagonal expression $a_*+\sum_{i<n}a_i(s_i^2+s_{i'}^2)$ and

$$m_1(h-l)(u-h)+m_2(h-l)+m_3(u-h).$$

Call the resulting quadratic expression $R$. The verifier introduces a scalar coordinate equal to 1 to write this as a homogeneous quadratic form. On a word the diagonal expression is the constant $b=a_*+2\sum_{i<n}a_i$. The multiplier terms are nonnegative. If all counts are at most $k=24$, set $c_d=\min(k,L-|d|)$ and $S=4\sum w_dc_d-b$. Then

$$4\sum w_d(c_d-D_d)+R\le S.$$

The verifier computes $R$ using integer matrices. Its two coordinate vectors are

$$E=(e_0,\ldots,e_{n-2}),\quad O=(1,y_0,\ldots,y_{n-1}),\quad
 e_i=(s_i+s_{i'})/2,\quad y_i=(s_i-s_{i'})/2.$$

Balance gives $e_{n-1}=-\sum_{i<n-1} e_i$. The verifier checks that all mixed products between the $E$ and $O$ bases vanish, so $R=E^tG_eE+O^tG_oO$. The two intervals give the following exact values of $b/(4\sum w_d)$.

| Interval for $h$ | Weighted lower bound | Consequence of cap 24 |
|---|---:|---|
| $[0,1/100]$ | $959201679175/40000000012$ | $S=798321113$ and $0\le n^2h\le39$ |
| $[1/100,1]$ | $960263755883/40000000008$ | $S=-263755691$, impossible since $R\ge0$ |

For the upper interval the verifier checks both blocks are positive definite. For the lower interval [row-0.json](row-0.json) supplies two lower triangular integer matrices $T_e,T_o$. Put $F=2^{33}$. The verifier checks that

$$F^2G_g-S\,T_g^tT_g\quad(g=e,o)$$

is positive definite. It clears the denominators and uses fraction-free integer elimination to check positivity of every leading principal minor. Thus $R/S$ bounds $\bigl(\|T_e E\|^2+\|T_o O\|^2\bigr)/F^2$ from below. This check applies to the actual integer entries in the file, including every rounding decision made when finding them.

## A budget for each partial word

Take $Q=2^{24}$. In units of $Q/S$, an available triangular row with integer dot product $v$ costs $\lfloor v^2/2^{42}\rfloor$, because $F^2/Q=2^{42}$. Only a row whose coordinates are determined is charged. Omitted rows are nonnegative, and each rounded cost is no larger than the corresponding exact cost.

Let $p_d=\sum_{i<d}y_i$ for $d\le n$. At every distance $d$, $D_{-d}-D_d=p_{\min(d,L-d)}$. For $p_i>0$, a feasible word must spend at least $p_i$ units of positive-shift deficit at each distinct distance in $\{i,L-i\}$. For $p_i<0$ it must spend $-p_i$ units on the negative shifts. The verifier adds the relevant weights, multiplies by $4Q/S$ and rounds down. These charges and the triangular-row charges draw on the same budget $Q$. At the end,

$$2\sum_{i=1}^{n-1}p_i+p_n=-n^2h.$$

At each of the first 16 reflected pairs the search considers $(e_i,y_i)$ equal to $(1,0),(-1,0),(0,1),(0,-1)$. Reversing the word and then complementing every bit sends $e$ to $-e$ and preserves $y$, $h$, and every $D_d$ by $(i,j)\mapsto(j',i')$. Therefore the first nonzero $e_i$ among those 16 may be fixed to $+1$. If they all vanish, every branch is still represented. After 16 pairs the search enumerates only $y$. The first nine pairs must all be $(1,0)$ in the normalized word. There are 53 possible endpoints of the first 16 steps. [verify.py](../verify.py) independently obtains both facts using direct dot products.

## Recovering the remaining letters

Each $y_i\ne0$ fixes both letters of its pair. A zero step outside the fixed prefix leaves one common bit. For every distance $d$ let $h_d=\min(d,L-d)$, $u=p_{h_d}$. The largest compatible directed counts are $c_d-\max(u,0)$ and $c_d-\max(-u,0)$. A further deficit must lower both counts by the same integer. If $\lfloor4Q(w_d+w_{-d})/S\rfloor$ exceeds the remaining budget, both counts must equal those values.

The positive count at such a distance is affine modulo two in the free common bits. To see the cancellation, reflect both endpoints of any product involving two distinct free pairs. Its quadratic contribution occurs twice. For an explicit formula, put $m_j=1$ when $x_j\ne x_{j'}$, and zero outside the word. For $i<n$ the coefficient of a free bit in $D_d\bmod2$ is

$$m_{i-d}+m_{i+d}+[i<h_d]+[2i+d=L-1]\pmod2.$$

Toggling the pair changes the two endpoint linear terms by $[i<h_d]$. The neighbors of its two positions contribute the mismatch terms. A product between those two toggled positions contributes the final indicator. The constant is evaluated with all free bits zero. Balance adds the parity equation for the required number of occupied free pairs. Gaussian elimination enumerates all solutions of these necessary equations. Each balanced solution is checked against both original counts at every distance.

The search exhausted 97,678,739 recursion nodes and retained 14,558,476 combinations of a fixed endpoint prefix and complete mismatch path. Of these, 243,804 had consistent parity equations. They yielded 17,024,646 assignments, including 352,399 balanced words and zero cap-24 witnesses. A second implementation used direct coefficient lookup, chose the opposite representative under reverse-complement, and solved the parity equations in reverse pivot order. It reproduced all six counts. The separate matrix audit derived the quadratic form from literal ordered pairs and checked the integer factors by characteristic polynomials. [Independent proof audit and replay](audit/README.md) · [Original run used for comparison](audit/reference-run.json)

## Replay

Run these from the parent directory using Python 3.10 or later and PowerShell 7 on .NET 7 or later. The matrix check uses the Python standard library. All three commands run on one CPU thread during their computations.

```powershell
python -B verify.py 63
pwsh -NoProfile -File check.ps1 -Order 63
python -B controls.py
```

The controls compare complete surviving word sets with literal enumeration on 18 small cases, including both signs of a mismatch and both choices of a common bit. Four corrupted certificate inputs exercise the exact acceptance checks. The numerical optimizer and a continuum bound are unnecessary to replay the proof. Earlier finite work on the signed-count identity and the order-42 deficit method provided the starting point. [Signed-count identity](https://github.com/Okidoki9903/unsolved-science/pull/1431)
