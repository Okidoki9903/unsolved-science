# Density one at orders congruent to three

Let $F_n$ be the fraction of unlabelled $n$-triangle cacti whose cut vertices induce a path that admit Rosa's prescribed labeling. There is no bound on the degrees. For $s\ge20$, put $N=4s-2$. Then

$$
1-F_{4s-1}\le eN(N+1)\exp(-s/32)+2^{-\lfloor(n-2)/2\rfloor},\qquad n=4s-1.
$$

In particular $F_{4s-1}=1-O(e^{-cs})$ for any fixed $0<c<1/32$. Together with the results for the other three order classes, this gives $F_n\to1$ over all orders. [Other order classes and the counting measure](README.md) · [Literal replay](density_one_three.py)

Write $n=4s-1$ and $T=3n+1=12s-2$. A hooked Skolem pairing has short differences $g=q-p$ running through $1,\ldots,n$ and positions $p,q$ partitioning $1,\ldots,2n-1,2n+1$. A row of width $W=n+q$ with endpoints $L,R=L+W$ may use $L+g$ or $R-g$ as its private vertex. Either gives edge differences $g,n+p,n+q$. Arrange the rows in decreasing width. The letter L shrinks the interval from the left, keeping its right endpoint; R shrinks it from the right. The run lengths of the $4s-2$ letters prescribe the cut-path composition. Distinct private labels outside the set of endpoint labels give exactly that cactus.

Call a word regular when the L count on every interval of length $h$ differs from $h/2$ by at most $D=s/4-4$. This property is unchanged by interchanging the two letters. We will label every regular word in a single reading direction.

## The first pairing

Use O'Keefe's hooked pairing of order $4s-2$ and shift all positions by one. Remove $(4s,8s-2),(4s-1,6s-2)$ and insert $(1,4s-1),(6s-2,8s-3),(4s,8s-1)$. The two removed gaps return and the new gap is $4s-1$. The resulting slots are $1,\ldots,8s-3,8s-1$, as required. [Original O'Keefe table](https://doi.org/10.7146/math.scand.a-10624) · [Source row formulas](OKEEFE-TWO.md)

| Row in decreasing width | $W$ | $g$ |
|---|---:|---:|
| A, K | $12s-2,\ 12s-4$ | $4s-1,\ 2s-1$ |
| $2\le i<s$ | $12s-3-i$ | $4s-1-2i$ |
| Unit at $i=s$ | $11s-3$ | $1$ |
| $s<i\le2s-2$ | $12s-4-i$ | $4s-1-2i$ |
| B, F | $10s-4,\ 8s-2$ | $4s-3,\ 4s-2$ |
| Late $1\le j\le2s-2$ | $8s-2-j$ | $4s-2-2j$ |

Normalize the B-to-F move, indexed $2s-1$ from zero, to R. Write $u=L_B=L_F$, $U=L_{\rm last}$ and $f_0=[w_0={\rm L}]$. Use this table precisely when the low K label $K_0=2s-1+2f_0$ exceeds $U$. Put $4s-1$ at A and $K_0$ at K. On regular early rows use $L_i+g_i$ when it exceeds $U$ and differs from $K_0$, and $R_i-g_i$ otherwise. At the unit row use the position skipped by its outgoing width-two move. On B and F use the low candidates, and on all late rows use the high candidates. The opening move skips $1$ or $T-1$. If it skips $1$, reflect all labels about $T$ at the end.

Before the large move, a left endpoint equals the prefix L count plus at most three extra units. Thus $i/2-D\le L_i\le i/2+D+3$, $u\le s+D+5/2$ and $U\le2s+D+2$. Early low candidates decrease strictly and start at most at $4s-2$. Early highs increase strictly. Across the unit row the regular gaps drop by four while the widths drop by three. Every early row forced high has low candidate at most $\max(U,K_0)\le 2s+D+2$. Hence $3i/2\ge 2s-2D-3=3s/2+5$. This places it in the second early group. Its high is at least $8s-3+3i/2-D\ge10s-3D-6=37s/4+6$, above $R_F=u+8s-2\le37s/4-7/2$. Its gap exceeds the remaining width decrease to B by $2s-1-i\ge1$, so its high is also strictly below $R_B$. All right endpoints lie outside this open interval.

The B and F labels $u+4s-3,u+4s-2$ exceed A and every chosen early low. The late high tips $L_j+4s+j$ increase strictly from at least $u+4s+1$ to two below the final right endpoint. They avoid all endpoint labels, all early high choices and the other private bands. All early lows selected exceed $U$, and are below every right endpoint since the last width is $6s$. The unit-row skipped label is at most $u$ or greater than $R_B$, according to the move. It lies strictly between the two successive values of that endpoint. All these ranges also avoid the skipped opening label.

## The second pairing

Reflect the ordinary Bang pairing of order $4s-3$ and add two to its positions. The old slots are $3,\ldots,8s-4$. Make the following exchange. It restores the removed gaps and adds $4s-2,4s-1$; it restores the removed slots and adds $1,2,8s-3,8s-1$. [Bang's pairing in Skolem's proof, p. 58](https://www.mscand.dk/article/viewFile/10490/8511#page=2) · [Ordinary row formulas](../prescribed/prescribed_one.py)

| Remove | Insert |
|---|---|
| $(3,4s-1),(2s,2s+2)$ | $(1,4s-1),(2,4s+1),(3,2s)$ |
| $(4s,6s-3),(4s+1,8s-4)$ | $(2s+2,6s-3),(4s,8s-4),(8s-3,8s-1)$ |

| Row in decreasing width | $W$ | $g$ |
|---|---:|---:|
| A, B | $12s-2,\ 12s-5$ | $2,\ 4s-4$ |
| $2\le i<s$ | $12s-4-i$ | $4s-3-2i$ |
| Unit at $i=s$ | $11s-4$ | 1 |
| $s<i\le2s-3$ | $12s-5-i$ | $4s-3-2i$ |
| H, F | $10s-3,\ 10s-4$ | $4s-3,\ 4s-5$ |
| K, J | $8s,\ 8s-2$ | $4s-1,\ 4s-2$ |
| Late $1\le j\le2s-4$ | $8s-2-j$ | $4s-4-2j$ |
| Terminal C | $6s-1$ | $2s-3$ |

Name the F-to-K move $w_{2s-1}={\rm L}$. This complements the letters of the first table. Let $v=L_F$. For an initial L use 2 at A, and otherwise use $T-2$. As before, reflect about $T$ after an initial L. Use the position skipped by the outgoing move at the unit row. Start B at its high candidate $B_*$. An early regular row uses its low candidate if at most $v+2s-5$ and its high otherwise. H, F and C use high candidates. K, J and the late rows use low candidates.

Early lows decrease strictly and early highs increase strictly, including across the unit row. The smallest early low exceeds $v$, since its gap is three and at most two steps remain to F. The chosen lows lie in the large open gap $(v,L_K)$ with $L_K=v+2s-4$. For a row chosen high, $L_i+g_i>v+2s-5$. Use $L_i\le i/2+D+3$, $v\ge s-1/2-D$ and $g_i\le4s-2-2i$ to get $3i/2<s+2D+13/2=3s/2-3/2$. Thus $i<s-1$, before the unit row. Its prefix has at most two extra left units and its high candidate is $L_i+8s-1+i<9s+3D+15/2$. This also bounds the high candidate $B_*$, which is at least two below the candidate at $i=2$.

Put $\nu=[w_{2s-2}={\rm L}]$ and $k=[w_{2s}={\rm L}]$. H, F, K, J have the four distinct labels $v+6s-\nu,\ v+6s+1,\ v+6s-5,\ v+6s-6+2k$. The late lows decrease strictly from at most $v+6s-7$ to four above the last late left endpoint. The final left step is at most three. Thus every late low exceeds every left endpoint and is below all four exceptional labels. The four exceptions also exceed every left endpoint.

The total left displacement differs from $4s$ by at most $D+6$. Indeed the large left move adds $2s-5$ beyond its usual unit, and the other extra left increments total at most six. Thus $R_C=L_C+6s-1\ge10s-D-7=39s/4-3$, above the early high bound $39s/4-9/2$. The terminal private $C_*=L_C+4s+2\ge8s-D-4$ exceeds all H, F, K, J and late tips, which are at most $7s+D+7/2$ since $v\le s+D+5/2$. All ordinary early highs and $B_*$ also exceed the central and late tips. The skipped unit-row label is below $v$ or above the subsequent right endpoints. It cannot coincide with another private. This leaves only the comparison of $C_*$ with the early high candidates.

## How the two rules meet

In the second normalization write $d=\# {\rm L}-(2s-1)$ and $f=[w_0={\rm L}],\ a=[w_s={\rm L}],\ t=[w_{4s-3}={\rm L}]$. In the first normalization the total L count is $2s-1-d$. Its final left endpoint also receives one extra increment at each of the initial move, the unit-row move and the move into B if that move is L. Thus the first rule is blocked, $K_0\le U$, only if

$$d\le1+f-a-\nu.$$

In the second table the terminal left endpoint is $L_C=4s-6+d+2f+a+k+2t$ and $B_*=8s-1+3f$. Consequently

$$ C_*-B_*=d-f-3+a+k+2t\le-2-\nu+k+2t\le1. $$

All early highs after B are at least $B_*+2$. If $C_*=B_*$ then $t=1$ and $L_C=4s-3+3f$. Use B's low private $4s-4+3f=L_C-1$. It lies strictly inside the final width-three left step, hence avoids the endpoints. It is above the early low cutoff by regularity, below every late tip and below the high bands. This resolves the only possible remaining collision.

Finally a fixed interval has binomial L count. Hoeffding's inequality gives two-sided probability at most $2\exp(-2D^2/N)$. There are $N(N+1)/2$ intervals, and $2D^2/N\ge s/32-1$. Hence the bad word fraction is at most $eN(N+1)e^{-s/32}$. Complementary words give the same run composition. Of the $2^{n-2}$ oriented compositions, $2^{\lceil(n-2)/2\rceil}$ are fixed by reversal. If a fraction $p$ of words give labelings, at least $p/(1+2^{-\lfloor(n-2)/2\rfloor})$ of unlabelled shapes do. This proves the displayed bound.
